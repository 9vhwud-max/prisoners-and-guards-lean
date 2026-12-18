import GuardStrips.ArmModel

/-! Sum of the prescribed straight intervals. The alternating rows need
only agree on the columns they share; neither phase is fixed globally.
The comparison with actual population charges each erroneous cell once. -/
namespace GuardStrips.Arms
open Rings Band

private def alt (w x : Nat) := ((List.range w).map fun i => (1+(x+i))%2).sum

private theorem alt_pair (w x : Nat) : alt (w+2) x + alt w (x+1) = w+1 := by
  have step (k y : Nat) : alt (k+1) y = alt k y + (1+(y+k))%2 := by
    simp [alt,List.range_succ]
  induction w with
  | zero =>
    rw [step,step]
    have z (y) : alt 0 y = 0 := rfl
    rw [z,z]
    omega
  | succ w ih =>
    rw [show w+1+2 = w+2+1 by omega,step,step w (x+1)]
    omega

private theorem zero_line (w a : Nat) : ((List.range w).map fun _ => a).sum = w*a := by
  induction w with
  | zero => simp
  | succ w ih => simp [List.range_succ,ih,Nat.succ_mul]

private theorem pair_count (n j : Nat) (p : Plan) (v h : Bool)
    (hj : j%5 = 0) (hn : 2*j+18 ≤ n) :
    line n (target p) v h (j+3) + line n (target p) v h (j+4) = n-2*j-17 := by
  let x := j+3+5 + p v h (j/5)
  let w := n-2*j-18
  have h3 : line n (target p) v h (j+3) = alt (w+2) x := by
    have e (i : Nat) : j+3+5+i + p v h ((j+3)/5) = x+i := by
      rw [show (j+3)/5=j/5 by omega]
      unfold x
      omega
    simp [line,target,Diagonal.stripe,show (j+3)%5=3 by omega,
      show n-2*(j+3)-10=w+2 by unfold w; omega,e,alt]
  have h4 : line n (target p) v h (j+4) = alt w (x+1) := by
    have e (i : Nat) : j+4+5+i + p v h ((j+4)/5) = x+1+i := by
      rw [show (j+4)/5=j/5 by omega]
      unfold x
      omega
    simp [line,target,Diagonal.stripe,show (j+4)%5=4 by omega,
      show n-2*(j+4)-10=w by unfold w; omega,e,alt]
  rw [h3,h4,alt_pair]
  unfold w
  omega

theorem side_target (n j : Nat) (p : Plan) (v h : Bool)
    (hj : j%5=0) (hn : 2*j+18 ≤ n) :
    line n (target p) v h j + line n (target p) v h (j+1) +
      line n (target p) v h (j+2) + line n (target p) v h (j+3) +
      line n (target p) v h (j+4) = 3*(n-2*j)-41 := by
  have count := pair_count n j p v h hj hn
  have a : line n (target p) v h j = n-2*j-10 := by
    simp only [line,target,Diagonal.stripe,hj,true_or,↓reduceIte,zero_line,Nat.mul_one]
  have b : line n (target p) v h (j+1) = 0 := by
    simp [line,target,Diagonal.stripe,show (j+1)%5 = 1 by omega,zero_line]
  have c : line n (target p) v h (j+2) = n-2*(j+2)-10 := by
    simp [line,target,Diagonal.stripe,show (j+2)%5 = 2 by omega,zero_line]
  omega

theorem block_target (n j : Nat) (p : Plan) (hj : j%5=0) (hn : 2*j+18 ≤ n) :
    block n (target p) j = 12*(n-2*j)-164 := by
  have := side_target n j p false false hj hn
  have := side_target n j p false true hj hn
  have := side_target n j p true false hj hn
  have := side_target n j p true true hj hn
  unfold block layer
  omega

theorem fold_target (n j s k : Nat) (p : Plan) (hj : j%5=0)
    (hs : 20 ≤ s) (hn : n = 2*j + s + 10*k) :
    fold n (target p) j k = arms s k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [fold,arms,block_target n j p hj (by omega),ih (j+5) (by omega) (by omega)]
    rw [show n-2*j = s + 10*(k+1) by omega, Nat.add_comm]

theorem amount_target (n : Nat) (hn : 20 ≤ n) (p : Plan) :
    amount n (target p) = arms (coreSide n) (blocks n) :=
  fold_target n 0 _ _ p rfl (by unfold coreSide; omega) (by simpa using split_side n hn)

theorem line_le_add {n : Nat} {a b c : Values} (v h : Bool) (t : Nat)
    (hyp : ∀ x, t+5 ≤ x → x+t+5 < n → a v h t x ≤ b v h t x + c v h t x) :
    line n a v h t ≤ line n b v h t + line n c v h t := by
  have aux (k : Nat) (hk : k ≤ n-2*t-10) :
      ((List.range k).map fun i => a v h t (t+5+i)).sum ≤
      ((List.range k).map fun i => b v h t (t+5+i)).sum +
      ((List.range k).map fun i => c v h t (t+5+i)).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := hyp (t+5+k) (by omega) (by omega)
      simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  exact aux _ (Nat.le_refl _)

theorem amount_le_add {n : Nat} {a b c : Values}
    (hyp : ∀ v h t x, t < 5*blocks n → t+5 ≤ x → x+t+5 < n →
        a v h t x ≤ b v h t x + c v h t x) : amount n a ≤ amount n b + amount n c := by
  have step (t : Nat) (ht : t < 5*blocks n) : layer n a t ≤ layer n b t + layer n c t := by
    have bound (v h : Bool) := line_le_add (n:=n) (a:=a) (b:=b) (c:=c) v h t
      (fun i hi hj => hyp v h t i ht hi hj)
    have := bound false false
    have := bound false true
    have := bound true false
    have := bound true true
    unfold layer
    omega
  have aux (j k : Nat) (hk : j+5*k ≤ 5*blocks n) :
      fold n a j k ≤ fold n b j k + fold n c j k := by
    induction k generalizing j with
    | zero => simp [fold]
    | succ k ih =>
      have := ih (j+5) (by omega)
      have := step j (by omega)
      have := step (j+1) (by omega)
      have := step (j+2) (by omega)
      have := step (j+3) (by omega)
      have := step (j+4) (by omega)
      simp only [fold,block]
      omega
  exact aux 0 _ (by simp)

theorem amount_actual_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    amount n (actual n f) ≤ arms (coreSide n) (blocks n) + distance n f p := by
  rw [← amount_target n hn p]
  unfold distance
  apply amount_le_add
  intro v h t x _ _ hx
  have b : actual n f v h t x ≤ 1 := by
    unfold actual
    cases v <;> cases h <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals
      have B (i j : Nat) (hi : i < n) (hj : j < n) : f i j ≤ 1 := by
        have := ok i j hi hj
        omega
      apply B <;> omega
  simp only [diff]
  split <;> omega

end GuardStrips.Arms
