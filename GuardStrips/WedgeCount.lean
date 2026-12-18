import GuardStrips.ArmShell
import GuardStrips.WedgeModel

/-! Row counts on periodic extensions of the four triangular straight regions. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum)

private theorem sc (k c : Nat) : sum k (fun _ => c) = k*c := by
  unfold sum
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,ih,Nat.succ_mul]

private theorem step (k : Nat) (a : Nat → Nat) : sum (k+1) a = sum k a + a k := by
  simp [sum,List.range_succ]

private theorem split_sum (k l : Nat) (a : Nat → Nat) :
    sum (k+l) a = sum k a + sum l (fun i => a (k+i)) := by
  simp [sum,List.range_add,Function.comp_def]

private theorem splus (k : Nat) (a b : Nat → Nat) :
    sum k (fun i => a i + b i) = sum k a + sum k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [step,ih,step k a,step k b]
    omega

private theorem sle {k : Nat} {a b : Nat → Nat}
    (hyp : ∀ i, i < k → a i ≤ b i) : sum k a ≤ sum k b := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [step, step]
    exact Nat.add_le_add (ih (fun i hi => hyp i (by omega))) (hyp k (by omega))

private theorem seq {k : Nat} {a b : Nat → Nat}
    (hyp : ∀ i, i < k → a i = b i) : sum k a = sum k b :=
  congrArg List.sum (List.map_congr_left fun i hi => hyp i (List.mem_range.mp hi))

private theorem alt_count (n r : Nat) :
    sum (2*n) (fun i => (1+(i+r))%2) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,step,step,ih]
    omega

private theorem target_row (n : Nat) (p : Plan) (v h : Bool) (t : Nat) :
    sum (2*n) (target p v h t) =
      if t%5=0 ∨ t%5=2 then 2*n else if t%5=1 then 0 else n := by
  unfold target Diagonal.stripe
  split
  · rw [sc, Nat.mul_one]
  · split
    · rw [sc,Nat.mul_zero]
    · exact alt_count _ _

theorem target_sum (n : Nat) (p : Plan) (v h : Bool) (q : Nat) :
    Rigid.total (5*q+3) (2*n) (target p v h) = (3*q+2)*(2*n) := by
  unfold Rigid.total
  induction q with
  | zero =>
    change sum (2+1) _ = _
    rw [step,step,step]
    have z (a : Nat → Nat) : sum 0 a = 0 := rfl
    simp [z,target_row]
    omega
  | succ q ih =>
    rw [show 5*(q+1)+3=5*q+3+1+1+1+1+1 by omega,step,step,step,step,step,ih]
    simp only [Nat.add_assoc]
    simp [target_row,show (5*q+3)%5=3 by omega,
      show (5*q+4)%5=4 by omega,show (5*q+5)%5=0 by omega,
      show (5*q+6)%5=1 by omega,show (5*q+7)%5=2 by omega]
    rw [show 3*(q+1)+2=(3*q+2)+3 by omega,Nat.add_mul (3*q+2) 3 (2*n)]
    omega

private def padded (n t : Nat) (a : Nat → Nat) (x : Nat) :=
  if t+5 ≤ x ∧ x+t+5<n then a x else 0

private theorem pad_sum {n t : Nat} (hn : 2*t+10 ≤ n) (a : Nat → Nat) :
    sum (2*n) (padded n t a) = sum (n-2*t-10) (fun i => a (t+5+i)) := by
  let m := n-2*t-10
  let w := 2*n-(t+5+m)
  let g := padded n t a
  have left : sum (t+5) g = 0 := by
    have e : sum (t+5) g = sum (t+5) (fun _ => 0) := by
      apply seq
      intro i hi
      exact ite_eq_right (by omega)
    rw [e,sc,Nat.mul_zero]
  have mid : sum m (fun i => g (t+5+i)) = sum m (fun i => a (t+5+i)) := by
    apply seq
    intro i hi
    unfold m at hi
    exact ite_eq_left (by omega)
  have right : sum w (fun i => g (t+5+m+i)) = 0 := by
    have e : sum w (fun i => g (t+5+m+i)) = sum w (fun _ => 0) := by
      apply seq
      intro i hi
      unfold m
      exact ite_eq_right (by omega)
    rw [e,sc,Nat.mul_zero]
  change sum (2*n) g = sum m _
  rw [show 2*n=(t+5+m)+w by unfold w m; omega,split_sum,split_sum,left,mid,right]
  omega

private theorem sum_layers (n : Nat) (g : Values) :
    sum (5*blocks n) (layer n g) = amount n g := by
  have eq (k j : Nat) : sum (5*k) (fun i => layer n g (j+i)) = fold n g j k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [show 5*(k+1)=5+5*k by omega,split_sum,fold]
      have a (i : Nat) : j+(5+i)=j+5+i := by omega
      simp only [a,ih]
      simp only [block,sum,show List.range 5=[0,1,2,3,4] by rfl,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      ac_rfl
  simpa [amount] using eq (blocks n) 0


private theorem live_bit (n : Nat) (f : Field) (ok : legal n f)
    (v h : Bool) (t x : Nat) (hx : x+t+5<n) : actual n f v h t x ≤ 1 := by
  have b (i j : Nat) (hi : i < n) (hj : j < n) : f i j ≤ 1 := by
    have := ok i j hi hj
    omega
  cases v <;> cases h <;> simp only [actual,Bool.false_eq_true,↓reduceIte] <;>
    apply b <;> omega

private def fee (n t : Nat) := if t+1=5*blocks n then n-2*t-10 else 0

private theorem row_charge (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool) (t : Nat) (ht : t < 5*blocks n) :
    line n (actual n f) v h t + sum (2*n) (target p v h t) ≤
      line n (target p) v h t + sum (2*n) (hybrid n f p v h t) +
      line n (extra n f p) v h t + fee n t := by
  let loss := if t+1=5*blocks n then 1 else 0
  have pt (x : Nat) (hx : x<2*n) :
      padded n t (actual n f v h t) x + target p v h t x ≤
        padded n t (target p v h t) x + hybrid n f p v h t x +
        padded n t (extra n f p v h t) x + padded n t (fun _ => loss) x := by
    by_cases hit : t+5 ≤ x ∧ x+t+5<n
    · have z : zone n t x := ⟨ht,hit⟩
      have b := live_bit n f ok v h t x hit.2
      simp only [padded,hit,ite_true,hybrid,Nat.mod_eq_of_lt hx,graft,z,extra,loss]
      by_cases r : rim n t x <;> by_cases e : t+1=5*blocks n <;> simp [r,e] <;> omega
    · have z : ¬zone n t x := fun h => hit h.2
      simp [padded,hit,hybrid,Nat.mod_eq_of_lt hx,graft,z]
  have size : 2*t+10 ≤ n := by unfold blocks at ht; omega
  have H := sle pt
  simp only [splus,pad_sum size,sc] at H
  have e : fee n t = (n-2*t-10) * loss := by unfold fee loss; split <;> simp
  rw [e]
  exact H

private theorem fee_cap (n : Nat) : sum (5*blocks n) (fee n) ≤ 21 := by
  cases e : 5*blocks n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have a : sum k (fee n) = sum k (fun _ => 0) := by
      apply seq
      intro i hi
      exact ite_eq_right (by omega)
    rw [step,a,sc,Nat.mul_zero,Nat.zero_add,fee,ite_eq_left e.symm]
    unfold blocks at e
    omega

theorem amount_sides (n : Nat) (g : Values) : amount n g =
    sum (5*blocks n) (line n g false false) + sum (5*blocks n) (line n g false true) +
    sum (5*blocks n) (line n g true false) + sum (5*blocks n) (line n g true true) := by
  rw [← sum_layers]
  unfold layer
  simp only [splus]

/-- Keep the full cylinder on the right until its slack has been accounted for. -/
theorem side_balance (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool) :
    sum (5*blocks n) (line n (actual n f) v h) + (3*blocks n+2)*(2*n) ≤
      sum (5*blocks n) (line n (target p) v h) +
      sum (5*blocks n) (line n (extra n f p) v h) + 21 +
      Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) := by
  have a := sle (row_charge n hn f ok p v h)
  simp only [splus] at a
  have b := fee_cap n
  rw [← target_sum n p v h (blocks n),Rigid.total,Rigid.total,split_sum,split_sum]
  have eq : sum 3 (fun i => sum (2*n) (hybrid n f p v h (5*blocks n+i))) =
      sum 3 (fun i => sum (2*n) (target p v h (5*blocks n+i))) := by
    apply seq
    intro i _
    apply seq
    intro x hx
    have z : ¬ zone n (5*blocks n+i) x := fun h => by have := h.1; omega
    simp [hybrid,Nat.mod_eq_of_lt hx,graft,z]
  rw [eq]
  omega

private theorem side_charge (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool)
    (ub : Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) ≤ (3*blocks n+2)*(2*n)) :
    sum (5*blocks n) (line n (actual n f) v h) ≤
      sum (5*blocks n) (line n (target p) v h) +
      sum (5*blocks n) (line n (extra n f p) v h) + 21 := by
  have := side_balance n hn f ok p v h
  omega

theorem graft_actual (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (ub : ∀ v h, Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) ≤ (3*blocks n+2)*(2*n)) :
    amount n (actual n f) ≤ arms (coreSide n) (blocks n) + amount n (extra n f p) + 84 := by
  have a (v h : Bool) := side_charge n hn f ok p v h (ub v h)
  have := a false false
  have := a false true
  have := a true false
  have := a true true
  rw [← amount_target n hn p]
  simp only [amount_sides]
  omega

theorem graft_excess (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (ub : ∀ v h, Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) ≤ (3*blocks n+2)*(2*n)) :
    excess n f ≤ amount n (extra n f p) + 84 := by
  have ht := partition n hn f ok
  have hc := core_le n hn f ok
  have ha := graft_actual n hn f ok p ub
  unfold excess
  omega

end GuardStrips.Arms
