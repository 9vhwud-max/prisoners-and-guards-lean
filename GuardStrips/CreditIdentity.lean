import GuardStrips.WedgeBalance

/-! The cylinder deficit cancels *all* phase dependence of the end
correction except what is cleared from the final short layer. In
particular the corrected cost is controlled by an exact identity, not
just a bound on the number of characters in the last row. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum)

/-- Restrict to the common occupants on the two four-cell ends. -/
def retained (n : Nat) (f : Field) (p : Plan) : Values := fun v h t x =>
  if rim n t x then min (actual n f v h t x) (target p v h t x)
  else actual n f v h t x

/-- Actual cost of zeroing the last row *after* restriction at its ends. -/
def clearSide (n : Nat) (f : Field) (p : Plan) (v h : Bool) : Nat :=
  if 5*blocks n = 0 then 0 else line n (retained n f p) v h (5*blocks n-1)

def clearing (n : Nat) (f : Field) (p : Plan) : Nat :=
  clearSide n f p false false + clearSide n f p false true +
  clearSide n f p true false + clearSide n f p true true

private theorem sum_eq {m : Nat} {a b : Nat → Nat}
    (e : ∀ i, i < m → a i = b i) : sum m a = sum m b :=
  congrArg List.sum (List.map_congr_left fun i hi => e i (List.mem_range.mp hi))

private theorem ssplit (u v : Nat) (g : Nat → Nat) :
    sum (u+v) g = sum u g + sum v (fun i => g (u+i)) := by
  simp [sum,List.range_add,Function.comp_def]

private theorem plus (m : Nat) (a b : Nat → Nat) :
    sum m (fun x => a x + b x) = sum m a + sum m b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ssplit,ssplit m 1 a,ssplit m 1 b,ih]
    show _ + (a (m+0) + b (m+0) + 0) = _ + (a (m+0) + 0) + (_ + (b (m+0) + 0))
    omega

private theorem subtotal {n t : Nat} (ht : 2*t+10 ≤ n)
    (a b : Nat → Nat)
    (outside : ∀ x, x < 2*n → ¬ (t+5 ≤ x ∧ x+t+5 < n) → a x = b x) :
    sum (2*n) a + sum (n-2*t-10) (fun i => b (t+5+i)) =
    sum (2*n) b + sum (n-2*t-10) (fun i => a (t+5+i)) := by
  let m := n-2*t-10
  let r := 2*n-(t+5+m)
  have sz : 2*n = (t+5+m)+r := by unfold r m; omega
  have pre : sum (t+5) a = sum (t+5) b := by
    apply sum_eq
    intro x hx
    exact outside x (by omega) (by omega)
  have post : sum r (fun i => a (t+5+m+i)) = sum r (fun i => b (t+5+m+i)) := by
    apply sum_eq
    intro i hi
    exact outside _ (by omega) (by unfold m; omega)
  rw [sz,ssplit (t+5+m) r a,ssplit (t+5+m) r b,ssplit (t+5) m a,
    ssplit (t+5) m b,pre,post]
  unfold m
  omega

private theorem row_identity (n : Nat) (f : Field) (p : Plan)
    (v h : Bool) (t : Nat) (ht : t < 5*blocks n) :
    line n (actual n f) v h t + sum (2*n) (target p v h t) =
    line n (target p) v h t + sum (2*n) (hybrid n f p v h t) +
    line n (extra n f p) v h t +
    (if t+1=5*blocks n then line n (retained n f p) v h t else 0) := by
  have sz : 2*t+10 ≤ n := by unfold blocks at ht; omega
  have tr := subtotal sz (target p v h t) (hybrid n f p v h t) (by
    intro x hx off
    have h : ¬zone n t x := fun z => off z.2
    simp [hybrid,Nat.mod_eq_of_lt hx,graft,h])
  have split (i : Nat) (hi : i<n-2*t-10) :
      actual n f v h t (t+5+i) =
        extra n f p v h t (t+5+i) + retained n f p v h t (t+5+i) := by
    unfold extra retained
    split <;> omega
  have act := sum_eq split
  rw [plus] at act
  have gt (i : Nat) (hi : i<n-2*t-10) :
      hybrid n f p v h t (t+5+i) =
      (if t+1=5*blocks n then 0 else retained n f p v h t (t+5+i)) := by
    have z : zone n t (t+5+i) := ⟨ht,by omega,by omega⟩
    simp [hybrid,Nat.mod_eq_of_lt (show t+5+i<2*n by omega),graft,z,retained]
  rw [sum_eq gt] at tr
  change sum (n-2*t-10) _ + _ = sum (n-2*t-10) _ + _ + sum (n-2*t-10) _ +
      (if t+1=5*blocks n then sum (n-2*t-10) _ else 0)
  have z (w : Nat) : sum w (fun _ => 0) = 0 := by
    induction w with
    | zero => rfl
    | succ w ih => rw [ssplit w 1, ih]; rfl
  by_cases e : t+1=5*blocks n <;> simp only [e,ite_true,ite_false,z] at tr ⊢ <;> omega

private theorem last_only (n : Nat) (g : Nat → Nat) :
    sum n (fun i => if i+1=n then g i else 0) = if n=0 then 0 else g (n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    have z (w : Nat) : sum w (fun _ => 0) = 0 := by
      induction w with
      | zero => rfl
      | succ w ih => rw [ssplit w 1, ih]; rfl
    rw [ssplit n 1]
    have e : sum n (fun i => if i+1=n+1 then g i else 0) = sum n (fun _ => 0) :=
      sum_eq (fun i hi => ite_eq_right (by omega))
    rw [e,z]
    simp [sum]

theorem credit_side (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool) :
    sum (5*blocks n) (line n (actual n f) v h) + credit n f p v h =
      sum (5*blocks n) (line n (target p) v h) +
      sum (5*blocks n) (line n (extra n f p) v h) + clearSide n f p v h := by
  have e := sum_eq (row_identity n f p v h)
  simp only [plus,last_only] at e
  have eq : sum 3 (fun i => sum (2*n) (hybrid n f p v h (5*blocks n+i))) =
      sum 3 (fun i => sum (2*n) (target p v h (5*blocks n+i))) := by
    apply sum_eq
    intro i _
    apply sum_eq
    intro x hx
    have z : ¬zone n (5*blocks n+i) x := fun h => by have := h.1; omega
    simp [hybrid,Nat.mod_eq_of_lt hx,graft,z]
  have ub := hybrid_bound n hn f ok p v h
  unfold credit clearSide
  rw [← target_sum n p v h (blocks n)] at ub ⊢
  unfold Rigid.total at ub ⊢
  rw [ssplit (5*blocks n) 3,ssplit (5*blocks n) 3,eq] at ub ⊢
  omega

theorem credit_identity (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    amount n (actual n f) + credits n f p =
      arms (coreSide n) (blocks n) + amount n (extra n f p) + clearing n f p := by
  have := credit_side n hn f ok p false false
  have := credit_side n hn f ok p false true
  have := credit_side n hn f ok p true false
  have := credit_side n hn f ok p true true
  rw [← amount_target n hn p]
  simp only [amount_sides,credits,clearing]
  omega

/-- The portion of the cleared row strictly between the two ends.
This term is independent of every choice of phase. -/
def clearMiddle (n : Nat) (f : Field) (v h : Bool) : Nat :=
  let t := 5*blocks n-1
  if 5*blocks n=0 then 0 else
    sum (n-2*t-18) fun i => actual n f v h t (t+9+i)

def centralLoss (n : Nat) (f : Field) : Nat :=
  clearMiddle n f false false + clearMiddle n f false true +
  clearMiddle n f true false + clearMiddle n f true true

private theorem four_alternating {x t : Nat} (ht : t%5=4) (p : Plan) (v h : Bool) :
    sum 4 (fun i => target p v h t (x+i)) = 2 := by
  simp [sum,show List.range 4 = [0,1,2,3] by rfl,target,Diagonal.stripe,ht]
  omega

private theorem s_le {m : Nat} {a b : Nat → Nat} (h : ∀ i, i < m → a i ≤ b i) :
    sum m a ≤ sum m b := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    have hi := ih (fun i hi => h i (by omega))
    simpa [sum,List.range_succ] using Nat.add_le_add hi (h m (by omega))

private theorem rim_cap (n : Nat) (f : Field) (p : Plan) (v h : Bool)
    (t x : Nat) (ht : t+1=5*blocks n) (hr : ∀ i, i < 4 → rim n t (x+i)) :
    sum 4 (fun i => retained n f p v h t (x+i)) ≤ 2 := by
  rw [← four_alternating (x:=x) (t:=t) (by omega) p v h]
  apply s_le
  intro i hi
  simp [retained,hr i hi]
  exact Nat.min_le_right _ _

theorem side_clearing (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (v h : Bool) :
    clearMiddle n f v h ≤ clearSide n f p v h ∧
    clearSide n f p v h ≤ clearMiddle n f v h + 4 ∧
    clearMiddle n f v h ≤ coreSide n-16 := by
  unfold clearSide clearMiddle
  dsimp only
  by_cases e : 5*blocks n=0
  · simp [e]
  simp only [ite_eq_right e]
  let t := 5*blocks n-1
  let m := n-2*t-18
  have split := split_side n hn
  have hs : 20 ≤ coreSide n := by unfold coreSide; omega
  have hlast : t+1=5*blocks n := by unfold t; omega
  have len : n-2*t-10=4+m+4 := by unfold m; omega
  have meq : m = coreSide n-16 := by unfold m; omega
  let central := sum m (fun i => actual n f v h t (t+9+i))
  have mid : sum m (fun i => retained n f p v h t (t+5+(4+i))) = central := by
    apply sum_eq
    intro i hi
    have hr : ¬rim n t (t+5+(4+i)) := by unfold m at hi; unfold rim; omega
    rw [retained,ite_eq_right hr,show t+5+(4+i)=t+9+i by omega]
  have lo := rim_cap n f p v h t (t+5) hlast (by intro i hi; unfold rim; omega)
  have hi := rim_cap n f p v h t (t+5+(4+m)) hlast (by
    intro i hi; unfold m rim; omega)
  have cap : central ≤ m := by
    have bound : central ≤ sum m (fun _ => 1) := by
      apply s_le
      intro i hi
      unfold m at hi
      exact actual_bin ok v h t _ (by omega) (by omega)
    have one (u : Nat) : sum u (fun _ => 1) = u := by
      induction u with
      | zero => rfl
      | succ u ih => rw [ssplit u 1,ih]; rfl
    rw [one] at bound
    exact bound
  have row : line n (retained n f p) v h t =
      sum 4 (fun i => retained n f p v h t (t+5+i)) + central +
      sum 4 (fun i => retained n f p v h t (t+5+(4+m)+i)) := by
    change sum (n-2*t-10) _ = _
    rw [len,ssplit (4+m) 4,ssplit 4 m,mid]
    simp only [Nat.add_assoc]
  change central ≤ line n (retained n f p) v h t ∧
    line n (retained n f p) v h t ≤ central+4 ∧ central ≤ coreSide n-16
  omega

/-- Exactly eight boundary positions per side can depend on phase.
On the final H row four of those eight are necessarily zero. -/
theorem clearing_range (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    centralLoss n f ≤ clearing n f p ∧ clearing n f p ≤ centralLoss n f + 16 ∧
    centralLoss n f ≤ 4*(coreSide n-16) := by
  have := side_clearing n hn f ok p false false
  have := side_clearing n hn f ok p false true
  have := side_clearing n hn f ok p true false
  have := side_clearing n hn f ok p true true
  unfold clearing centralLoss
  omega

theorem clearing_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    clearing n f p ≤ 4*(coreSide n-12) ∧ 4*(coreSide n-12) ≤ 68 := by
  have := clearing_range n hn f ok p
  have s : 20 ≤ coreSide n ∧ coreSide n ≤ 29 := by unfold coreSide; omega
  omega

theorem clearing_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    clearing n f p ≤ 4*(coreSide n-8) ∧ 4*(coreSide n-8) ≤ 84 := by
  have := clearing_bound n hn f ok p
  omega

theorem phase_spread (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p q : Plan) :
    amount n (extra n f p) + credits n f q ≤ amount n (extra n f q) + credits n f p + 16 := by
  have := clearing_range n hn f ok p
  have := clearing_range n hn f ok q
  have := credit_identity n hn f ok p
  have := credit_identity n hn f ok q
  omega

/-- The entire phase dependence of V6's truncated unpaid criterion. -/
theorem unpaid_identity (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    unpaid n f p = over n f + 2*amount n (actual n f) -
      2*(arms (coreSide n) (blocks n)+clearing n f p) := by
  have := credit_identity n hn f ok p
  unfold unpaid
  omega

theorem unpaid_spread (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p q : Plan) :
    unpaid n f p ≤ unpaid n f q + 32 := by
  have := phase_spread n hn f ok p q
  unfold unpaid
  omega

end GuardStrips.Arms
