import GuardStrips.WedgeEdge

/-! Embed exactly the observed straight trapezoid, with no extra
population in the complementary portion of the cylinder. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum)

private theorem sc (k c : Nat) : sum k (fun _ => c) = k*c := by
  unfold sum
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,ih,Nat.succ_mul]

private theorem split_sum (k l : Nat) (a : Nat → Nat) :
    sum (k+l) a = sum k a + sum l (fun i => a (k+i)) := by
  simp [sum,List.range_add,Function.comp_def]

private theorem seq {k : Nat} {a b : Nat → Nat}
    (hyp : ∀ i, i < k → a i = b i) : sum k a = sum k b :=
  congrArg List.sum (List.map_congr_left fun i hi => hyp i (List.mem_range.mp hi))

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

theorem exchange_count (n : Nat) (hn : 20 ≤ n) (g : Values) (v h : Bool) :
    Rigid.total (5*blocks n+3) (2*n)
      (fun t j => if zone n t (j%(2*n)) then g v h t (j%(2*n)) else 0) =
    Rigid.sum (5*blocks n) (line n g v h) := by
  let F (t j : Nat) := if zone n t (j%(2*n)) then g v h t (j%(2*n)) else 0
  change sum (5*blocks n+3) (fun t => sum (2*n) (F t)) = _
  have endcap : sum 3 (fun i => sum (2*n) (F (5*blocks n+i))) = 0 := by
    have empty (i : Nat) : F (5*blocks n+i) = fun _ => 0 := by
      funext j
      unfold F
      exact ite_eq_right (by unfold zone; omega)
    simp [empty,sc]
  rw [split_sum,endcap,Nat.add_zero]
  apply seq
  intro t ht
  have len := split_side n hn
  have hs : 20 ≤ coreSide n := by unfold coreSide; omega
  have row : sum (2*n) (F t) = sum (2*n) (padded n t (g v h t)) := by
    apply seq
    intro j hj
    simp [F,Nat.mod_eq_of_lt hj,zone,ht,padded]
  rw [row,pad_sum (by omega)]
  rfl

theorem exchange_mono (n : Nat) (a b : Values)
    (le : ∀ v h t x, zone n t x → a v h t x ≤ b v h t x) :
    amount n a ≤ amount n b := by
  let z : Values := fun _ _ _ _ => 0
  have m : amount n a + amount n z ≤ amount n b :=
    amount_pair (by intro v h t x hz; exact le v h t x hz)
  exact Nat.le_trans (Nat.le_add_right _ _) m

end GuardStrips.Arms
