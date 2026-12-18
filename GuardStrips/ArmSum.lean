import GuardStrips.RingModel

/-!
Lengthening a frame by two keeps the initial corner fixed and moves the
last column two places right. The two inserted columns contain six prisoners.
-/

namespace GuardStrips.Rings

private def armColumn (cut : Bool) (n x : Nat) : Nat :=
  ((List.range 5).map fun y => arm cut (n%2) x y (n-1-x)).sum

private theorem fixed_arm_prefix (cut : Bool) (n : Nat) :
    (List.range (n-6)).map (armColumn cut (n+2)) =
    (List.range (n-6)).map (armColumn cut n) := by
  apply List.map_congr_left
  intro x hx
  have h := List.mem_range.mp hx
  simp only [armColumn, arm, show (n+2)%2 = n%2 by omega,
    show n+2-1-x ≠ 5 by omega, show n-1-x ≠ 5 by omega, and_false, ite_false]

private theorem last_arm_column (cut : Bool) (n : Nat) (hn : 11 ≤ n) :
    armColumn cut (n+2) (n-6+2) = armColumn cut n (n-6) := by
  have left : ¬ (n%2 = 0 ∧ n-6 < 6) := by omega
  have right : ¬ (n%2 = 0 ∧ n-6+2 < 6) := by omega
  simp only [armColumn, arm, show (n+2)%2 = n%2 by omega,
    show (n+2-1-(n-6+2)) = 5 by omega, show n-1-(n-6) = 5 by omega,
    show (n-6+2 == 0) = false by simp, show (n-6 == 0) = false by simp; omega,
    left, right, show ¬(n-6 < 5) by omega, show ¬(n-6+2 < 5) by omega,
    ite_false, show (n-6+2+n%2)%2 = (n-6+n%2)%2 by omega]

private theorem middle_arm_column (cut : Bool) (n x : Nat)
    (hx : 5 ≤ x) (he : n%2 = 0 → 6 ≤ x) (hr : x+6 < n) :
    armColumn cut n x = 2 + 2 * ((x+n%2)%2) := by
  have left : ¬ (n%2 = 0 ∧ x < 6) := by omega
  simp [armColumn, show List.range 5 = [0,1,2,3,4] by rfl, arm,
    show x ≠ 0 by omega, left, show n-1-x ≠ 5 by omega, show ¬ (x < 5) by omega]
  omega

private theorem arm_grows (cut : Bool) (n : Nat) (hn : 11 ≤ n) :
    ((List.range (n+2-5)).map (armColumn cut (n+2))).sum =
    ((List.range (n-5)).map (armColumn cut n)).sum + 6 := by
  have six : armColumn cut (n+2) (n-6) + armColumn cut (n+2) (n-6+1) = 6 := by
    rw [middle_arm_column _ _ _ (by omega) (by omega) (by omega),
        middle_arm_column _ _ _ (by omega) (by omega) (by omega)]
    omega
  rw [show n+2-5 = n-6+3 by omega, show n-5 = n-6+1 by omega]
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, fixed_arm_prefix,
    last_arm_column cut n hn]
  omega

/-- Exact contribution of one quarter of a width-five square frame.
The cut in the outermost corner removes exactly one prisoner per arm. -/
theorem arm_count (cut : Bool) (n : Nat) (hn : 11 ≤ n) :
    ((List.range (n-5)).map fun x =>
      ((List.range 5).map fun y => arm cut (n%2) x y (n-1-x)).sum).sum +
        (if cut then 1 else 0) = 3*n-15 := by
  change ((List.range (n-5)).map (armColumn cut n)).sum + _ = _
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 13
    · have h : n = 11 ∨ n = 12 := by omega
      rcases h with rfl | rfl <;> cases cut <;> decide
    · have prev := ih (n-2) (by omega) (by omega)
      have step := arm_grows cut (n-2) (by omega)
      rw [show n-2+2 = n by omega] at step
      omega

end GuardStrips.Rings
