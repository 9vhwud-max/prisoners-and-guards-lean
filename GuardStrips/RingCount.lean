import GuardStrips.RingSum
import GuardStrips.ArmSum

/-! A complete frame contributes exactly three fifths of its area before
the four outer cuts. The innermost seed supplies the remaining surplus. -/
namespace GuardStrips.Rings

theorem total_step (cut : Bool) (n : Nat) (hn : 22 ≤ n) :
    total n (paint cut n) + (if cut then 4 else 0) =
      total (n-10) (paint false (n-10)) + (12*n-60) := by
  rw [frame_decomp cut n hn]
  have arm := arm_count cut n (by omega)
  cases cut <;> simp only [Bool.false_eq_true, ite_false, ite_true] at arm ⊢ <;> omega

private theorem frame_area (n : Nat) (hn : 22 ≤ n) :
    3 * (n-10)^2 + 5 * (12*n-60) = 3 * n^2 := by
  have poly (k : Nat) : 3 * k^2 + 5 * (12*k+60) = 3 * (k+10)^2 := by grind
  rw [show 12*n-60 = 12*(n-10)+60 by omega, poly, Nat.sub_add_cancel (by omega)]

private theorem seed_eq (cut : Bool) (n : Nat) (hn : n < 22) :
    paint cut n = seed cut n := by
  funext x y
  rw [paint, ite_eq_left hn]

private theorem core_seeds :
    ∀ i : Fin 22, 12 ≤ i.val → 3 * i.val^2 + 8 ≤ 5 * total i.val (seed false i.val) := by
  decide +kernel

private theorem outer_seeds :
    ∀ i : Fin 22, 3 * i.val^2 ≤ 5 * total i.val (seed true i.val) + 12 := by
  decide +kernel

/-- Before any cuts, every side ≥ 12 has a surplus of at least 8/5. -/
theorem core_count (n : Nat) (hn : 12 ≤ n) :
    3 * n^2 + 8 ≤ 5 * total n (paint false n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 22
    · rw [seed_eq false n small]
      exact core_seeds ⟨n, small⟩ hn
    · have prev := ih (n-10) (by omega) (by omega)
      have step := total_step false n (by omega)
      simp at step
      have area := frame_area n (by omega)
      omega

/-- Only the outermost frame loses four prisoners, irrespective of depth. -/
theorem square_count (n : Nat) : 3 * n^2 ≤ 5 * total n (paint true n) + 12 := by
  by_cases small : n < 22
  · rw [seed_eq true n small]
    exact outer_seeds ⟨n, small⟩
  · have prev := core_count (n-10) (by omega)
    have step := total_step true n (by omega)
    simp at step
    have area := frame_area n (by omega)
    omega

end GuardStrips.Rings
