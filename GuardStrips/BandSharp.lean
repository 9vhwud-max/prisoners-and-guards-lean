import GuardStrips.BandFreeBound

/-! Sharp one-block overrun. This makes no claim that all blocks
on a board can simultaneously realize the local maximum. -/
namespace GuardStrips.Band
open Rings

def sevenMasks : List Nat := [511,419,345,349,495,387,409]

def example40 (x y : Nat) : Nat :=
  let t := min x y
  if 5 ≤ t ∧ t ≤ 11 ∧ x ≤ y+4 ∧ y ≤ x+4 then
    ((sevenMasks[t-5]?).getD 0 |>.testBit (4+x-y)).toNat
  else 0

private theorem example_check :
    (List.range 40).all (fun x => (List.range 40).all fun y =>
      decide (example40 x y = 0 ∨ (example40 x y = 1 ∧
        2*around (window example40 40 x y) ≤ span 40 x * span 40 y - 1))) = true ∧
    total 40 example40 = 42 ∧
    stepCost (trace 40 example40 false false) 5 = 66 ∧
    allowance (trace 40 example40 false false) 5 = 53 ∧
    blockOK (trace 40 example40 false false) 5 = false := by
  native_decide

theorem example_legal : legal 40 example40 := by
  intro x y hx hy
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp example_check.1 x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy))

theorem sharp_step :
    (∀ n j f, legal n f → 2*j+30 ≤ n → ∀ e s,
      stepCost (trace n f e s) j - allowance (trace n f e s) j ≤ 13) ∧
    (∃ f, legal 40 f ∧ total 40 f = 42 ∧ blockOK (trace 40 f false false) 5 = false ∧
      stepCost (trace 40 f false false) 5 - allowance (trace 40 f false false) 5 = 13) := by
  constructor
  · intro n j f ok room e s
    have := Free.step_bound ok room e s
    unfold allowance
    omega
  · obtain ⟨cnt,h,k,b⟩ := example_check.2
    exact ⟨example40,example_legal,cnt,b,by omega⟩

end GuardStrips.Band
