import GuardStrips.BandWindow

/-!
# One-sided control of the diagonal stencil

The seven-layer block test only requires a *subset* of the actual arm
occupants. Delete the others, leaving the diagonal words unchanged.
This reduces the one-sided test to the previously verified exact one.
-/
namespace GuardStrips.Arms
open Rings Band
variable {n j : Nat} {f g : Field} {e s : Bool} {p : Phase}

theorem legal_of_le (ok : legal n f) (sub : ∀ x y, g x y ≤ f x y) : legal n g := by
  intro x y hx hy
  by_cases empty : g x y = 0
  · exact Or.inl empty
  have h := sub x y
  rcases ok x y hx hy with o|⟨o,hf⟩
  · omega
  refine Or.inr ⟨by omega,?_⟩
  have u (i k : Nat) : window g n x y i k ≤ window f n x y i k := by
    unfold window pad
    split
    · exact Nat.le_refl _
    · exact sub _ _
  have mono : around (window g n x y) ≤ around (window f n x y) := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (u _ _) (u _ _)) (u _ _))
        (u _ _)) (u _ _)) (u _ _)) (u _ _)) (u _ _)
  omega

def axis (n : Nat) (high : Bool) (x : Nat) := if high then n-1-x else x

private theorem twice {x : Nat} (h : x < n) : axis n e (axis n e x) = x := by
  unfold axis; split <;> omega

private def cropped (n : Nat) (f : Field) (e s : Bool) (p : Phase) : Field := fun x y =>
  let X := axis n e x
  let Y := axis n s y
  if X ≤ Y+4 ∧ Y ≤ X+4 then f x y
  else min (f x y) (cell p (min X Y) (X+8-Y) 0)

private theorem cropped_legal (ok : legal n f) : legal n (cropped n f e s p) := by
  apply legal_of_le ok
  intro x y
  unfold cropped
  dsimp only
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem cropped_trace (hn : 2*j+30 ≤ n) {t : Nat} (ht : t ≤ j+6) :
    trace n (cropped n f e s p) e s t = trace n f e s t := by
  have all (i : Nat) (hi : i ∈ List.range 9) :
      view n (cropped n f e s p) e s t i = view n f e s t i := by
    have := List.mem_range.mp hi
    change cropped n f e s p (axis n e (t+(i-4))) (axis n s (t+(4-i))) = _
    simp only [cropped,twice (show t+(i-4)<n by omega),twice (show t+(4-i)<n by omega)]
    rw [ite_eq_left (by omega)]
    rfl
  have bits : ((List.range 9).map fun i => decide (view n (cropped n f e s p) e s t i = 1)) =
      ((List.range 9).map fun i => decide (view n f e s t i = 1)) := by
    apply List.map_congr_left
    intro i hi
    rw [all i hi]
  apply Fin.ext
  exact congrArg (fun b : List Bool => (BitVec.ofBoolListLE b).toNat) bits

/-- Only vacancies in the prescribed pattern can obstruct a compatible block. -/
theorem arm_subset (ok : legal n f) (hn : 2*j+30 ≤ n) (hj : j%5=0)
    (sub : ∀ t z, j ≤ t → t ≤ j+6 → z ≤ 16 → z < 4 ∨ 12 < z →
      cell p t z 0 ≤ sample n f e s t z) : blockOK (trace n f e s) j = true := by
  have agree : ArmMatch n (cropped n f e s p) e s j p := by
    intro t z lo hi hz out
    change cropped n f e s p (axis n e (t+(z-8))) (axis n s (t+(8-z))) = _
    simp only [cropped,twice (show t+(z-8)<n by omega),twice (show t+(8-z)<n by omega)]
    rw [ite_eq_right (by omega),show min (t+(z-8)) (t+(8-z)) = t by omega,
      show t+(z-8)+8-(t+(8-z))=z by omega]
    exact Nat.min_eq_right (sub t z lo hi hz out)
  have h := arm_block (cropped_legal ok) hn hj agree
  unfold blockOK at h ⊢
  simp only [cropped_trace hn (show j ≤ j+6 by omega),
    cropped_trace hn (show j+1 ≤ j+6 by omega),cropped_trace hn (show j+2 ≤ j+6 by omega),
    cropped_trace hn (show j+3 ≤ j+6 by omega),cropped_trace hn (show j+4 ≤ j+6 by omega),
    cropped_trace hn (show j+5 ≤ j+6 by omega),cropped_trace hn (Nat.le_refl (j+6))] at h
  exact h

end GuardStrips.Arms
