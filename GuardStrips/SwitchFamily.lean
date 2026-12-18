import GuardStrips.SwitchLaw
import GuardStrips.SwitchCount
import GuardStrips.SwitchDistance
import GuardStrips.WedgeBound

/-! Entropy and non-rigidity in the sharp collar class.
An injection on actual in-board coordinates; no quotient by symmetry. -/
namespace GuardStrips.Arms.Switch
open Rings Band

def setting (m : Nat) (i : Fin (2^(m*m))) : Choice :=
  fun a b => i.val.testBit (m*a+b)

noncomputable def layout (n m : Nat) (i : Fin (2^(m*m))) : Field :=
  board n m (setting m i)

theorem decode (n m : Nat) (hn : 20*m+60 ≤ n) (i j : Fin (2^(m*m)))
    (eq : ∀ x y, x<n → y<n → layout n m i x y = layout n m j x y) :
    i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases h : l < m*m
  · have pos : 0 < m := by
      cases m with
      | zero => simp at h
      | succ m => omega
    have ha := (Nat.div_lt_iff_lt_mul pos).mpr h
    have hb := Nat.mod_lt l pos
    have z := eq (X m (l%m)+1) (Y (l/m)) (by unfold X; omega) (by unfold Y; omega)
    unfold layout at z
    rw [occupied_at n m hn _ _ _ ha hb,occupied_at n m hn _ _ _ ha hb] at z
    simp only [setting,Nat.div_add_mod] at z
    cases a : i.val.testBit l <;> cases b : j.val.testBit l <;> simp_all
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt big),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt big)]

theorem family (n m : Nat) (hn : 20*m+60 ≤ n) :
    (∀ i, legal n (layout n m i) ∧ edgeDistance n (layout n m i) (Witness.plan n) = 0 ∧
      5*total n (layout n m i) + Corner.adjustment (n%20) = 3*n^2+n) ∧
    (∀ i j, (∀ x y, x<n → y<n → layout n m i x y = layout n m j x y) → i=j) := by
  refine ⟨?_,decode n m hn⟩
  intro i
  refine ⟨board_legal n m hn _,board_edge n m hn _,?_⟩
  unfold layout
  rw [board_count n m hn]
  exact (BandRepair.repaired_count n (by omega)).symm

def size (n : Nat) := (n-60)/20

noncomputable def farBoard (n : Nat) := board n (size n) allOn

theorem separation (n : Nat) (hn : 160 ≤ n) :
    legal n (farBoard n) ∧ edgeDistance n (farBoard n) (Witness.plan n) = 0 ∧
    5*total n (farBoard n) + Corner.adjustment (n%20) = 3*n^2+n ∧
    ∀ p, n^2 ≤ 400 * distance n (farBoard n) p := by
  have hs : 20*size n + 60 ≤ n := by unfold size; omega
  refine ⟨board_legal n _ hs _,board_edge n _ hs _,?_,?_⟩
  · unfold farBoard
    rw [board_count n _ hs]
    exact (BandRepair.repaired_count n (by omega)).symm
  intro p
  have d : n ≤ 40*size n := by unfold size; omega
  have zz : n^2 ≤ 400 * (4*(size n*size n)) := by
    rw [Nat.pow_two,show 400 * (4*(size n*size n)) = (40*size n)*(40*size n) by grind]
    exact Nat.mul_le_mul d d
  exact Nat.le_trans zz (Nat.mul_le_mul_left _ (four_distance n _ hs p))

theorem far_fifth : Fifth (fun n => total n (farBoard n)) := by
  intro c
  refine ⟨160+c*34,?_⟩
  intro n hn
  have z := (separation n (by omega)).2.2.1
  have b := Corner.adjustment_le n
  have a : 5*total n (farBoard n) - (3*n^2+n) = 0 := by omega
  have d : 3*n^2+n-5*total n (farBoard n) ≤ 34 := by omega
  exact ⟨by simp [a],Nat.le_trans (Nat.mul_le_mul_left c d) (by omega)⟩

theorem far_not_small (p : Nat → Plan) :
    ¬ Small (fun n => distance n (farBoard n) (p n)) := by
  intro h
  obtain ⟨N,H⟩ := h 400
  let n := N+160
  have a : 400 * distance n (farBoard n) (p n) ≤ n := H n (by unfold n; omega)
  have b := (separation n (by unfold n; omega)).2.2.2 (p n)
  have c := Nat.mul_le_mul_right n (show 2 ≤ n by unfold n; omega)
  rw [Nat.pow_two] at b
  have d : 2 ≤ n := by unfold n; omega
  omega

end GuardStrips.Arms.Switch
