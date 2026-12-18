import GuardStrips.CornerNormalTemplate

/-! The Hall condition is equivalent to absence of an improving finite
modification of a single infinite template. There are no quantifiers
over board orders or orientations in TemplateStable. -/
namespace GuardStrips.SquareHall
open Rings
set_option maxHeartbeats 1200000

namespace Normal
variable {a b : Field} {n m : Nat}

private theorem congruent (ok : legal n a)
    (same : ∀ x y, x<n → y<n → a x y=b x y) :
    legal n b ∧ total n a = total n b := by
  constructor
  · intro x y hx hy
    have near : around (window b n x y) = around (window a n x y) := by
      have e (i j : Nat) : window b n x y i j = window a n x y i j := by
        unfold window pad
        split
        · rfl
        · exact (same _ _ (by omega) (by omega)).symm
      simp only [around,e]
    rw [near,← same _ _ hx hy]
    exact ok x y hx hy
  · rw [total_cells,total_cells]
    apply congrArg List.sum
    exact List.map_congr_left (fun p hp => same _ _ (cells_mem.mp hp).1 (cells_mem.mp hp).2)

theorem template_board (h : TemplateStable) (room : 2*m+52≤n) (lo : 12≤m)
    (ok : legal n a) (inside : ∀ p ∈ changeSet n a (reference n), box m p.1 p.2) :
    total n a ≤ total n (reference n) := by
  let f : Field := fun x y => if box m x y then a x y else template x y
  have support : Supported m f := fun _ _ out => ite_eq_right out
  have base : legal n (reference n) := BandRepair.repaired_legal n (by omega)
  have eq (x y : Nat) (hx : x<n) (hy : y<n) : a x y = paste m n f x y := by
    unfold paste f
    split
    · rfl
    · rename_i out
      apply Classical.byContradiction
      intro dif
      exact out (inside (x,y) ((changeSet_mem ok base).mpr ⟨cells_mem.mpr ⟨hx,hy⟩,dif⟩))
  obtain ⟨valid,score⟩ := congruent ok eq
  have := h m lo f support ((paste_iff room support).mp valid)
  have := paste_count room support
  omega

theorem paste_support (room : 2*m+52≤n) {f : Field} (h : Supported m f) (ok : Checked m f) :
    ∀ p ∈ changeSet n (paste m n f) (reference n), NW n p := by
  intro p hp
  have dif := ((changeSet_mem ((paste_iff room h).mpr ok)
    (BandRepair.repaired_legal n (by omega))).mp hp).2
  unfold paste at dif
  split at dif
  · rename_i inside
    unfold box at inside
    unfold NW
    omega
  · contradiction

end Normal

open Normal

theorem nw_iff_template : NWStable ↔ TemplateStable := by
  constructor
  · intro h m _ f support ok
    let n := 20*m+60
    have room : 2*m+52≤n := by unfold n; omega
    have := h n (by omega) (by unfold n;omega) _ ((paste_iff room support).mpr ok)
      (paste_support room support ok)
    have := paste_count room support
    omega
  · intro h n hn _ f ok support
    by_cases large : 78≤n
    · let m := (n-54)/2+1
      apply template_board (m:=m) h (by unfold m; omega) (by unfold m; omega) ok
      intro p hp
      have w := support p hp
      unfold NW at w
      unfold box m
      omega
    · have empty : changeSet n f (reference n) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        have w := support p hp
        unfold NW at w
        omega
      obtain ⟨e,d⟩ := List.append_eq_nil_iff.mp empty
      have a := balance ok (BandRepair.repaired_legal n hn)
      rw [e,d] at a
      exact Nat.le_of_eq (Nat.add_right_cancel a)

theorem regular_iff_template : RegularHall ↔ TemplateStable :=
  regular_iff_nw.trans nw_iff_template

end GuardStrips.SquareHall
