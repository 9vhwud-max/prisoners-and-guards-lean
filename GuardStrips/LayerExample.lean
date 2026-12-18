import GuardStrips.LayerExampleBands
import GuardStrips.FoldSharp

/-! # Four exact two-sheet examples

The old one-sheet obstructions are genuine even if the input and
output lists are reordered. Yet a common vertical cut at column 22
resolves every example with no omitted insertion or reused deletion. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings RigidCut.FoldExample
set_option maxHeartbeats 1600000

def sheets (e : Example) := pieces e.A e.D (cut true 22) 2

theorem sheets_length (e : Example) : (sheets e).length = 2 := by
  simp [sheets,pieces]

variable {e : Example}

/-- The explicitly occupied overload survives all reordering. -/
theorem not_one (h : Source e) (seen : ∃ p ∈ e.A, Fold.sees e.centre p) (b : Sheet) :
    ¬Split (plus 120 (board e)) (minus 120 (board e)) [b] := by
  intro bad
  have a : b.add.Perm e.A := by simpa [h.add] using bad.inputs
  have d : b.del.Perm e.D := by simpa [h.del] using bad.outputs
  have eq : image b = lift e.A e.D := by
    funext x y
    have p : Fold.phase (x,y) ∈ b.add.map Fold.phase ↔ key (x,y) ∈ e.A.map key :=
      (a.map Fold.phase).mem_iff
    have q : Fold.phase (x,y) ∈ b.del.map Fold.phase ↔ key (x,y) ∈ e.D.map key :=
      (d.map Fold.phase).mem_iff
    simp only [image,lift,p,q]
  obtain ⟨p,m,s⟩ := seen
  have chk := (bad.safe b List.mem_cons_self).2 p (a.mem_iff.mpr m) _ s
  rw [eq] at chk
  change test 8 (view (lift e.A e.D) e.centre.1 e.centre.2) at chk
  obtain ⟨_,_,u,v⟩ := h.overload
  have mid : view (lift e.A e.D) e.centre.1 e.centre.2 1 1 = 1 := u
  unfold test at chk
  omega

structure Exact (e : Example) : Prop where
  original : Source e
  witness : Split (plus 120 (board e)) (minus 120 (board e)) (sheets e)
  minimum : ∀ bs, Split (plus 120 (board e)) (minus 120 (board e)) bs → 2 ≤ bs.length

theorem exact_two (h : Source e) (seen : ∃ p ∈ e.A, Fold.sees e.centre p)
    (buffer : ∀ p ∈ e.A, band true 22 p) : Exact e := by
  refine ⟨h,?_,?_⟩
  · have a : ∀ p ∈ plus 120 (board e), band true 22 p := h.add.symm ▸ buffer
    have u := two (by decide) h.legal h.nw a
    rw [h.add,h.del] at u ⊢
    exact u
  intro bs u
  cases bs with
  | nil =>
    have p := u.inputs.mem_iff.mpr (show e.drop ∈ plus 120 (board e) by
      rw [h.add];exact h.member)
    simp at p
  | cons b bs =>
    cases bs with
    | nil => exact False.elim (not_one h seen b u)
    | cons c cs => simp

theorem small_two : Exact small := by
  apply exact_two (source certificates.1)
  · exact ⟨(16,23),by decide,by unfold Fold.sees;decide⟩
  · decide +kernel

theorem marked_two : Exact marked := by
  apply exact_two (source certificates.2.1)
  · exact ⟨(26,27),by decide,by unfold Fold.sees;decide⟩
  · decide +kernel

theorem paid_two : Exact paid := by
  apply exact_two (source certificates.2.2)
  · exact ⟨(14,15),by decide,by unfold Fold.sees;decide⟩
  · decide +kernel

theorem sharp_two : Exact Fold.Sharp.five := by
  apply exact_two Fold.Sharp.original
  · exact ⟨(18,14),by decide,by unfold Fold.sees;decide⟩
  · decide +kernel

end GuardStrips.SquareHall.Layer.Wall
