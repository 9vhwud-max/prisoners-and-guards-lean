import GuardStrips.FoldGlobal
import GuardStrips.FoldQuotient

/-! # Multiple sheets of the periodic template

Each sheet has its own insertion and deletion lists. A split accounts
for each occurrence in the original edit, not just each phase, exactly
once. Local safety is tested *after* allocating the deletion lists.
-/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

structure Sheet where
  add : List Point
  del : List Point

def image (B : Sheet) : Field := fun x y =>
  if Fold.phase (x,y) ∈ B.add.map Fold.phase then 1
  else if Fold.phase (x,y) ∈ B.del.map Fold.phase then 0 else template x y

def Sound (B : Sheet) : Prop :=
  (B.add.map Fold.phase).Nodup ∧ ∀ p ∈ B.add, ∀ z, Fold.sees z p → Fold.check (image B) z

structure Split (E H : List Point) (bs : List Sheet) : Prop where
  inputs : (bs.flatMap Sheet.add).Perm E
  outputs : (bs.flatMap Sheet.del).Perm H
  safe : ∀ b ∈ bs, Sound b

/-- A sheet on a given source: no arbitrary extra hole may be invented. -/
def Uses (E H : List Point) (b : Sheet) := b.add ⊆ E ∧ b.del ⊆ H

end GuardStrips.SquareHall.Layer
