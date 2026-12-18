import GuardStrips.LayerExampleWall
import GuardStrips.RigidCutActive

/-! # Colour by active components
Only active incidences have to remain in the same sheet: undo the
other colours first, then fold this legal sub-edit as a whole. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings Hall RigidCut
set_option maxHeartbeats 1600000

def United (n : Nat) (f : Field) (c : Point → Nat) :=
  ∀ p ∈ plus n f, ∀ q ∈ minus n f, Active n f p q → c p = c q

variable {n k : Nat} {f : Field} {c : Point → Nat}

private theorem eq_part {E : List Point} {a b : Point → Bool} {i : Nat}
    (h : ∀ p, p ∈ E.filter a ↔ p ∈ part (E.filter b) c i) :
    E.filter a = part (E.filter b) c i := by
  unfold part at *
  rw [List.filter_filter] at h ⊢
  apply List.filter_congr
  intro p mp
  apply Bool.eq_iff_iff.mpr
  simpa only [List.mem_filter,mp,true_and] using h p

theorem active_sound (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (same : United n f c) (diff : Apart (plus n f) c) (i : Nat) :
    Sound (piece (plus n f) (minus n f) c i) := by
  let g := undo n f (fun p => c p ≠ i) (fun p => c p ≠ i)
  have okg : legal n g := by
    apply safe_undo hn ok
    intro p mp q mq keep rest edge
    exact rest ((same p mp q mq edge).symm.trans (Classical.not_not.mp keep))
  have pa : plus n g = part (plus n f) c i := by
    apply eq_part
    intro p
    change p ∈ plus n g ↔ p ∈ part (plus n f) c i
    unfold g
    rw [part_mem,undo_plus,Classical.not_not]
  have pd : minus n g = part (minus n f) c i := by
    apply eq_part
    intro p
    change p ∈ minus n g ↔ p ∈ part (minus n f) c i
    unfold g
    rw [part_mem,undo_minus,Classical.not_not]
  have gs : ∀ p ∈ changeSet n g (reference n), NW n p := by
    intro p m
    apply supp
    apply List.mem_append.mpr
    rcases List.mem_append.mp m with a|d
    · exact .inl (undo_plus.mp a).1
    exact .inr (undo_minus.mp d).1
  have da : Apart (plus n g) (fun _ => 0) := by
    rw [pa]
    intro p mp q mq _
    obtain ⟨a,b⟩ := part_mem.mp mp
    obtain ⟨d,e⟩ := part_mem.mp mq
    exact diff p a q d (b.trans e.symm)
  have h := class_sound hn okg gs (fun _ _ _ _ _ => rfl) da 0
  rw [pa,pd] at h
  simpa [piece,part] using h

theorem active_colouring (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (bound : ∀ p ∈ changeSet n f (reference n), c p < k)
    (same : United n f c) (diff : Apart (plus n f) c) :
    Split (plus n f) (minus n f) (pieces (plus n f) (minus n f) c k) := by
  constructor
  · rw [pieces,List.flatMap_map]
    exact partition (extras_nodup _ _ _) (fun p m => bound p (List.mem_append.mpr (.inl m)))
  · rw [pieces,List.flatMap_map]
    exact partition (holes_nodup _ _ _) (fun p m => bound p (List.mem_append.mpr (.inr m)))
  intro b mb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mb
  exact active_sound hn ok supp same diff j

end GuardStrips.SquareHall.Layer.Wall
