import GuardStrips.LayerExampleWall

/-! # Horizontal or vertical buffered bands

A band of eight consecutive coordinates is too thin to contain both
ends of a translated clash. Leave two coordinates on each side of
each cut free of insertions; deletions need no restriction. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings
set_option maxHeartbeats 1400000

def axis (xdir : Bool) (p : Point) : Nat := if xdir then p.1 else p.2

def cut (xdir : Bool) (t : Nat) (p : Point) : Nat :=
  if axis xdir p < t then 0 else 1

def band (xdir : Bool) (t : Nat) (p : Point) : Prop :=
  let x := axis xdir p
  (t≤x+10 ∧ x+3≤t) ∨ (t+2≤x ∧ x≤t+9)

instance (b : Bool) (t : Nat) (p : Point) : Decidable (band b t p) := by
  unfold band
  infer_instance

variable {n : Nat} {f : Field} {b : Bool} {t : Nat} {p q : Point} {c : Point → Nat}

private theorem projected (b : Bool) (h : close p q) :
    axis b p ≤ axis b q+2 ∧ axis b q ≤ axis b p+2 := by
  unfold close at h
  cases b <;> simp [axis] <;> omega

private theorem no_clash (b : Bool)
    (narrow : ∀ a ∈ plus n f, ∀ p ∈ plus n f, c a=c p → axis b a ≤ axis b p+7) :
    Apart (plus n f) c := by
  intro a ma p mp e k pos near
  have u := narrow a ma p mp e
  have d := (projected b near).2
  cases b <;> simp [axis] at d u <;> omega

theorem two (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (active : ∀ p ∈ plus n f, band b t p) :
    Split (plus n f) (minus n f) (pieces (plus n f) (minus n f) (cut b t) 2) := by
  apply colouring hn ok supp
  · intro p _
    unfold cut
    split <;> omega
  · intro p m q _ near
    have u := projected b near
    have r := active p m
    unfold band at r
    unfold cut
    split <;> split <;> omega
  · apply no_clash b
    intro a ma p mp e
    have u := active a ma
    have v := active p mp
    unfold band at u v
    unfold cut at e
    split at e <;> split at e <;> omega

def stripe (xdir : Bool) (offset : Nat) (p : Point) := (axis xdir p + offset)/12

/-- Arbitrarily many bands; the offset permits any position of the cuts. -/
theorem repeated (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (active : ∀ p ∈ plus n f, 2 ≤ (axis b p+t)%12 ∧ (axis b p+t)%12 ≤ 9) :
    Split (plus n f) (minus n f)
      (pieces (plus n f) (minus n f) (stripe b t) ((n+t+11)/12)) := by
  apply colouring hn ok supp
  · intro p m
    have u := cells_mem.mp (change_mem m)
    unfold stripe axis
    split <;> omega
  · intro p m q _ near
    have u := projected b near
    have v := active p m
    unfold stripe
    omega
  · apply no_clash b
    intro a ma p mp e
    have u := active a ma
    have v := active p mp
    unfold stripe at e
    omega

end GuardStrips.SquareHall.Layer.Wall
