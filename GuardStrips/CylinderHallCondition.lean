import GuardStrips.CylinderHallCount
import GuardStrips.HallModel

/-!
# Exact Hall deficiency of cylinder holes

The V7 cut is applied to predicates on the *actual* sites. The full cut
and the complement of a neighbourhood convert it into Hall's condition
in the opposite direction, with zero slack there.
-/

namespace GuardStrips.Arms.Exchange
open Rings Hall

open Classical in
private noncomputable def maskOf (P : Site → Prop) : Mask :=
  fun v h t x => decide (P (v,h,t,x))

private theorem maskOf_true {P : Site → Prop} {v h : Bool} {t x : Nat} :
    maskOf P v h t x = true ↔ P (v,h,t,x) := by
  simp [maskOf]

/-- Any cover of the selected holes has to pay their excess above the
cylinder credits. -/
theorem predicate_cut (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (P Q : Site → Prop)
    (safe : ∀ a ∈ holes n f p, ∀ b ∈ surplus n f p, P a → conflict a b → Q b) :
    count (holes n f p) P ≤ count (surplus n f p) Q + credits n f p := by
  have c : Covers n f p (maskOf P) (maskOf Q) := by
    intro v h t x u y za zb tu ut xy yx inc live
    unfold gain at inc
    split at inc
    · rename_i hp
      exact maskOf_true.mpr (safe (v,h,t,x) (holes_mem.mpr ⟨za,by omega⟩)
        (v,h,u,y) (surplus_mem.mpr ⟨zb,live⟩) (maskOf_true.mp hp) ⟨rfl,rfl,tu,ut,xy,yx⟩)
    · omega
  have e := credit_cut hn ok c
  rw [← holes_count n f,← surplus_count n hn f ok] at e
  exact e

/-- Exact Hall threshold in the holes-to-surplus direction. -/
theorem deficiency (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (d : Nat) :
    Condition (holes n f p) (surplus n f p) conflict d ↔ credits n f p ≤ d := by
  constructor
  · intro c
    have h := c (fun _ => True)
    rw [count_true,full_size n hn f ok p] at h
    have := count_le (surplus n f p) (near (holes n f p) conflict (fun _ => True))
    omega
  · intro bound P
    exact Nat.le_trans (predicate_cut n hn f ok p P (near (holes n f p) conflict P)
      (fun a ha _ _ pa rel => ⟨a,ha,pa,rel⟩)) (Nat.add_le_add_left bound _)

/-- Complements remove the whole slack. Each set of surplus cells sees
at least its size in distinct holes, not merely a radius-two witness
per cell. -/
theorem reverse_condition (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) : Condition (surplus n f p) (holes n f p) conflict 0 := by
  intro P
  have a := predicate_cut n hn f ok p
    (fun y => ¬near (surplus n f p) conflict P y) (fun x => ¬P x)
    (fun _ _ b hb notnear rel pb => notnear ⟨b,hb,pb,conflict_symm rel⟩)
  have := count_complement (surplus n f p) P
  have := count_complement (holes n f p) (near (surplus n f p) conflict P)
  have := full_size n hn f ok p
  omega

end GuardStrips.Arms.Exchange
