import GuardStrips.ThawExample
import GuardStrips.FrostCross
import GuardStrips.ClusterPrice

/-! # Saturated restorations need not imply a deficit -/
namespace GuardStrips.SquareHall.ForkExample
open Rings Wing Hall RigidCut RigidCut.ForkLocal Thaw ThawExample Fork
set_option maxHeartbeats 1200000

/-- The ordinary residual obstruction occurs for an actual maximal
pair, even though not one request is missed. -/
theorem sharpness :
    legal 120 f ∧ Condition (requests 120 f) (minus 120 f) (Active 120 f) 0 ∧
    ∃ U V, Maximal 120 f allQ U V ∧ Locked 120 f allQ U V q ∧
      Locked 120 f allQ U V t ∧ q≠t ∧ Reach 120 (banksOnly 120 f allQ U) q t := by
  obtain ⟨U,V,h⟩ := Thaw.maximal (by decide) ok allQ
  obtain ⟨a,b,d⟩ := ThawExample.obstruction h.toPair
  exact ⟨ok,paid,U,V,h,a,b,by decide,d⟩

/-- In fact *any* nonconstant cut with *any* safe graph has a double
loop at *each* of the two named holes. -/
theorem any_split (a : Cut 120 f) {s : Point} (m : s=q ∨ s=t) (i : Bool)
    {F : Point → Prop} (back : F s) :
    full 120 (undo 120 f (fun x => a.side x ≠ i) F) s := by
  apply jam m _ back
  obtain ⟨w,mw,h⟩ := a.both i
  rw [extra] at mw
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mw
  rcases mw with rfl|rfl <;> grind

theorem unavoidable (a : Cut 120 f) {s : Point} (m : s=q ∨ s=t) :
    pool a s := by
  have b (i : Bool) : hits a i s := by
    apply Classical.byContradiction
    intro no
    exact impossible (base a i) (any_split a m i (F:=restore a i (fun _ => False)) (.inl no))
  refine ⟨?_,b true,b false⟩
  rw [ForkExample.holes]
  rcases m with rfl|rfl <;> decide

theorem loop (a : Cut 120 f) {s : Point} (m : s=q ∨ s=t) (i : Bool)
    {P : Bool → Point → Point → Prop} (h : Projection a P) : P i s s := by
  let T := fun z => z=s
  have bad := any_split a m i (F:=restore a i T) (.inr rfl)
  obtain ⟨U,t,b⟩ := atom_of_bad a (T:=T)
    (fun z e => by change z=s at e;subst z;exact unavoidable a m) bad
  obtain ⟨x,y,v,w⟩ := h.covers i s U t
  have mx : x=s := b x v.1
  have my : y=s := b y v.2.1
  rwa [mx,my] at w

theorem converse_fails (a : Cut 120 f) :
    (∀ P, Projection a P → Split P q ∧ Split P t) ∧
    ¬(∃ g : Point → Bool, ∀ i, legal 120 (board a i (part a g i))) ∧
    ForkLocal.gap 120 f = 0 := by
  have both (P) (h : Projection a P) (s : Point) (m : s=q ∨ s=t) : Split P s :=
    ⟨.step (.stay (true,s)) (loop a m true h),.step (.stay (false,s)) (loop a m false h)⟩
  refine ⟨fun P h => ⟨both P h _ (.inl rfl),both P h _ (.inr rfl)⟩,?_,?_⟩
  · intro v
    obtain ⟨P,h,u⟩ := (alternative a).mp v
    exact u q (both P h _ (.inl rfl))
  exact Nat.eq_zero_of_le_zero (leaf (by decide) ok (.inl (by rw [req];decide)))

theorem nonvacuous : Nonempty (Cut 120 f) := by
  refine ⟨⟨ok,Active 120 f,Frost.active_safe (by decide) ok,fun x => decide (x=r),?_⟩⟩
  intro i
  rw [extra]
  cases i
  · exact ⟨p,by decide⟩
  exact ⟨r,by decide⟩

end GuardStrips.SquareHall.ForkExample
