import GuardStrips.ThawCut

/-! # Local certificates of failed restorations

A new violation has to see the unique restored vertex and an addition
in the retained sector.  Any restored site seen by this window is an
assigned shared site (or the new vertex), as long as its restoration
is compatible with the status of the centre.
-/
namespace GuardStrips.SquareHall.Thaw
open Rings Hall Wing Bridge RigidCut
set_option maxHeartbeats 1400000
variable {n : Nat} {f : Field} {Q A U V : Point → Prop} {q z : Point}

def Trigger (n : Nat) (f : Field) (A U : Point → Prop) (q z : Point) :=
  full n (shore n f A (add U q)) z

theorem trigger_iff (ok : legal n f) :
    ¬legal n (shore n f A (add U q)) ↔ ∃ z, Trigger n f A U q z := by
  refine ⟨failure ok,?_⟩
  rintro ⟨z,m,a,d⟩ h
  obtain ⟨x,y⟩ := cells_mem.mp m
  rcases h _ _ x y with e|⟨_,b⟩ <;> omega

theorem Trigger.sees_hole (ok : legal n f)
    (safe : legal n (shore n f A U)) (t : Trigger n f A U q z) :
    sees z q ∧ (shore n f A U z.1 z.2 = 1 ∨ z=q) := by
  obtain ⟨w,m,a,b,c,d⟩ := witness safe (undo_bits ok) t
  have wq : w=q := by
    apply Classical.byContradiction
    intro ne
    simp only [shore,undo] at b c
    split at b
    · omega
    split at c
    · contradiction
    split at b <;> split at c <;> grind only [add]
  exact wq ▸ ⟨a,d⟩

theorem Trigger.source (hn : 20≤n) (ok : legal n f)
    (t : Trigger n f A U q z) :
    ∃ p ∈ requests n f, A p ∧ sees z p ∧ (reference n z.1 z.2 = 1 ∨ z=p) ∧
      ∀ w ∈ minus n f, sees z w → (f z.1 z.2 = 1 ∨ z=w) →
        Active n f p w := by
  have refok := BandRepair.repaired_legal n hn
  obtain ⟨p,m,s,b,c,a⟩ := witness refok (undo_bits ok) t
  have e : p ∈ plus n (shore n f A (add U q)) :=
    extras_mem.mpr ⟨(cells_mem.mp m).1,(cells_mem.mp m).2,b,c⟩
  rw [shore,undo_plus,Classical.not_not] at e
  refine ⟨p,mem_select.mpr ⟨e.1,e.2.1⟩,e.2.2,s,a,?_⟩
  intro w _ l d
  refine ⟨z,?_,s,l,a,d⟩
  let g := shore n f A (add U q)
  have ub (x : Point) (_ : x ∈ cells n) :
      g x.1 x.2 ≤ unionBoard n f x.1 x.2 := by
    unfold g shore undo unionBoard
    split
    · omega
    split
    · rename_i sel
      have h : reference n x.1 x.2 = 1 := (holes_mem.mp sel.1).2.2.1
      omega
    omega
  obtain ⟨u,i,j⟩ := t
  obtain ⟨x,y⟩ := cells_mem.mp u
  have lz := ub _ u
  have xx := bit ok x y
  have yy : reference n z.1 z.2 ≤ 1 := bit refok x y
  have k := around_le (n:=n) (z:=z) (a:=g) (b:=unionBoard n f) (fun w m _ => ub w m)
  dsimp only [g] at lz k
  refine ⟨u,?_,by omega⟩
  unfold unionBoard at lz ⊢
  omega

theorem Trigger.assigned (hn : 20≤n) (ok : legal n f)
    (t : Trigger n f A U q z) {w : Point}
    (s : sees z w) (compat : f z.1 z.2 = 1 ∨ z=w) (e : f w.1 w.2 = 0)
    (on : shore n f A (add U q) w.1 w.2 = 1) : U w ∨ w=q := by
  obtain ⟨p,k,b,_,_,h⟩ := t.source hn ok
  unfold shore undo at on
  split at on
  · omega
  split at on
  · rename_i d
    have a := h w d.1 s compat
    exact d.2.resolve_left (fun no => no ⟨p,k,b,a⟩)
  omega

theorem Trigger.retained
    (_t : Trigger n f A U q z) {w : Point} (m : w ∈ cells n)
    (e : reference n w.1 w.2 = 0) (on : shore n f A (add U q) w.1 w.2 = 1) : A w := by
  have v : w ∈ plus n (shore n f A (add U q)) :=
    extras_mem.mpr ⟨(cells_mem.mp m).1,(cells_mem.mp m).2,on,e⟩
  rw [shore,undo_plus,Classical.not_not] at v
  exact v.2.2

abbrev BankHit (n : Nat) (f : Field) (Q U : Point → Prop) :=
  Trigger n f (fun p => banks n p ∧ Q p) U

abbrev BeltHit (n : Nat) (f : Field) (Q V : Point → Prop) :=
  Trigger n f (fun p => belt n p ∧ Q p) V

theorem Maximal.blocked (ok : legal n f) (h : Maximal n f Q U V)
    (a : left n f Q U V q) :
    (∃ z, BankHit n f Q U q z) ∧ (∃ z, BeltHit n f Q V q z) :=
  ⟨(trigger_iff ok).mp (h.stuck q a).1,(trigger_iff ok).mp (h.stuck q a).2⟩

end GuardStrips.SquareHall.Thaw
