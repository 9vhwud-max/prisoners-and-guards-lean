import GuardStrips.RigidCut

/-! # Active conflict graph

An illegal reversal has an overfull occupied centre. Its 3x3 window
witnesses an edge between a retained request and a restored hole.
When the centre itself changed, the corresponding endpoint must be
that centre, not just a neighbour. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {p q z : Point} {D F : Point → Prop}

def sees (z p : Point) : Prop :=
  z.1 ≤ p.1+1 ∧ p.1 ≤ z.1+1 ∧ z.2 ≤ p.2+1 ∧ p.2 ≤ z.2+1

def full (n : Nat) (f : Field) (z : Point) : Prop :=
  z ∈ cells n ∧ f z.1 z.2 = 1 ∧
    span n z.1 * span n z.2 - 1 < 2 * around (window f n z.1 z.2)

def unionBoard (n : Nat) (f : Field) : Field :=
  fun x y => max (f x y) (reference n x y)

def Active (n : Nat) (f : Field) (p q : Point) : Prop :=
  ∃ z, full n (unionBoard n f) z ∧ sees z p ∧ sees z q ∧
    (reference n z.1 z.2 = 1 ∨ z=p) ∧ (f z.1 z.2 = 1 ∨ z=q)

theorem active_close (a : Active n f p q) : close p q := by
  obtain ⟨z,_,u,v,_⟩ := a
  unfold sees at u v
  unfold close
  omega

theorem around_le {a b : Field}
    (h : ∀ p ∈ cells n, sees z p → a p.1 p.2 ≤ b p.1 p.2) :
    around (window a n z.1 z.2) ≤ around (window b n z.1 z.2) := by
  have w (i j : Nat) (hi : i ≤ 2) (hj : j ≤ 2) :
      window a n z.1 z.2 i j ≤ window b n z.1 z.2 i j := by
    unfold window pad
    split
    · exact Nat.le_refl _
    · exact h (z.1+i-1,z.2+j-1) (cells_mem.mpr (by simp only;omega))
        (by simp only [sees]; omega)
  unfold around
  repeat' first | apply Nat.add_le_add | exact w _ _ (by decide) (by decide)

theorem witness {a b : Field} (ok : legal n b) (bits : ∀ p ∈ cells n, a p.1 p.2 ≤ 1)
    (crowd : full n a z) :
    ∃ p ∈ cells n, sees z p ∧ a p.1 p.2 = 1 ∧ b p.1 p.2 = 0 ∧ (b z.1 z.2 = 1 ∨ z=p) := by
  obtain ⟨m,e,l⟩ := crowd
  obtain ⟨x,y⟩ := cells_mem.mp m
  rcases ok _ _ x y with d|⟨d,h⟩
  · exact ⟨z,m,by unfold sees;omega,e,d,.inr rfl⟩
  apply Classical.byContradiction
  intro no
  have u : around (window a n z.1 z.2) ≤ around (window b n z.1 z.2) := by
    apply around_le
    intro p hp s
    apply Nat.le_of_not_gt
    intro greater
    have := bits p hp
    exact no ⟨p,hp,s,by omega,by omega,.inl d⟩
  omega

theorem undo_bits (ok : legal n f) (p : Point) (m : p ∈ cells n) :
    undo n f D F p.1 p.2 ≤ 1 := by
  have := bit ok (cells_mem.mp m).1 (cells_mem.mp m).2
  unfold undo
  split <;> (try split) <;> omega

theorem failure (ok : legal n f) (no : ¬legal n (undo n f D F)) :
    ∃ z, full n (undo n f D F) z := by
  unfold legal at no
  simp only [Classical.not_forall] at no
  obtain ⟨x,y,hx,hy,h⟩ := no
  have m : (x,y) ∈ cells n := cells_mem.mpr ⟨hx,hy⟩
  have := undo_bits (D:=D) (F:=F) ok _ m
  simp only at this
  exact ⟨(x,y),m,by simp only; omega,by simp only;omega⟩

theorem influence (hn : 20 ≤ n) (ok : legal n f) (crowd : full n (undo n f D F) z) :
    ∃ p ∈ plus n f, ∃ q ∈ minus n f, ¬D p ∧ F q ∧ Active n f p q ∧ sees z p ∧ sees z q := by
  have refok := BandRepair.repaired_legal n hn
  obtain ⟨p,m,s,u,v,t⟩ := witness refok (undo_bits ok) crowd
  obtain ⟨q,k,d,a,b,r⟩ := witness ok (undo_bits ok) crowd
  have e := (undo_plus (D:=D) (F:=F) (n:=n) (p:=p) (f:=f)).mp
    (extras_mem.mpr ⟨(cells_mem.mp m).1,(cells_mem.mp m).2,u,v⟩)
  have i : q ∈ minus n f ∧ F q := by
    unfold undo at a
    split at a
    · omega
    split at a
    · assumption
    omega
  refine ⟨p,e.1,q,i.1,e.2,i.2,⟨z,?_,s,d,t,r⟩,s,d⟩
  have ub (l : Point) (_ : l ∈ cells n) :
      undo n f D F l.1 l.2 ≤ unionBoard n f l.1 l.2 := by
    unfold undo unionBoard
    split
    · omega
    split
    · rename_i sel
      have h : reference n l.1 l.2 = 1 := (holes_mem.mp sel.1).2.2.1
      omega
    omega
  have g := ub _ crowd.1
  obtain ⟨x,y⟩ := cells_mem.mp crowd.1
  have xx := bit ok x y
  have yy : reference n z.1 z.2 ≤ 1 := bit refok x y
  have j := around_le (n:=n) (z:=z) (a:=undo n f D F) (b:=unionBoard n f)
    (fun l m _ => ub l m)
  obtain ⟨zmem,pop,w⟩ := crowd
  refine ⟨zmem,?_,by omega⟩
  unfold unionBoard at g ⊢
  omega

theorem safe_undo (hn : 20 ≤ n) (ok : legal n f)
    (off : ∀ p ∈ plus n f, ∀ q ∈ minus n f, ¬D p → F q → ¬Active n f p q) :
    legal n (undo n f D F) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,h⟩ := failure ok bad
  obtain ⟨p,m,q,k,a,b,u,_⟩ := influence hn ok h
  exact off p m q k a b u

noncomputable def prune (n : Nat) (f : Field) (Q : Point → Prop) :=
  undo n f (fun p => ¬(regular n p ∧ Q p))
    (fun q => ¬near (requests n f) (Active n f) Q q)

variable {Q : Point → Prop}

theorem prune_ok (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    legal n (prune n f Q) := by
  apply safe_undo hn ok
  intro p hp q _ h a edge
  obtain ⟨r,k⟩ := Classical.not_not.mp h
  exact a ⟨p,mem_select.mpr ⟨hp,r⟩,k,edge⟩

theorem prune_plus :
    p ∈ plus n (prune n f Q) ↔ p ∈ requests n f ∧ Q p := by
  rw [prune,undo_plus,Classical.not_not,mem_select,and_assoc]

theorem prune_req :
    p ∈ requests n (prune n f Q) ↔ p ∈ requests n f ∧ Q p := by
  rw [mem_select,prune_plus]
  exact ⟨And.left,fun g => ⟨g,(mem_select.mp g.1).2⟩⟩

theorem prune_minus :
    q ∈ minus n (prune n f Q) ↔ q ∈ minus n f ∧ near (requests n f) (Active n f) Q q := by
  rw [prune,undo_minus,Classical.not_not]

end GuardStrips.SquareHall.RigidCut
