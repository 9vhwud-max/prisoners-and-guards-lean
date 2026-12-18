import GuardStrips.TwinPlan

/-! # Independent restorations on the two shores

Keep precisely the additions of one shore and restore holes not
incident to it.  Some of the *shared* holes may also be restored,
provided the resulting board is legal.  The two legality tests are
independent; no assertion is made about their union on one board.
-/
namespace GuardStrips.SquareHall.Thaw
open Rings Hall Wing Bridge RigidCut
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {Q U V A : Point → Prop} {q : Point}

def shared (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) : Prop :=
  q ∈ minus n f ∧ activeJoint n f Q q ∧ ¬Bank.rare n q

noncomputable def shore (n : Nat) (f : Field) (A U : Point → Prop) :=
  undo n f (fun p => ¬(regular n p ∧ A p))
    (fun q => ¬near (requests n f) (Active n f) A q ∨ U q)

theorem ask :
    q ∈ requests n (shore n f A U) ↔ q ∈ requests n f ∧ A q := by
  rw [mem_select,shore,undo_plus,Classical.not_not,mem_select]
  exact ⟨fun ⟨⟨h,_,a⟩,r⟩ => ⟨⟨h,r⟩,a⟩,fun ⟨⟨h,r⟩,a⟩ => ⟨⟨h,r,a⟩,r⟩⟩

theorem pay :
    q ∈ minus n (shore n f A U) ↔
      q ∈ minus n f ∧ near (requests n f) (Active n f) A q ∧ ¬U q := by
  rw [shore,undo_minus,not_or,Classical.not_not]

noncomputable abbrev banksOnly (n : Nat) (f : Field) (Q U : Point → Prop) :=
  shore n f (fun p => banks n p ∧ Q p) U

noncomputable abbrev beltOnly (n : Nat) (f : Field) (Q V : Point → Prop) :=
  shore n f (fun p => belt n p ∧ Q p) V

structure Pair (n : Nat) (f : Field) (Q U V : Point → Prop) : Prop where
  bank : legal n (banksOnly n f Q U)
  belt : legal n (beltOnly n f Q V)
  valid : ∀ q, U q ∨ V q → shared n f Q q
  disjoint : ∀ q, U q → ¬V q

def left (n : Nat) (f : Field) (Q U V : Point → Prop) (q : Point) :=
  shared n f Q q ∧ ¬U q ∧ ¬V q

def add (U : Point → Prop) (q p : Point) := U p ∨ p=q

structure Maximal (n : Nat) (f : Field) (Q U V : Point → Prop)
    : Prop extends Pair n f Q U V where
  stuck : ∀ q, left n f Q U V q →
    ¬legal n (banksOnly n f Q (add U q)) ∧ ¬legal n (beltOnly n f Q (add V q))

private theorem strict {xs : List Point} {P T : Point → Prop} (h : q ∈ xs)
    (p : P q) (a : ¬T q) (sub : ∀ x, T x → P x) : count xs T < count xs P := by
  have b := count_split xs T P
  rw [count_select,count_select] at b
  have := count_mono (xs:=xs) (p:=T) (q:=fun x => T x ∧ P x) (fun x _ t => ⟨t,sub x t⟩)
  have : 0 < count xs (fun x => ¬T x ∧ P x) := count_pos.mpr ⟨q,h,a,p⟩
  omega

theorem extend (h : Pair n f Q U V) :
    ∃ S T, Maximal n f Q S T ∧ (∀ p, U p → S p) ∧ (∀ p, V p → T p) := by
  generalize e : count (minus n f) (left n f Q U V) = k
  induction k using Nat.strongRecOn generalizing U V with
  | ind k ih =>
    by_cases a : ∀ q, left n f Q U V q →
        ¬legal n (banksOnly n f Q (add U q)) ∧ ¬legal n (beltOnly n f Q (add V q))
    · exact ⟨U,V,⟨h,a⟩,fun _ t => t,fun _ t => t⟩
    simp only [Classical.not_forall] at a
    obtain ⟨q,m,d⟩ := a
    by_cases u : legal n (banksOnly n f Q (add U q))
    · have g : Pair n f Q (add U q) V := by
        refine ⟨u,h.belt,?_,?_⟩
        · rintro p ((s|rfl)|s)
          · exact h.valid p (.inl s)
          · exact m.1
          · exact h.valid p (.inr s)
        rintro p (s|rfl)
        · exact h.disjoint p s
        exact m.2.2
      have lt : count (minus n f) (left n f Q (add U q) V) < k := by
        rw [← e]
        exact strict m.1.1 m (fun t => t.2.1 (.inr rfl))
          (fun _ t => ⟨t.1,fun s => t.2.1 (.inl s),t.2.2⟩)
      obtain ⟨S,T,j,x,y⟩ := ih _ lt g rfl
      exact ⟨S,T,j,fun p s => x p (.inl s),y⟩
    have g : Pair n f Q U (add V q) := by
      refine ⟨h.bank,Classical.byContradiction (fun v => d ⟨u,v⟩),?_,?_⟩
      · rintro p (s|s|rfl)
        · exact h.valid p (.inl s)
        · exact h.valid p (.inr s)
        exact m.1
      rintro p a (s|rfl)
      · exact h.disjoint p a s
      exact m.2.1 a
    have lt : count (minus n f) (left n f Q U (add V q)) < k := by
      rw [← e]
      exact strict m.1.1 m (fun t => t.2.2 (.inr rfl))
        (fun _ t => ⟨t.1,t.2.1,fun s => t.2.2 (.inl s)⟩)
    obtain ⟨S,T,j,x,y⟩ := ih _ lt g rfl
    exact ⟨S,T,j,x,fun p s => y p (.inl s)⟩

theorem maximal (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    ∃ S T, Maximal n f Q S T := by
  have a (A : Point → Prop) : legal n (shore n f A (fun _ => False)) := by
    simpa only [shore,prune,or_false] using prune_ok hn ok A
  obtain ⟨S,T,h,_⟩ := extend (show Pair n f Q (fun _ => False) (fun _ => False) from
    ⟨a _,a _,fun _ s => False.elim (s.elim id id),fun _ s => False.elim s⟩)
  exact ⟨S,T,h⟩

end GuardStrips.SquareHall.Thaw
