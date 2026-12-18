import GuardStrips.DrainObstruction

/-! # Local certificates for separator tests

A relation is safe if avoiding all its edges suffices for the
corresponding reversal to be legal. It need not contain Active. The
three regional matching theorems transfer to every such relation.
In particular, forcing just one sector per hole rules out a canonical
counterexample. -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Hall.Drain Rings Wing Bridge DrainBoard
set_option maxHeartbeats 1200000

def Safe (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  ∀ D F : Point → Prop, (∀ p ∈ plus n f, ∀ q ∈ minus n f, ¬D p → F q → ¬R p q) →
    legal n (undo n f D F)

variable {n : Nat} {f : Field} {R : Point → Point → Prop} {q : Point}

theorem active_safe (hn : 20≤n) (ok : legal n f) : Safe n f (Active n f) :=
  fun _ _ => safe_undo hn ok

namespace Safe
variable (h : Safe n f R)
include h

theorem cover (c : Canonical n f) (hq : q ∈ minus n f) :
    near (requests n f) R (fun _ => True) q := by
  apply Classical.byContradiction
  intro no
  have v := c.strict (D:=fun _ => False) (F:=fun z => z=q)
    (h _ _ (by
      intro p hp z _ _ e link
      subst z
      exact no ⟨p,c.regular_all.symm ▸ hp,trivial,link⟩))
    (count_pos.mpr ⟨q,hq,rfl⟩)
  rw [count_false] at v
  omega

theorem circuit (c : Canonical n f) :
    Circuit (requests n f) (minus n f) R (fun _ => True) := by
  have a : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  have g := c.one
  have u : count (minus n f) (near (requests n f) R (fun _ => True)) =
      (minus n f).length := by
    rw [count_congr (q:=fun _ => True) (fun _ m => iff_true_intro (h.cover c m)),count_true]
  refine ⟨select_nodup (extras_nodup _ _ _) _,by rw [u,count_true,c.regular_all];omega,?_⟩
  rintro A _ ⟨x,mx,_,b⟩
  rw [c.regular_all] at mx ⊢
  have pos : 0 < count (plus n f) (fun p => ¬A p) := count_pos.mpr ⟨x,mx,b⟩
  have bound := c.exchange (D:=fun p => ¬A p) (F:=fun q => ¬near (plus n f) R A q)
    (h _ _ (by
      intro p hp q _ keep restore edge
      exact restore ⟨p,hp,Classical.not_not.mp keep,edge⟩)) (by omega)
  have := count_complement (plus n f) A
  have := count_complement (minus n f) (near (plus n f) R A)
  omega

/-- Universal counting certificates transport to a single board and
an arbitrary safe relation on that board. -/
theorem lift (Q : Point → Prop)
    (cert : ∀ g, legal n g → (∀ p ∈ plus n g, p ∈ requests n f ∧ Q p) →
      (plus n g).length ≤ (minus n g).length) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) R Q) := by
  let D := fun p => ¬(regular n p ∧ Q p)
  let F := fun q => ¬near (requests n f) R Q q
  have ok : legal n (undo n f D F) := by
    apply h
    intro p hp q _ a b e
    obtain ⟨r,k⟩ := Classical.not_not.mp a
    exact b ⟨p,mem_select.mpr ⟨hp,r⟩,k,e⟩
  have plus_eq (p : Point) : p ∈ plus n (undo n f D F) ↔ p ∈ requests n f ∧ Q p := by
    unfold D
    rw [undo_plus,Classical.not_not,mem_select,and_assoc]
  refine Nat.le_trans ?_ (Nat.le_trans (cert _ ok (fun p m => (plus_eq p).mp m)) ?_)
  · apply (select_nodup (select_nodup (extras_nodup _ _ _) _) _).length_le_of_subset
    exact fun _ m => (plus_eq _).mpr (mem_select.mp m)
  apply (holes_nodup _ _ _).length_le_of_subset
  intro q m
  have k := undo_minus.mp m
  exact mem_select.mpr ⟨k.1,Classical.not_not.mp k.2⟩

theorem condition (a : RegularHall) (hn : 20≤n) (_ok : legal n f) :
    Condition (requests n f) (minus n f) R 0 := by
  intro Q
  rw [Nat.add_zero]
  apply h.lift
  intro g ok s
  have k := a n hn g ok (fun _ => True)
  rw [count_true,Nat.add_zero] at k
  refine Nat.le_trans ?_ (Nat.le_trans k (count_le _ _))
  exact (extras_nodup _ _ _).length_le_of_subset
    (fun p m => mem_select.mpr ⟨m,(mem_select.mp (s p m).1).2⟩)

theorem sector {S : Point → Prop}
    (cert : ∀ g, legal n g → Condition (select (requests n g) S) (minus n g) (Active n g) 0) :
    Condition (select (requests n f) S) (minus n f) R 0 := by
  intro Q
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (h.lift _ ?_) (count_mono ?_)
  · intro g ok u
    have k := cert g ok (fun _ => True)
    rw [count_true,Nat.add_zero] at k
    refine Nat.le_trans ?_ (Nat.le_trans k (count_le _ _))
    apply (extras_nodup _ _ _).length_le_of_subset
    intro p m
    obtain ⟨v,b,_⟩ := u p m
    exact mem_select.mpr ⟨mem_select.mpr ⟨m,(mem_select.mp v).2⟩,b⟩
  rintro q _ ⟨p,m,⟨b,v⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,b⟩,v,e⟩

theorem separate (hn : 20≤n) (_ok : legal n f) :
    Separate (requests n f) (minus n f) R (Hearth.mid n) (belt n) (DrainBoard.outer n) := by
  have cert (g : Field) (ok : legal n g) :=
    DrainBoard.separate hn ok (R:=Active n g) (fun _ _ e => e.1)
  exact ⟨h.sector (fun g u => (cert g u).1),h.sector (fun g u => (cert g u).2.1),
    h.sector (fun g u => (cert g u).2.2)⟩

noncomputable abbrev pool (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  common (requests n f) (minus n f) R (Hearth.mid n) (belt n) (DrainBoard.outer n)

/-- Not merely an overloaded set: the least one, of exact excess
one, with every shared hole contested by at least two sectors. -/
theorem frozen (c : Canonical n f) :
    0 < count (minus n f) (pool n f R) ∧
    load n f R (pool n f R) = count (minus n f) (pool n f R) + 1 ∧
    (∀ q, pool n f R q → contested (requests n f) (minus n f) R
      (Hearth.mid n) (belt n) (DrainBoard.outer n) (pool n f R) q) ∧
    (∀ k, alive n f R (k+1) = pool n f R) ∧
    ∀ S, count (minus n f) S < load n f R S → ∀ q, pool n f R q → S q := by
  have v := h.circuit c
  obtain ⟨e,p,k⟩ := entire (apart n) (holes_nodup _ _ _) v
  refine ⟨?_,e,p,k,fun _ => indispensable (apart n) v⟩
  obtain ⟨a,b,d⟩ := h.separate c.large c.ok
  have a1 := zero_loss a (pool n f R)
  have b1 := zero_loss b (pool n f R)
  have d1 := zero_loss d (pool n f R)
  have ne (i j k m : Nat) (a : i ≤ m) (b : j ≤ m) (c : k ≤ m) (d : i+j+k=m+1) : 0<m := by omega
  exact ne _ _ _ _ a1 b1 d1 e

theorem shared (c : Canonical n f) :
    ∃ q, pool n f R q ∧ contested (requests n f) (minus n f) R
      (Hearth.mid n) (belt n) (DrainBoard.outer n) (pool n f R) q := by
  have v := h.frozen c
  obtain ⟨q,_,m⟩ := count_pos.mp v.1
  exact ⟨q,m,v.2.2.1 q m⟩

end Safe
end GuardStrips.SquareHall.RigidCut.Frost
