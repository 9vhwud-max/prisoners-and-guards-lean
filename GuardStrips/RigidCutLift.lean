import GuardStrips.RigidCutCircuit

/-! # Lifting restricted cardinality inequalities to active edges -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing Bridge
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field}

theorem lift_cut (hn : 20≤n) (ok : legal n f) (Q T : Point → Prop)
    (cert : ∀ g, legal n g → (∀ p ∈ plus n g, p ∈ requests n f ∧ Q p) →
      (plus n g).length ≤ count (minus n g) T) :
    count (requests n f) Q ≤
      count (minus n f) (fun q => T q ∧ near (requests n f) (Active n f) Q q) := by
  have a := cert (prune n f Q) (prune_ok hn ok Q) (fun _ m => prune_plus.mp m)
  refine Nat.le_trans ?_ (Nat.le_trans a ?_)
  · apply (select_nodup (select_nodup (extras_nodup _ _ _) _) _).length_le_of_subset
    exact fun _ m => prune_plus.mpr (mem_select.mp m)
  apply (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
  intro q m
  obtain ⟨x,y⟩ := mem_select.mp m
  obtain ⟨k,d⟩ := prune_minus.mp x
  exact mem_select.mpr ⟨k,y,d⟩

/-- Any supported universal matching theorem, with arbitrary restrictions
on both shores, lifts from the distance graph to active edges. -/
theorem lift_condition (hn : 20≤n) (ok : legal n f) {S T : Point → Prop}
    (cert : ∀ g, legal n g →
      Condition (select (requests n g) S) (select (minus n g) T) close 0) :
    Condition (select (requests n f) S) (select (minus n f) T) (Active n f) 0 := by
  intro Q
  rw [count_select,count_select (minus n f) T,Nat.add_zero]
  refine Nat.le_trans (lift_cut hn ok (fun p => S p ∧ Q p) T ?_) (count_mono ?_)
  · intro g v h
    have b := cert g v (fun _ => True)
    rw [count_true,Nat.add_zero] at b
    refine Nat.le_trans ?_ (Nat.le_trans b (count_le _ _))
    apply (extras_nodup _ _ _).length_le_of_subset
    intro p m
    obtain ⟨k,x,_⟩ := h p m
    exact mem_select.mpr ⟨mem_select.mpr ⟨m,(mem_select.mp k).2⟩,x⟩
  rintro q _ ⟨m,p,hp,⟨s,v⟩,e⟩
  exact ⟨m,p,mem_select.mpr ⟨hp,s⟩,v,e⟩

def ActiveRegularHall : Prop :=
  ∀ n, 20≤n → ∀ f, legal n f → Condition (requests n f) (minus n f) (Active n f) 0

theorem active_iff : ActiveRegularHall ↔ RegularHall := by
  constructor
  · intro a n hn f v Q
    apply Nat.le_trans (a n hn f v Q)
    rw [Nat.add_zero,Nat.add_zero]
    apply count_mono
    rintro q _ ⟨p,m,k,e⟩
    exact ⟨p,m,k,active_close e⟩
  intro a n hn f v Q
  rw [Nat.add_zero]
  refine Nat.le_trans (lift_cut hn v Q (fun _ => True) ?_) (count_mono (fun _ _ h => h.2))
  intro g ok s
  have k := a n hn g ok (fun _ => True)
  rw [count_true,Nat.add_zero] at k
  rw [count_true]
  refine Nat.le_trans ?_ (Nat.le_trans k (count_le _ _))
  exact (extras_nodup _ _ _).length_le_of_subset
    (fun p m => mem_select.mpr ⟨m,(mem_select.mp (s p m).1).2⟩)

theorem active_interface (hn : 20≤n) (ok : legal n f) :
    Condition (Ledge.asks n f) (Ledge.pays n f) (Active n f) 0 := by
  intro Q
  rw [count_select,count_select,Nat.add_zero]
  have e : count (plus n f) (fun p => Ledge.active n p ∧ Q p) =
      count (requests n f) (fun p => Ledge.mid n p ∧ Q p) := by
    rw [count_select]
    exact count_congr (fun _ _ => and_assoc)
  rw [e]
  refine Nat.le_trans (lift_cut hn ok _ (Ledge.flank n) ?_) (count_mono ?_)
  · intro g v h
    have b := Ledge.interface_hall hn v (fun _ => True)
    rw [count_true,Nat.add_zero] at b
    refine Nat.le_trans ?_ (Nat.le_trans b (count_le _ _))
    apply (extras_nodup _ _ _).length_le_of_subset
    intro p m
    obtain ⟨k,x,_⟩ := h p m
    exact mem_select.mpr ⟨m,(mem_select.mp k).2,x⟩
  rintro q _ ⟨m,p,hp,⟨s,v⟩,e⟩
  obtain ⟨a,b⟩ := mem_select.mp hp
  exact ⟨m,p,mem_select.mpr ⟨a,b,s⟩,v,e⟩

theorem active_matching (hn : 20≤n) (ok : legal n f) :
    Nonempty (Matching (Ledge.asks n f) (Ledge.pays n f) (Active n f) 0) :=
  hall (select_nodup (extras_nodup _ _ _) _) (select_nodup (holes_nodup _ _ _) _)
    (active_interface hn ok)

end GuardStrips.SquareHall.RigidCut
