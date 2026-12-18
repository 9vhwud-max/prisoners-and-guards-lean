import GuardStrips.RigidCutLift

/-! # Only active bridges need be charged

Both sides independently use the tightened edge relation. This is
stronger than applying the original two-way bound to a single pruned
board, where a shared hole could be activated by only one side. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing Bridge
set_option maxHeartbeats 1000000
variable {n : Nat} {f : Field}

theorem active_outer (hn : 20≤n) (ok : legal n f) :
    Condition (select (requests n f) (banks n)) (minus n f) (Active n f) 0 := by
  intro Q
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (lift_cut hn ok _ (fun _ => True) ?_) (count_mono ?_)
  · intro g v h
    have b := outer_condition hn v (fun _ => True)
    rw [count_true,Nat.add_zero] at b
    rw [count_true]
    refine Nat.le_trans ?_ (Nat.le_trans b (count_le _ _))
    apply (extras_nodup _ _ _).length_le_of_subset
    intro p m
    obtain ⟨k,x,_⟩ := h p m
    exact mem_select.mpr ⟨mem_select.mpr ⟨m,(mem_select.mp k).2⟩,x⟩
  rintro q _ ⟨_,p,hp,⟨s,v⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨hp,s⟩,v,e⟩

def activeBank (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  near (requests n f) (Active n f) (fun p => banks n p ∧ Q p) q

def activeBelt (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  Ledge.flank n q ∧ near (requests n f) (Active n f) (fun p => belt n p ∧ Q p) q

def activeJoint (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  activeBank n f Q q ∧ activeBelt n f Q q

theorem joint_sub {Q : Point → Prop} {q : Point} (h : activeJoint n f Q q) :
    Bridge.joint n f Q q := by
  obtain ⟨⟨p,m,a,b⟩,u,z,k,e,j⟩ := h
  exact joint_iff.mpr ⟨⟨p,m,a,active_close b⟩,u,z,k,e,active_close j⟩

theorem active_bound (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
        count (minus n f) (activeJoint n f Q) := by
  have l : count (requests n f) (fun p => banks n p ∧ Q p) ≤
      count (minus n f) (activeBank n f Q) := by
    have a := active_outer hn ok Q
    rw [count_select,Nat.add_zero] at a
    refine Nat.le_trans a (count_mono ?_)
    rintro q _ ⟨p,hp,v,e⟩
    obtain ⟨m,d⟩ := mem_select.mp hp
    exact ⟨p,m,⟨d,v⟩,e⟩
  have r : count (requests n f) (fun p => belt n p ∧ Q p) ≤
      count (minus n f) (activeBelt n f Q) := by
    have a := active_interface hn ok (fun p => belt n p ∧ Q p)
    rw [Nat.add_zero,count_select,count_select] at a
    rw [count_select]
    refine Nat.le_trans (count_mono ?_) (Nat.le_trans a (count_mono ?_))
    · rintro p _ ⟨r,b,v⟩
      refine ⟨⟨r,?_⟩,b,v⟩
      unfold belt at b
      unfold Ledge.mid
      have z := abs_gap n p
      rw [ite_eq_left (by omega)] at z
      omega
    rintro q _ ⟨l,p,hp,v,e⟩
    obtain ⟨m,d⟩ := mem_select.mp hp
    exact ⟨l,p,mem_select.mpr ⟨m,d.1⟩,v,e⟩
  have u : count (minus n f) (activeBank n f Q) + count (minus n f) (activeBelt n f Q) ≤
      count (minus n f) (near (requests n f) (Active n f) Q) + count (minus n f) (activeJoint n f Q) := by
    apply overlap
    · rintro q ⟨p,m,⟨_,v⟩,e⟩
      exact ⟨p,m,v,e⟩
    · rintro q ⟨_,p,m,⟨_,v⟩,e⟩
      exact ⟨p,m,v,e⟩
    · exact fun _ h1 h2 => ⟨h1,h2⟩
  have x := count_split (requests n f) (banks n) Q
  rw [count_select,count_select (requests n f) (fun x => ¬banks n x)] at x
  have y := count_split (requests n f) (belt n) (fun p => ¬banks n p ∧ Q p)
  rw [count_select,count_select (requests n f) (fun x => ¬belt n x)] at y
  have a := count_mono (xs:=requests n f) (p:=fun p => belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => belt n p ∧ Q p) (fun _ _ h => ⟨h.1,h.2.2⟩)
  have b := count_mono (xs:=requests n f) (p:=fun p => ¬belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => core n p ∧ Q p) (by
      rintro p _ ⟨m,k,q⟩
      refine ⟨?_,q⟩
      unfold core;unfold belt at m;unfold banks at k;omega)
  omega


end GuardStrips.SquareHall.RigidCut
