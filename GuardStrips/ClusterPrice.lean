import GuardStrips.ClusterCircuit

/-! # A tighter necessary local price

An old hot site is charged only if its radius-ten box has a fifth hole.
All other requests are simultaneously matchable, even via active edges. -/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Normal Probe
set_option maxHeartbeats 1400000
variable {n : Nat} {f : Field} {Q : Point → Prop} {p : Point}

def hot (n : Nat) (f : Field) (p : Point) : Prop :=
  RigidCut.hot n f p ∧ 5 ≤ count (minus n f) (fun q => within p q 10)

noncomputable def pressure (n : Nat) (f : Field) := count (requests n f) (hot n f)

theorem pressure_le (n : Nat) (f : Field) :
    pressure n f ≤ RigidCut.pressure n f :=
  count_mono (fun _ _ h => h.1)

theorem circuit_hot (hn : 20≤n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p) :
    hot n f p :=
  ⟨RigidCut.circuit_hot hn ok c mp qp mark,Nat.le_trans (crowded_cut hn ok c mp qp mark)
    (count_mono (fun _ _ h => h.2))⟩

theorem cold_cut (hn : 20≤n) (ok : legal n f)
    (a : ∀ p ∈ requests n f, Q p → ¬hot n f p) :
    count (requests n f) Q ≤ count (minus n f) (Neighbours n f Q) := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨A,sub,c⟩ := circuit_inside (xs:=requests n f) (select_nodup (extras_nodup _ _ _) _) bad
  have u := active_unmarked hn ok (Q:=A)
    (fun p m t mark => a p m (sub p m t) (circuit_hot hn ok c m t mark))
  have d : count (requests n f) A = count (minus n f) (Neighbours n f A)+1 := c.balance
  omega

theorem cold_matching (hn : 20≤n) (ok : legal n f) :
    Nonempty (Matching (select (requests n f) (fun p => ¬hot n f p))
      (minus n f) (Active n f) 0) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _) (holes_nodup _ _ _)
  intro A
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (cold_cut hn ok (fun _ _ h => h.1)) ?_
  apply count_mono
  rintro q _ ⟨p,m,⟨t,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,t⟩,b,e⟩

theorem pressure_cut (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (Neighbours n f Q) +
      count (requests n f) (fun p => hot n f p ∧ Q p) := by
  rw [←count_split (requests n f) (hot n f) Q,count_select,
    count_select (requests n f) (fun x => ¬hot n f x),Nat.add_comm]
  apply Nat.add_le_add_right
  refine Nat.le_trans (cold_cut hn ok (fun _ _ h => h.1)) ?_
  apply count_mono
  rintro q _ ⟨p,m,⟨_,b⟩,e⟩
  exact ⟨p,m,b,e⟩

theorem active_pressure (hn : 20≤n) (ok : legal n f) :
    defect (requests n f) (minus n f) (Active n f) ≤ pressure n f := by
  apply defect_le_iff.mpr
  intro Q
  exact Nat.le_trans (pressure_cut hn ok Q)
    (Nat.add_le_add_left (count_mono (fun _ _ h => h.1)) _)

theorem debt_pressure (hn : 20≤n) (ok : legal n f) :
    Bridge.debt n f ≤ pressure n f := by
  apply defect_le_iff.mpr
  intro Q
  refine Nat.le_trans (pressure_cut hn ok Q)
    (Nat.add_le_add (count_mono ?_) (count_mono (fun _ _ h => h.1)))
  rintro q _ ⟨p,m,t,e⟩
  exact ⟨p,m,t,active_close e⟩

end GuardStrips.SquareHall.RigidCut.Cluster
