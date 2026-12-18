import GuardStrips.RigidCutCrowd

/-! # A locally testable refinement of the exceptional-type price

A marked site only counts if it has at least four nearby holes and
two of its close holes together see two other requests by active edges.
The omitted sites can all be matched simultaneously. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing Normal Probe
set_option maxHeartbeats 1600000
variable {n : Nat} {f : Field} {Q : Point → Prop} {p : Point}

def PairPressure (n : Nat) (f : Field) (p : Point) : Prop :=
  ∃ q ∈ minus n f, ∃ r ∈ minus n f, q≠r ∧ close p q ∧ close p r ∧
    ∀ y : Point, ∃ z ∈ requests n f, z≠p ∧ z≠y ∧ (Active n f z q ∨ Active n f z r)

def hot (n : Nat) (f : Field) (p : Point) : Prop :=
  Bridge.marked n p ∧ 4 ≤ count (minus n f) (fun q => within p q 6) ∧ PairPressure n f p

noncomputable def pressure (n : Nat) (f : Field) := count (requests n f) (hot n f)

theorem pressure_le (n : Nat) (f : Field) :
    pressure n f ≤ count (requests n f) (Bridge.marked n) :=
  count_mono (fun _ _ h => h.1)

private theorem reflect_two (hn : 20≤n) {q : Point} (m : p ∈ cells n) (a : q ∈ cells n)
    (h : close (pack n p) (pack n q)) : close p q := by
  rw [pack_eq m,pack_eq a] at h
  simp only [close,offset] at h
  obtain ⟨e,s⟩ := tag hn _ _ (high n p.1) (high n p.2) (high n q.1) (high n q.2)
    (Nat.le_trans h.1 (by omega)) (Nat.le_trans h.2.1 (by omega))
  rw [e,s] at h
  simp only [high,decide_eq_decide] at e s
  rw [cells_mem] at m a
  unfold close
  unfold level at h
  omega

theorem circuit_hot (hn : 20≤n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p) :
    hot n f p := by
  refine ⟨mark,Nat.le_trans (crowded_cut hn ok c mp qp mark)
    (count_mono (fun _ _ h => h.2)),?_⟩
  have i := pruned_interior hn ok Q
  have h : Probe.Supported (side n) (packed n (prune n f Q)) :=
    ⟨by unfold side;omega,packed_legal hn i,packed_support hn i⟩
  have m := to_pack hn i (prune_plus.mpr ⟨mp,qp⟩)
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inl (mem_select.mp mp).1))
  obtain ⟨q,mq,r,mr,l,u,d⟩ := first_two h m (image_marked pm mark)
  obtain ⟨x,hx,rfl⟩ := Ledge.remove_source mq
  obtain ⟨y,hy,rfl⟩ := Ledge.remove_source mr
  obtain ⟨mx,ax⟩ := prune_minus.mp hx
  obtain ⟨my,ay⟩ := prune_minus.mp hy
  have e : x≠y := fun g => d (congrArg _ g)
  have xmem : x ∈ cells n := change_mem (List.mem_append.mpr (.inr mx))
  have ymem : y ∈ cells n := change_mem (List.mem_append.mpr (.inr my))
  refine ⟨x,mx,y,my,e,reflect_two hn pm xmem l,reflect_two hn pm ymem u,?_⟩
  intro t
  obtain ⟨z,mz,_,b,j,k⟩ := third c mp qp mx ax my ay e t
  exact ⟨z,mz,b,j,k⟩

theorem active_unmarked (hn : 20≤n) (ok : legal n f)
    (a : ∀ p ∈ requests n f, Q p → ¬Bridge.marked n p) :
    count (requests n f) Q ≤ count (minus n f) (Neighbours n f Q) := by
  refine Nat.le_trans (lift_cut hn ok _ (fun _ => True) ?_) (count_mono (fun _ _ h => h.2))
  intro g v h
  have all : ∀ p ∈ requests n g, True → routed (delta n p) (phase n p) := by
    intro p m _
    obtain ⟨b,d⟩ := mem_select.mp m
    obtain ⟨k,y⟩ := h p b
    exact (Classical.not_not.mp (mt (exception_iff b d).mp (a _ k y))).2
  have l := joint_condition hn v (fun _ => True) all (fun _ => True)
  rw [count_true,Nat.add_zero] at l
  rw [count_true]
  refine Nat.le_trans ?_ (Nat.le_trans l (count_le _ _))
  exact (extras_nodup _ _ _).length_le_of_subset (fun p m =>
    mem_select.mpr ⟨mem_select.mpr ⟨m,(mem_select.mp (h p m).1).2⟩,trivial⟩)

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

end GuardStrips.SquareHall.RigidCut
