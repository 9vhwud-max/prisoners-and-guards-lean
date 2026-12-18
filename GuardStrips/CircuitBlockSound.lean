import GuardStrips.CircuitBlockCheck
import GuardStrips.LayerHall
import GuardStrips.LayerRepeatActive

/-! # Soundness for balanced small cuts

No circuit or minimality assumption on the original cut is made.
Hall on complements, applied after pruning and packing, suffices. -/
namespace GuardStrips.SquareHall.RigidCut.CircuitBlock
open Hall Rings Wing Probe Cluster Normal
set_option maxHeartbeats 1800000
variable {n k b fuel : Nat} {f : Field} {A D : List Point} {p : Point}
  {Q I J : Point → Prop}

private theorem reverse (c : Probe.Supported n f) (size : (minus n f).length ≤ (plus n f).length)
    (small : (minus n f).length ≤ 5)
    (sep : ∀ p ∈ plus n f, ∀ q ∈ minus n f, ¬I p → J q → ¬close p q) :
    count (minus n f) J ≤ count (plus n f) I := by
  have l : count (requests n f) (fun p => ¬I p) ≤
      count (minus n f) (Neighbours n f (fun p => ¬I p)) := by
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Cluster.seven c.large c.ok h).1
      (Nat.lt_succ_of_le (Nat.le_trans (count_le _ _) small))
  have r : count (minus n f) (Neighbours n f (fun p => ¬I p)) ≤
      count (minus n f) (fun q => ¬J q) := by
    apply count_mono
    rintro q mq ⟨p,m,h,e⟩ j
    exact sep p (mem_select.mp m).1 q mq h j (active_close e)
  rw [Layer.all_requests c.ok c.support] at l
  have := count_complement (plus n f) I
  have := count_complement (minus n f) J
  omega

private theorem peer (c : Probe.Supported n f) (size : (minus n f).length ≤ (plus n f).length)
    (small : (minus n f).length ≤ 5) (pos : (A ++ D).all Cluster.safe = true)
    (hd : Cluster.inside k D (minus n f)) (nd : (D.map (real k)).Nodup)
    (lt : A.length < D.length) :
    ∃ p ∈ ((D.flatMap (fun q => Probe.box q 2)).eraseDups.filter (fresh A 0)),
      Cluster.good k p ∧ real k p ∈ plus n f := by
  let I := fun t => t ∈ A.map (real k)
  let J := fun t => t ∈ D.map (real k)
  have l : count (plus n f) I ≤ A.length := by
    have h : select (plus n f) I ⊆ A.map (real k) := fun _ m => (mem_select.mp m).2
    have t := (select_nodup (extras_nodup _ _ _) _).length_le_of_subset h
    rw [List.length_map] at t
    exact t
  have r : D.length ≤ count (minus n f) J := by
    have h : D.map (real k) ⊆ select (minus n f) J := by
      intro t m
      refine mem_select.mpr ⟨?_,m⟩
      obtain ⟨q,a,rfl⟩ := List.mem_map.mp m
      exact (hd q a).2
    have t := nd.length_le_of_subset h
    rw [List.length_map] at t
    exact t
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt (Nat.lt_of_le_of_lt l (Nat.lt_of_lt_of_le lt r))
  apply reverse c size small
  intro t ht x _ ni j act
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp j
  have sq := List.all_eq_true.mp pos _ (List.mem_append.mpr (.inr hq))
  obtain ⟨p,mp,gp,rfl⟩ := Cluster.locate (hd q hq).1 sq act
  have np : p ∉ A := fun a => ni (List.mem_map.mpr ⟨p,a,rfl⟩)
  have w := c.support _ (List.mem_append.mpr (.inl ht))
  have b : cell p.1 p.2 = 0 := by
    unfold NW at w
    rw [← Cluster.aligned (n:=n) gp (by omega)]
    exact (extras_mem.mp ht).2.2.2
  exact no ⟨p,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨q,hq,mp⟩),decide_eq_true ⟨np,b⟩⟩,gp,ht⟩

theorem sound (c : Probe.Supported n f) (size : (minus n f).length ≤ (plus n f).length)
    (small : (minus n f).length ≤ b) (low : b ≤ 5)
    (ha : Cluster.inside k A (plus n f)) (hd : Cluster.inside k D (minus n f))
    (nd : (D.map (real k)).Nodup) (h : search b fuel A D = true) : False := by
  induction fuel generalizing A D with
  | zero => simp [search] at h
  | succ fuel ih =>
    rw [search] at h
    split at h
    · rename_i pos
      split at h
      · rename_i z found
        obtain ⟨q,m,g,t,u,_⟩ := forced_hole c pos ha hd
          (List.mem_of_find?_eq_some found) (List.find?_some found)
        have nd' : ((q::D).map (real k)).Nodup := List.nodup_cons.mpr ⟨u,nd⟩
        have hd' := extend hd g t
        split at h
        · have sub : (q::D).map (real k) ⊆ minus n f := by
            intro y my
            obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
            exact (hd' _ mx).2
          have l := nd'.length_le_of_subset sub
          rw [List.length_map,List.length_cons] at l
          omega
        exact ih ha hd' nd' (List.all_eq_true.mp h _ m)
      split at h
      · rename_i lt
        obtain ⟨x,m,g,t⟩ := peer c size (by omega) pos hd nd lt
        exact ih (extend ha g t) hd nd (List.all_eq_true.mp h _ m)
      contradiction
    contradiction

theorem strict (hn : 20≤n) (ok : legal n f)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p)
    (small : count (requests n f) Q ≤ b) (low : b ≤ 5)
    (test : ∀ i j, check b i j = true) :
    count (requests n f) Q < count (minus n f) (Neighbours n f Q) := by
  apply Nat.lt_of_not_ge
  intro h
  let g := prune n f Q
  have u := pruned_interior hn ok Q
  have c : Probe.Supported (side n) (packed n g) :=
    ⟨by unfold side;omega,packed_legal hn u,packed_support hn u⟩
  have del : (minus (side n) (packed n g)).length ≤ count (minus n f) (Neighbours n f Q) := by
    have sub : minus (side n) (packed n g) ⊆ (select (minus n f) (Neighbours n f Q)).map (pack n) := by
      intro z mz
      obtain ⟨y,m,rfl⟩ := Ledge.remove_source mz
      exact List.mem_map.mpr ⟨y,mem_select.mpr (prune_minus.mp m),rfl⟩
    have t := (holes_nodup _ _ _).length_le_of_subset sub
    rw [List.length_map] at t
    exact t
  have adds : (plus (side n) (packed n g)).length = count (requests n f) Q :=
    Layer.demand_length hn ok Q
  have m := to_pack hn u (prune_plus.mpr ⟨mp,qp⟩)
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inl (mem_select.mp mp).1))
  obtain ⟨i,j,k,e,v⟩ := normalize (c.support _ (List.mem_append.mpr (.inl m))) (image_marked pm mark)
  have t := test i j
  simp only [check,e,ite_true] at t
  have eq : real k (root i j) = pack n p := by
    rw [← v]
    simp only [real,root,Wing.step,Prod.ext_iff];omega
  refine sound c (by omega) (by omega) low (k:=k) ?_ ?_ ?_ t
  · intro y my
    rw [List.mem_singleton.mp my,eq]
    exact ⟨by simp only [Cluster.good,root,Wing.step];omega,m⟩
  · simp [Cluster.inside]
  simp

end GuardStrips.SquareHall.RigidCut.CircuitBlock
