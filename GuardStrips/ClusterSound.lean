import GuardStrips.ClusterPeer

/-! # Soundness: either branch extends a genuine partial configuration

The radius argument uses a gap of four between the inner and outer
hole counts. This keeps every visited request within two of the inner
square and every window read within the outer square.
-/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Probe
set_option maxHeartbeats 1800000
variable {n k b d fuel : Nat} {f : Field} {p : Point} {A D : List Point}

variable (c : Strong n f)
include c

theorem refute (size : count (minus n f) (fun q => within p q d) ≤ b)
    (gap : ∀ q ∈ minus n f, within p q (d+4) → within p q d)
    (ha : inside k A (plus n f)) (hd : inside k D (minus n f))
    (ra : ∀ a ∈ A, within p (real k a) (d+2)) (rd : ∀ q ∈ D, within p (real k q) d)
    (nd : (D.map (real k)).Nodup) (h : search b fuel A D = true) : False := by
  induction fuel generalizing A D with
  | zero => simp [search] at h
  | succ fuel ih =>
    rw [search] at h
    split at h
    · rename_i pos
      split at h
      · rename_i z found
        obtain ⟨q,m,g,t,u,a,ma,cl⟩ := forced_hole c.toSupported pos ha hd
          (List.mem_of_find?_eq_some found) (List.find?_some found)
        have rq : within p (real k q) d := by
          have v := ra a ma
          exact gap _ t (by unfold Probe.within at v ⊢; unfold close at cl; omega)
        have nd' : ((q::D).map (real k)).Nodup := List.nodup_cons.mpr ⟨u,nd⟩
        have rd' : ∀ y ∈ q::D, within p (real k y) d := by
          intro y my
          rcases List.mem_cons.mp my with rfl | l
          · exact rq
          · exact rd _ l
        have hd' := extend hd g t
        split at h
        · rename_i big
          have sub : (q::D).map (real k) ⊆
              select (minus n f) (fun y => within p y d) := by
            intro y my
            obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
            exact mem_select.mpr ⟨(hd' _ mx).2,rd' _ mx⟩
          have l := Nat.le_trans (nd'.length_le_of_subset sub) size
          rw [List.length_map,List.length_cons] at l
          omega
        · exact ih ha hd' ra rd' nd' (List.all_eq_true.mp h _ m)
      · dsimp only at h
        split at h
        · rename_i lt
          obtain ⟨sub,ndf⟩ := focus_valid (A:=A) nd
          obtain ⟨x,m,g,t,q,mq,e⟩ := forced_peer c pos hd sub ndf lt
          have a : within p (real k x) (d+2) := by
            have r := rd q mq
            unfold Probe.within at r ⊢
            unfold close at e
            omega
          refine ih (extend ha g t) hd ?_ rd nd (List.all_eq_true.mp h _ m)
          intro y my
          rcases List.mem_cons.mp my with rfl | l
          · exact a
          · exact ra _ l
        · contradiction
    · contradiction

/-- Any successful table of budget b upgrades a local bound b at
radius d to b+1 at radius d+4. -/
theorem upgrade (m : p ∈ plus n f) (a : Bridge.marked n p)
    (table : ∀ i j, check b i j = true)
    (inner : b ≤ count (minus n f) (fun q => within p q d)) :
    b+1 ≤ count (minus n f) (fun q => within p q (d+4)) := by
  apply Nat.le_of_not_gt
  intro h
  have sub : select (minus n f) (fun q => within p q d) ⊆
      select (minus n f) (fun q => within p q (d+4)) := by
    intro x hx
    obtain ⟨mx,r⟩ := mem_select.mp hx
    exact mem_select.mpr ⟨mx,by unfold within at r ⊢; omega⟩
  have size : count (minus n f) (fun q => within p q d) ≤ b :=
    Nat.le_trans ((select_nodup (holes_nodup _ _ _) _).length_le_of_subset sub) (Nat.le_of_lt_succ h)
  have gap : ∀ q ∈ minus n f, within p q (d+4) → within p q d := by
    intro q mq r
    apply Classical.byContradiction
    intro no
    have nd : (q::select (minus n f) (fun q => within p q d)).Nodup :=
      List.nodup_cons.mpr ⟨fun mm => no (mem_select.mp mm).2,
        select_nodup (holes_nodup _ _ _) _⟩
    have l : count (minus n f) (fun q => within p q d) + 1 ≤
        count (minus n f) (fun q => within p q (d+4)) := by
      apply nd.length_le_of_subset
      intro y my
      rcases List.mem_cons.mp my with rfl|t
      · exact mem_select.mpr ⟨mq,r⟩
      · exact sub t
    omega
  obtain ⟨i,j,k,e,rfl⟩ := normalize (c.support _ (List.mem_append.mpr (.inl m))) a
  have t := table i j
  simp only [check,e,ite_true] at t
  have u : real k (root i j) = Wing.step (sample i j) k := by
    simp only [real,root,Wing.step,Prod.ext_iff];omega
  apply refute c size gap (k:=k) _ _ _ _ _ t
  · intro y my
    rw [List.mem_singleton.mp my,u]
    exact ⟨by simp only [good,root,Wing.step];omega,m⟩
  · simp [inside]
  · intro y my
    rw [List.mem_singleton.mp my,u]
    unfold within;omega
  · simp
  · simp

end GuardStrips.SquareHall.RigidCut.Cluster
