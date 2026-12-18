import GuardStrips.CircuitLoad

/-! # Exclusion is sound even with negative assignments -/
namespace GuardStrips.SquareHall.RigidCut.Split
open Rings Hall Wing Probe Cluster
set_option maxHeartbeats 2200000
variable {n k b d fuel : Nat} {f : Field} {p : Point} {A D na nd : List Point}

variable (c : Strong n f)
include c

theorem refute (size : count (minus n f) (fun q => within p q d) ≤ b)
    (gap : ∀ q ∈ minus n f, within p q (d+4) → within p q d)
    (hp : ∀ x, Cluster.good k x → within p (real k x) d → Cluster.safe x = true)
    (ha : inside k A (plus n f)) (hd : inside k D (minus n f))
    (ra : ∀ a ∈ A, within p (real k a) (d+2)) (rd : ∀ q ∈ D, within p (real k q) d)
    (nod : (D.map (real k)).Nodup)
    (ba : ∀ x ∈ na, ¬ (Cluster.good k x ∧ real k x ∈ plus n f))
    (bd : ∀ x ∈ nd, ¬ (Cluster.good k x ∧ real k x ∈ minus n f))
    (h : run b fuel A D na nd = true) : False := by
  induction fuel generalizing A D na nd with
  | zero => simp [run] at h
  | succ fuel ih =>
    cases A with
    | nil => simp [run] at h
    | cons a as =>
      rw [run] at h
      dsimp only at h
      split at h
      · rename_i pos
        have sa := List.all_eq_true.mp pos a (by simp)
        split at h
        · exact Nat.not_lt_of_le (bound c size gap hp ha hd ra rd nod pos) ‹_›
        split at h
        · rename_i z found
          have mz : z ∈ centres (a::as) := by
            rcases List.mem_cons.mp (List.mem_of_find?_eq_some found) with rfl|m
            · exact self_mem sa
            · exact List.mem_flatMap.mpr ⟨a,by simp,m⟩
          obtain ⟨v,m,g,t,u,x,mx,cl⟩ := forced_hole c.toSupported pos ha hd mz
            (List.find?_some found)
          split at h
          · rename_i big
            have rv := gap _ t (by
              have r := ra x mx
              unfold Probe.within at r ⊢; unfold close at cl; omega)
            have nd' : ((v::D).map (real k)).Nodup := List.nodup_cons.mpr ⟨u,nod⟩
            have sub : (v::D).map (real k) ⊆ select (minus n f) (fun q => within p q d) := by
              intro y my
              obtain ⟨w,mw,rfl⟩ := List.mem_map.mp my
              rcases List.mem_cons.mp mw with rfl|l
              · exact mem_select.mpr ⟨t,rv⟩
              · exact mem_select.mpr ⟨(hd w l).2,rd _ l⟩
            have l := Nat.le_trans (nd'.length_le_of_subset sub) size
            rw [List.length_map,List.length_cons] at l
            omega
          · obtain ⟨q,mq,⟨gq,tq⟩,ban,new,passed⟩ := first_real bd ⟨v,m,g,t⟩ h
            obtain ⟨w,mw,zw⟩ := List.mem_flatMap.mp mz
            have sw := List.all_eq_true.mp pos w (List.mem_append.mpr (.inl mw))
            simp only [Cluster.safe,decide_eq_true_eq] at sw
            have rz := (box_iff (by omega)).mp zw
            unfold within at rz
            obtain ⟨mq',fr⟩ := List.mem_filter.mp mq
            have rq := (box_iff (by omega)).mp mq'
            have r := ra _ mw
            have gw := (ha _ mw).1
            have realq := gap _ tq (by
              simp only [within,real] at r rq ⊢
              unfold Cluster.good at gw gq
              omega)
            have uniq : real k q ∉ D.map (real k) := by
              intro no
              obtain ⟨y,my,e⟩ := List.mem_map.mp no
              have gy := (hd _ my).1
              simp only [real,Prod.ext_iff] at e
              simp only [fresh,decide_eq_true_eq] at fr
              unfold Cluster.good at gy gq
              exact fr.1 ((show y=q by rw [Prod.ext_iff];omega) ▸ my)
            exact ih ha (extend hd gq tq) ra (List.forall_mem_cons.mpr ⟨realq,rd⟩)
              (List.nodup_cons.mpr ⟨uniq,nod⟩) ba new passed
        · split at h
          · rename_i enough
            obtain ⟨sub,ndf⟩ := focus_valid (A:=a::as) nod
            obtain ⟨x,m,g,t,_⟩ := forced_peer c pos hd sub ndf enough
            obtain ⟨y,my,⟨gy,ty⟩,ban,new,passed⟩ := first_real ba ⟨x,m,g,t⟩ h
            obtain ⟨q,mq,near⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp
              (List.mem_filter.mp my).1)
            have u := sub mq
            have s := List.all_eq_true.mp pos q (List.mem_append.mpr (.inr u))
            simp only [Cluster.safe,decide_eq_true_eq] at s
            have w := (box_iff s).mp near
            have r := rd q u
            have gq := (hd _ u).1
            refine ih (extend ha gy ty) hd (List.forall_mem_cons.mpr ⟨?_,ra⟩)
              rd nod new bd passed
            simp only [within,real] at r w ⊢
            unfold Cluster.good at gy gq
            omega
          · contradiction
      · contradiction

theorem upgrade (m : p ∈ plus n f) (a : Bridge.marked n p)
    (limit : d ≤ 26)
    (table : ∀ i j, test b i j = true)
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
  simp only [test,e,ite_true] at t
  have u : real k (root i j) = Wing.step (sample i j) k := by
    simp only [real,root,Wing.step,Prod.ext_iff];omega
  apply refute c size gap (k:=k) _ _ _ _ _ _ _ _ t
  · intro x gx r
    simp only [within,real,Wing.step,sample] at r
    simp only [Cluster.safe,decide_eq_true_eq]
    unfold Cluster.good at gx
    omega
  · intro y my
    rw [List.mem_singleton.mp my,u]
    exact ⟨by simp only [Cluster.good,root,Wing.step];omega,m⟩
  · simp [Cluster.inside]
  · intro y my
    rw [List.mem_singleton.mp my,u]
    unfold within;omega
  · simp
  · simp
  · simp
  · simp

end GuardStrips.SquareHall.RigidCut.Split
