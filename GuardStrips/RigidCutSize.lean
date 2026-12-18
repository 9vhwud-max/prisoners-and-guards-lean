import GuardStrips.RigidCutLocal

/-! # Size and local crowding in a canonical circuit -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing Probe
set_option maxHeartbeats 1600000
variable {n : Nat} {f : Field} {p q r : Point}

private theorem pair_count {xs : List Point} (h : xs.Nodup) (x y : Point) :
    count xs (fun z => z=x ∨ z=y) ≤ 2 :=
  (select_nodup h (fun z => z=x ∨ z=y)).length_le_of_subset
    (show select xs (fun z => z=x ∨ z=y) ⊆ [x,y] from fun _ m => by
      simpa only [List.mem_cons,List.mem_nil_iff,or_false] using (mem_select.mp m).2)

namespace Canonical
variable (c : Canonical n f)
include c

/-- Every pair of holes resists *every* pair of single deletions, even
if the holes are not adjacent to the deleted requests. -/
theorem pair_failure (hq : q ∈ minus n f) (hr : r ∈ minus n f) (d : q≠r) (x y : Point) :
    ∃ z, full n (undo n f (fun a => a=x ∨ a=y) (fun b => b=q ∨ b=r)) z := by
  apply failure c.ok
  intro ok
  have h : 2 ≤ count (minus n f) (fun b => b=q ∨ b=r) := by
    have sub : [q,r] ⊆ select (minus n f) (fun b => b=q ∨ b=r) := by
      intro b m
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
      exact mem_select.mpr ⟨by rcases m with e|e <;> subst b <;> assumption,m⟩
    exact (show [q,r].Nodup by simp [d]).length_le_of_subset sub
  have := c.strict ok (by omega)
  have b : count (plus n f) (fun a => a=x ∨ a=y) ≤ 2 :=
    pair_count (extras_nodup _ _ _) _ _
  omega

theorem two_more (hq : q ∈ minus n f) (hr : r ∈ minus n f) (d : q≠r)
    (l : close p q) (u : close p r) :
    ∃ z ∈ plus n f, ∃ w ∈ plus n f, z≠p ∧ w≠p ∧ z≠w ∧ within p z 4 ∧ within p w 4 := by
  have extra (v : Point) :
      ∃ t ∈ plus n f, t≠p ∧ t≠v ∧ within p t 4 := by
    obtain ⟨_,over⟩ := c.pair_failure hq hr d p v
    obtain ⟨t,m,b,_,ne,side,e,_⟩ := influence c.large c.ok over
    have k := active_close e
    refine ⟨t,m,fun h => ne (.inl h),fun h => ne (.inr h),?_⟩
    rcases side with eq|eq <;> subst b <;> unfold close at k l u <;> unfold within <;> omega
  obtain ⟨z,hz,nz,_,bz⟩ := extra p
  obtain ⟨w,hw,nw,ne,bw⟩ := extra z
  exact ⟨z,hz,w,hw,nz,nw,Ne.symm ne,bz,bw⟩

end Canonical

namespace Probe.Supported
variable (c : Probe.Supported n f)
include c

def Rich (n : Nat) (f : Field) (p : Point) :=
  ∃ z ∈ plus n f, ∃ w ∈ plus n f, z≠p ∧ w≠p ∧ z≠w ∧ within p z 4 ∧ within p w 4

private theorem uncovered (rich : Rich n f p) (m : p ∈ plus n f) (a : Bridge.marked n p)
    (hq : q ∈ minus n f) (hr : r ∈ minus n f)
    (l : close p q) (u : close p r)
    (s : Point) (hs : s ∈ minus n f) (bs : within p s 6) :
    ∃ t ∈ minus n f, within p t 6 ∧ ¬(t=q ∨ t=r ∨ t=s) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,hz,w,hw,nz,nw,ne,bz,bw⟩ := rich
  obtain ⟨i,j,k,e,rfl⟩ := normalize (c.support p (List.mem_append.mpr (.inl m))) a
  have lo (b : Nat) (h : b≤6) : b ≤ (sample i j).1 ∧ b ≤ (sample i j).2 := by
    simp only [sample];omega
  obtain ⟨Q,mq,rfl⟩ := Probe.find (lo 2 (by decide)) (k:=k) (q:=q) l
  obtain ⟨R,mr,rfl⟩ := Probe.find (lo 2 (by decide)) (k:=k) (q:=r) u
  obtain ⟨S,ms,rfl⟩ := Probe.find (lo 6 (by decide)) bs
  obtain ⟨Z,mz,rfl⟩ := Probe.find (lo 4 (by decide)) bz
  obtain ⟨W,mw,rfl⟩ := Probe.find (lo 4 (by decide)) bw
  exact local_exclusion c (q:=Q) (r:=R) (s:=S) e
    (List.mem_filter.mpr ⟨mq,decide_eq_true (on_minus c hq)⟩)
    (List.mem_filter.mpr ⟨mr,decide_eq_true (on_minus c hr)⟩)
    (List.mem_filter.mpr ⟨ms,decide_eq_true (on_minus c hs)⟩)
    m mz hz mw hw (fun h => nz (congrArg (fun v => Wing.step v k) h))
    (fun h => nw (congrArg (fun v => Wing.step v k) h))
    (fun h => ne (congrArg (fun v => Wing.step v k) h))
    (fun t h b => Classical.byContradiction fun notin => no ⟨t,h,b,notin⟩)

/-- Each exceptional request forces a cluster of at least four holes
in the ambient radius-six square; at least two are conflicts. -/
theorem four_local (rich : Rich n f p) (m : p ∈ plus n f) (a : Bridge.marked n p) :
    4 ≤ count (minus n f) (fun q => within p q 6) := by
  obtain ⟨q,hq,r,hr,l,u,d⟩ := first_two c m a
  have bq : within p q 6 := by unfold close at l; unfold within; omega
  have br : within p r 6 := by unfold close at u; unfold within; omega
  obtain ⟨s,hs,bs,ns⟩ := c.uncovered rich m a hq hr l u q hq bq
  obtain ⟨t,ht,bt,nt⟩ := c.uncovered rich m a hq hr l u s hs bs
  have nd : [t,s,q,r].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,List.nodup_nil]
    grind
  have sub : [t,s,q,r] ⊆ select (minus n f) (fun x => within p x 6) := by
    intro b h
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with e|e|e|e <;> subst b <;> exact mem_select.mpr ⟨by assumption,by assumption⟩
  exact nd.length_le_of_subset sub

end Probe.Supported

namespace Canonical
variable (c : Canonical n f)
include c

theorem four_local (m : p ∈ plus n f) (a : Bridge.marked n p) :
    4 ≤ count (minus n f) (fun q => within p q 6) := by
  have h : Probe.Supported n f := ⟨c.large,c.ok,c.support⟩
  obtain ⟨q,hq,r,hr,l,u,d⟩ := first_two h m a
  exact h.four_local (c.two_more hq hr d l u) m a

theorem minimum : 4 ≤ (minus n f).length ∧ 5 ≤ (requests n f).length := by
  obtain ⟨x,h,_,mark⟩ := c.obstruction.phase
  have a := Nat.le_trans (c.four_local (mem_select.mp h).1 mark) (count_le _ _)
  have b : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  rw [c.regular_all]
  have := c.one
  omega

end Canonical
end GuardStrips.SquareHall.RigidCut
