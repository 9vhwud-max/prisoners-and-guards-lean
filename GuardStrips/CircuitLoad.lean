import GuardStrips.CircuitBranch
import GuardStrips.ClusterSound

/-! # Load invariant for a retained addition -/
namespace GuardStrips.SquareHall.RigidCut.Split
open Rings Hall Wing Probe Cluster
set_option maxHeartbeats 2600000
variable {n k d b : Nat} {f : Field} {A D : List Point} {a q : Point}

theorem first_real {g : Point → List Point → Bool} {U : Point → Prop}
    {xs ban : List Point} (empty : ∀ p ∈ ban, ¬ U p)
    (existsIn : ∃ p ∈ xs, U p) (h : branch g xs ban = true) :
    ∃ p ∈ xs, U p ∧ ∃ t, (∀ x ∈ t, ¬ U x) ∧ g p t = true := by
  induction xs generalizing ban with
  | nil => simp at existsIn
  | cons p ps ih =>
    rw [branch] at h
    have tail (no : ¬ U p) : ∃ x ∈ ps, U x := by
      obtain ⟨x,m,u⟩ := existsIn
      rcases List.mem_cons.mp m with rfl|l
      · exact False.elim (no u)
      · exact ⟨x,l,u⟩
    split at h
    · rename_i m
      obtain ⟨x,mx,u,t,r,s⟩ := ih empty (tail (empty p m)) h
      exact ⟨x,.tail _ mx,u,t,r,s⟩
    · obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp h
      by_cases u : U p
      · exact ⟨p,by simp,u,ban,empty,here⟩
      · obtain ⟨x,mx,v,t,r,s⟩ := ih (by simp only [List.forall_mem_cons]; exact ⟨u,empty⟩) (tail u) rest
        exact ⟨x,.tail _ mx,v,t,r,s⟩

theorem load_step (s : Cluster.safe a = true) (v : cell q.1 q.2 = 1) :
    loadAt A D a ≤ loadAt A (q::D) a + 1 := by
  simp only [Cluster.safe,decide_eq_true_eq] at s
  have step (i j : Nat) :
      paint A D i j ≤ paint A (q::D) i j + (if (i,j) = q then 1 else 0) := by
    by_cases h : (i,j) = q
    · subst q
      simp [Cluster.paint,v]
      repeat' first | omega | split
    · simp [Cluster.paint,h]
  have cap :
      (if (a.1+0-1,a.2+0-1) = q then 1 else 0) +
      (if (a.1+1-1,a.2+0-1) = q then 1 else 0) +
      (if (a.1+2-1,a.2+0-1) = q then 1 else 0) +
      (if (a.1+0-1,a.2+1-1) = q then 1 else 0) +
      (if (a.1+2-1,a.2+1-1) = q then 1 else 0) +
      (if (a.1+0-1,a.2+2-1) = q then 1 else 0) +
      (if (a.1+1-1,a.2+2-1) = q then 1 else 0) +
      (if (a.1+2-1,a.2+2-1) = q then 1 else 0) ≤ 1 := by
    simp only [Prod.ext_iff]
    repeat' first | omega | split
  simp only [loadAt,around]
  have h00 := step (a.1+0-1) (a.2+0-1)
  have h10 := step (a.1+1-1) (a.2+0-1)
  have h20 := step (a.1+2-1) (a.2+0-1)
  have h01 := step (a.1+0-1) (a.2+1-1)
  have h21 := step (a.1+2-1) (a.2+1-1)
  have h02 := step (a.1+0-1) (a.2+2-1)
  have h12 := step (a.1+1-1) (a.2+2-1)
  have h22 := step (a.1+2-1) (a.2+2-1)
  omega

theorem self_mem (s : Cluster.safe a = true) : a ∈ centres (a::A) := by
  simp only [Cluster.safe,decide_eq_true_eq] at s
  exact List.mem_flatMap.mpr ⟨a,by simp,(box_iff (by omega)).mpr (by unfold within;omega)⟩

theorem bound {D : List Point} (c : Strong n f)
    (size : count (minus n f) (fun y => within q y d) ≤ b)
    (gap : ∀ y ∈ minus n f, within q y (d+4) → within q y d)
    (hp : ∀ x, Cluster.good k x → within q (real k x) d → Cluster.safe x = true)
    (ha : inside k (a::A) (plus n f)) (hd : inside k D (minus n f))
    (ra : ∀ x ∈ a::A, within q (real k x) (d+2))
    (rd : ∀ y ∈ D, within q (real k y) d)
    (nd : (D.map (real k)).Nodup)
    (pos : ((a::A) ++ D).all Cluster.safe = true) :
    loadAt (a::A) D a + D.length ≤ 4+b := by
  have sa := List.all_eq_true.mp pos a (by simp)
  have sub : D.map (real k) ⊆ select (minus n f) (fun y => within q y d) := by
    intro y my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    exact mem_select.mpr ⟨(hd _ mx).2,rd _ mx⟩
  have l := Nat.le_trans (nd.length_le_of_subset sub) size
  rw [List.length_map] at l
  by_cases e : loadAt (a::A) D a ≤ 4
  · omega
  have z : bad (a::A) D a = true := by
    refine decide_eq_true ⟨?_,Nat.lt_of_not_ge e⟩
    simp [Cluster.paint]
  obtain ⟨y,m,g,t,u,x,mx,cl⟩ := forced_hole c.toSupported pos ha hd (self_mem sa) z
  have val : fresh D 1 y = true := (List.mem_filter.mp m).2
  simp only [fresh,decide_eq_true_eq] at val
  have ry := gap _ t (by
    have v := ra x mx
    unfold Probe.within at v ⊢
    unfold close at cl
    omega)
  have step := load_step (A:=a::A) (D:=D) sa val.2
  have t' := bound c size gap hp ha (extend hd g t) ra
    (by simp only [List.forall_mem_cons]; exact ⟨ry,rd⟩) (List.nodup_cons.mpr ⟨u,nd⟩)
    (by simpa [List.all_append,hp y g ry] using pos)
  rw [List.length_cons] at t'
  omega
termination_by b+1-D.length
decreasing_by simp only [List.length_cons,List.length_map] at *; omega

end GuardStrips.SquareHall.RigidCut.Split
