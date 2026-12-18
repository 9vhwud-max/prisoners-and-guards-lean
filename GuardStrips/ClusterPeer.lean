import GuardStrips.ClusterGeometry

/-! Strict exchange forces a new request near any nonempty group of
known deletions with at most as many known neighbours. -/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Probe
set_option maxHeartbeats 1400000
variable {n k : Nat} {f : Field} {p q : Point} {A D F : List Point}

theorem focus_valid (nd : (D.map (real k)).Nodup) :
    focus A D ⊆ D ∧ ((focus A D).map (real k)).Nodup := by
  unfold focus
  split
  · rename_i q e
    exact ⟨fun x h => List.mem_singleton.mp h ▸ List.mem_of_find?_eq_some e, by simp⟩
  · exact ⟨fun _ h => h,nd⟩

/-- The graph condition needed here is weaker than strict exchange for
all legal reversals. It only considers separated pairs of sets. -/
structure Strong (n : Nat) (f : Field) extends Probe.Supported n f where
  strict : ∀ {I J : Point → Prop},
    (∀ p ∈ plus n f, ∀ q ∈ minus n f, ¬I p → J q → ¬close p q) →
    0 < count (minus n f) J → count (minus n f) J < count (plus n f) I

theorem of_canonical (c : Canonical n f) : Strong n f := by
  refine ⟨⟨c.large,c.ok,c.support⟩,?_⟩
  intro I J s pos
  exact c.strict (safe_undo c.large c.ok
    (fun p hp q hq a b e => s p hp q hq a b (active_close e))) pos

variable (c : Strong n f)
include c

theorem forced_peer (pos : (A ++ D).all safe = true)
    (hd : inside k D (minus n f))
    (sub : F ⊆ D) (nd : (F.map (real k)).Nodup)
    (lt : 0 < F.length ∧ (zone A F).length ≤ F.length) :
    ∃ p ∈ ((F.flatMap (fun q => Probe.box q 2)).eraseDups.filter (fresh A 0)),
      good k p ∧ real k p ∈ plus n f ∧ ∃ q ∈ D, close (real k p) (real k q) := by
  let I := fun t => t ∈ (zone A F).map (real k)
  let J := fun t => t ∈ F.map (real k)
  have l : count (plus n f) I ≤ (zone A F).length := by
    have h : select (plus n f) I ⊆ (zone A F).map (real k) := fun _ m => (mem_select.mp m).2
    have t := (select_nodup (extras_nodup _ _ _) _).length_le_of_subset h
    rw [List.length_map] at t
    exact t
  have r : F.length ≤ count (minus n f) J := by
    have h : F.map (real k) ⊆ select (minus n f) J := by
      intro t m
      refine mem_select.mpr ⟨?_,m⟩
      obtain ⟨q,a,rfl⟩ := List.mem_map.mp m
      exact (hd q (sub a)).2
    have t := nd.length_le_of_subset h
    rw [List.length_map] at t
    exact t
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_le (Nat.le_trans l (Nat.le_trans lt.2 r))
  apply c.strict _ (Nat.lt_of_lt_of_le lt.1 r)
  intro t ht x _ ni j act
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp j
  have sq := List.all_eq_true.mp pos _ (List.mem_append.mpr (.inr (sub hq)))
  have gq := (hd q (sub hq)).1
  obtain ⟨p,mp,gp,rfl⟩ := locate gq sq act
  have np : p ∉ A := by
    intro a
    apply ni
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr
      ⟨a,List.any_eq_true.mpr ⟨q,hq,(near_real gp gq).mpr act⟩⟩,rfl⟩
  have w := c.support _ (List.mem_append.mpr (.inl ht))
  have b : cell p.1 p.2 = 0 := by
    unfold NW at w
    rw [← aligned (n:=n) gp (by omega)]
    exact (extras_mem.mp ht).2.2.2
  apply no
  refine ⟨p,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨q,hq,mp⟩),?_⟩,gp,ht,q,sub hq,act⟩
  exact decide_eq_true ⟨np,b⟩

end GuardStrips.SquareHall.RigidCut.Cluster
