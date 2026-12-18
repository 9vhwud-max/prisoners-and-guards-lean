import GuardStrips.ClusterSound
import GuardStrips.ClusterCheck
import GuardStrips.RigidCutSmall

/-! # Local growth and active Hall for any five requests

Only the local growth proof uses the canonical board and its marked
site. The last three theorems apply on arbitrary legal boards.
-/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Normal Probe
set_option maxHeartbeats 1400000
variable {n : Nat} {f : Field} {p : Point} {Q : Point → Prop}

theorem five_local (c : Canonical n f) (m : p ∈ plus n f) (a : Bridge.marked n p) :
    5 ≤ count (minus n f) (fun q => within p q 10) :=
  upgrade (of_canonical c) m a certified (c.four_local m a)

theorem minimum (c : Canonical n f) :
    5 ≤ (minus n f).length ∧ 6 ≤ (requests n f).length := by
  obtain ⟨x,h,_,mark⟩ := c.obstruction.phase
  have a := Nat.le_trans (five_local c (mem_select.mp h).1 mark) (count_le _ _)
  have b : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  rw [c.regular_all]
  have := c.one
  omega

/-- The bound on canonical edits descends to every profitable NW edit. -/
theorem edit_size (hn : 20≤n) (r : n%20=0) (w : Win n f) :
    11 ≤ (changeSet n f (reference n)).length := by
  generalize h : (changeSet n f (reference n)).length = k
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    by_cases more : ∃ g, Win n g ∧ (changeSet n g (reference n)).length < k
    · obtain ⟨g,v,l⟩ := more
      exact Nat.le_trans (ih _ l v rfl) (Nat.le_of_lt l)
    have c : Canonical n f :=
      ⟨hn,r,w.1,w.2.1,w.2.2,fun g v => Nat.le_of_not_gt fun lt =>
        more ⟨g,v,h ▸ lt⟩⟩
    have a := minimum c
    rw [c.regular_all] at a
    rw [changeSet,List.length_append] at h
    change (plus n f).length + (minus n f).length = k at h
    omega

theorem interior_size (hn : 20≤n) (i : Interior n f)
    (g : total n (reference n) < total n f) :
    11 ≤ (plus n f).length + (minus n f).length := by
  have t : Win (side n) (packed n f) :=
    ⟨packed_legal hn i,packed_support hn i,by have := packed_count hn i;omega⟩
  have h := edit_size (by unfold side;omega) (by unfold side;omega) t
  rw [changeSet,List.length_append] at h
  have l : plus (side n) (packed n f) ⊆ (plus n f).map (pack n) :=
    fun _ m => List.mem_map.mpr (Ledge.insert_source m)
  have u : minus (side n) (packed n f) ⊆ (minus n f).map (pack n) :=
    fun _ m => List.mem_map.mpr (Ledge.remove_source m)
  have a := (extras_nodup _ _ _).length_le_of_subset l
  have b := (holes_nodup _ _ _).length_le_of_subset u
  rw [List.length_map] at a b
  exact Nat.le_trans h (Nat.add_le_add a b)

private theorem tally {xs ys : List Point} (hx : xs.Nodup) (hy : ys.Nodup)
    (m : ∀ p, p ∈ xs ↔ p ∈ ys ∧ Q p) : xs.length = count ys Q :=
  Nat.le_antisymm
    (hx.length_le_of_subset (fun _ h => mem_select.mpr ((m _).mp h)))
    ((select_nodup hy _).length_le_of_subset (fun _ h => (m _).mpr (mem_select.mp h)))

theorem small_cut (hn : 20≤n) (ok : legal n f)
    (small : count (requests n f) Q ≤ 5) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) := by
  let g := prune n f Q
  have i := pruned_interior hn ok Q
  have a : (plus n g).length = count (requests n f) Q :=
    tally (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _) (fun _ => prune_plus)
  have b : (minus n g).length = count (minus n f) (near (requests n f) (Active n f) Q) :=
    tally (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => prune_minus)
  have bal : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance i.ok (BandRepair.repaired_legal n hn)
  apply Nat.le_of_not_gt
  intro bad
  have sz : 11 ≤ (plus n g).length + (minus n g).length :=
    interior_size hn i (show total n (reference n) < total n g by omega)
  omega

/-- No restriction on other requests, holes, or their positions. -/
theorem small_matching (hn : 20≤n) (ok : legal n f)
    (small : count (requests n f) Q ≤ 5) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) 0) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _) (holes_nodup _ _ _)
  intro A
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (small_cut hn ok (Nat.le_trans
    (count_mono (fun _ _ h => h.1)) small)) ?_
  apply count_mono
  rintro q _ ⟨p,m,⟨t,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,t⟩,b,e⟩

theorem deficient_size (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) < count (requests n f) Q) :
    5 ≤ count (minus n f) (near (requests n f) (Active n f) Q) ∧
      6 ≤ count (requests n f) Q := by
  obtain ⟨A,sub,c⟩ := circuit_inside (xs:=requests n f) (select_nodup (extras_nodup _ _ _) _) bad
  have b := c.balance
  have sz : 6 ≤ count (requests n f) A := by
    apply Nat.le_of_not_gt
    intro h
    have := small_cut hn ok (Q:=A) (by omega)
    omega
  have a := count_mono sub
  have u : count (minus n f) (near (requests n f) (Active n f) A) ≤
      count (minus n f) (near (requests n f) (Active n f) Q) := by
    apply count_mono
    rintro q _ ⟨p,m,t,e⟩
    exact ⟨p,m,sub _ m t,e⟩
  omega

end GuardStrips.SquareHall.RigidCut.Cluster
