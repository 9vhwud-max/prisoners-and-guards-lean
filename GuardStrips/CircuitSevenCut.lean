import GuardStrips.ClusterSix
import GuardStrips.CircuitBranchSound

/-! # Seven distinct payments from an eighteen-step neighbourhood -/
namespace GuardStrips.SquareHall.RigidCut.Split
open Rings Hall Wing Normal Probe Cluster
set_option maxHeartbeats 1800000
variable {n : Nat} {f : Field} {p q : Point} {Q : Point → Prop}

theorem tag_eighteen (hn : 20 ≤ n) (i j : Nat) (e s d t : Bool)
    (l : level n i + start n e s ≤ level n j + start n d t+18)
    (r : level n j + start n d t ≤ level n i + start n e s+18) : e = d ∧ s = t := by
  have a : level n i ≤ n := by unfold level; omega
  have b : level n j ≤ n := by unfold level; omega
  have c : origin n e s ≤ 5 := by unfold origin; split <;> omega
  have f : origin n d t ≤ 5 := by unfold origin; split <;> omega
  unfold start at l r
  cases e <;> cases s <;> cases d <;> cases t <;>
    simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> first | simp | omega
  all_goals omega

theorem reflect_eighteen (hn : 20≤n) (m : p ∈ cells n) (a : q ∈ cells n)
    (h : within (pack n p) (pack n q) 18) : within p q 18 := by
  rw [pack_eq m,pack_eq a] at h
  simp only [within,offset] at h
  obtain ⟨e,s⟩ := tag_eighteen hn _ _ _ _ _ _ h.1 h.2.1
  rw [e,s] at h
  simp only [high,decide_eq_decide] at e s
  rw [cells_mem] at m a
  unfold within
  unfold level at h
  omega

variable (cert : ∀ i j, Split.test 6 i j = true)
include cert

theorem seventh (hn : 20 ≤ n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p) :
    7 ≤ count (minus n f) (fun q => Neighbours n f Q q ∧ within p q 18) := by
  let g := prune n f Q
  have i := pruned_interior hn ok Q
  have h := of_circuit hn ok c
  have m := to_pack hn i (prune_plus.mpr ⟨mp,qp⟩)
  have pm : p ∈ cells n := change_mem (List.mem_append.mpr (.inl (mem_select.mp mp).1))
  have t := image_marked pm mark
  have b := Split.upgrade (d:=14) h m t (by decide) cert (Cluster.upgrade h m t certified_six (strong_five h m t))
  let L := select (minus n f) (fun q => Neighbours n f Q q ∧ within p q 18)
  have sub : select (minus (side n) (packed n g)) (fun v => within (pack n p) v 18) ⊆
      L.map (pack n) := by
    intro v hv
    obtain ⟨k,s⟩ := mem_select.mp hv
    obtain ⟨y,my,rfl⟩ := Ledge.remove_source k
    obtain ⟨a,w⟩ := prune_minus.mp my
    have ym : y ∈ cells n := change_mem (List.mem_append.mpr (.inr a))
    exact List.mem_map.mpr ⟨y,mem_select.mpr ⟨a,w,reflect_eighteen hn pm ym s⟩,rfl⟩
  have v := (select_nodup (holes_nodup _ _ _) _).length_le_of_subset sub
  rw [List.length_map] at v
  exact Nat.le_trans b v

theorem large (hn : 20≤n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q) :
    7 ≤ count (minus n f) (Neighbours n f Q) ∧ 8 ≤ count (requests n f) Q := by
  have t : ∃ v ∈ requests n f, Q v ∧ Bridge.marked n v := by
    apply Classical.byContradiction
    intro no
    have b := active_unmarked hn ok (Q:=Q) (fun v m a k => no ⟨v,m,a,k⟩)
    have d : count (requests n f) Q = count (minus n f) (Neighbours n f Q)+1 := c.balance
    omega
  obtain ⟨v,m,a,k⟩ := t
  have h : 7 ≤ count (minus n f) (Neighbours n f Q) :=
    Nat.le_trans (seventh cert hn ok c m a k) (count_mono (fun _ _ t => t.1))
  have d : count (requests n f) Q = count (minus n f) (Neighbours n f Q)+1 := c.balance
  omega

theorem seven_cut (hn : 20≤n) (ok : legal n f)
    (small : count (requests n f) Q ≤ 7) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨B,s,e⟩ := circuit_inside (xs:=requests n f) (select_nodup (extras_nodup _ _ _) _) bad
  exact Nat.not_lt_of_le (Nat.le_trans (count_mono s) small) (large cert hn ok e).2

theorem seven_matching (hn : 20≤n) (ok : legal n f)
    (small : count (requests n f) Q ≤ 7) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) 0) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _) (holes_nodup _ _ _)
  intro A
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (seven_cut cert hn ok (Nat.le_trans
    (count_mono (fun _ _ h => h.1)) small)) ?_
  apply count_mono
  rintro q _ ⟨p,m,⟨t,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,t⟩,b,e⟩

theorem next_size (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) < count (requests n f) Q) :
    7 ≤ count (minus n f) (near (requests n f) (Active n f) Q) ∧
      8 ≤ count (requests n f) Q := by
  obtain ⟨A,sub,c⟩ := circuit_inside (xs:=requests n f) (select_nodup (extras_nodup _ _ _) _) bad
  have b := c.balance
  have sz : 8 ≤ count (requests n f) A := by
    apply Nat.le_of_not_gt
    intro h
    have := seven_cut cert hn ok (Q:=A) (by omega)
    omega
  have a := count_mono sub
  have u : count (minus n f) (near (requests n f) (Active n f) A) ≤
      count (minus n f) (near (requests n f) (Active n f) Q) := by
    apply count_mono
    rintro q _ ⟨p,m,t,e⟩
    exact ⟨p,m,sub _ m t,e⟩
  omega

end GuardStrips.SquareHall.RigidCut.Split
