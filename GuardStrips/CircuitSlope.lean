import GuardStrips.CircuitSwitch
import GuardStrips.CircuitTwin
import GuardStrips.LayerRepeatActive
import GuardStrips.LayerHall

/-! # One-step deletion slope, a cut inequality and an equivalent local obstruction

We can reduce the deletion budget by one while losing at most one in
population. The number of removed requests may be two, and a neutral
configuration can really require that price at every hole.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Rings Hall Normal Wing
set_option maxHeartbeats 2000000
variable {n m : Nat} {g f : Field} {Q : Point → Prop}

theorem peel (hn : 20 ≤ n) (e : Edit n g) (pos : 0 < (minus n g).length) :
    ∃ u, Edit n u ∧ plus n u ⊆ plus n g ∧ minus n u ⊆ minus n g ∧
      (minus n u).length + 1 = (minus n g).length ∧ total n g ≤ total n u + 1 := by
  obtain ⟨q,w,D,cost,ok⟩ := Twin.two hn e pos
  let u := undo n g D (fun y => y=q)
  have a : plus n u ⊆ plus n g := fun _ h => (undo_plus.mp h).1
  have b : minus n u ⊆ minus n g := fun _ h => (undo_minus.mp h).1
  have h : (plus n u).length = count (plus n g) (fun x => ¬D x) :=
    lengths (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _)
      (by intro x;rw [mem_select];exact undo_plus)
  have k : (minus n u).length = count (minus n g) (fun x => ¬x=q) :=
    lengths (holes_nodup _ _ _) (select_nodup (holes_nodup _ _ _) _)
      (by intro x;rw [mem_select];exact undo_minus)
  have : 0 < count (minus n g) (fun y => y=q) := count_pos.mpr ⟨q,w,rfl⟩
  have : count (minus n g) (fun y => y=q) ≤ 1 := singleton_le (holes_nodup _ _ _) _
  have := count_complement (plus n g) D
  have := count_complement (minus n g) (fun y => y=q)
  have s : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance e.ok (BandRepair.repaired_legal n hn)
  have t : total n u + (minus n u).length = total n (reference n) + (plus n u).length :=
    balance ok (BandRepair.repaired_legal n hn)
  refine ⟨u,⟨ok,?_⟩,a,b,by omega,by omega⟩
  intro x v
  exact e.support _ (List.mem_append.mpr ((List.mem_append.mp v).imp (fun w => a w) (fun w => b w)))

theorem slope (hn : 20 ≤ n) (e : Edit n g) (k : m ≤ (minus n g).length) :
    ∃ u, Edit n u ∧ plus n u ⊆ plus n g ∧ minus n u ⊆ minus n g ∧
      (minus n u).length = m ∧ total n g + m ≤ total n u + (minus n g).length := by
  generalize eq : (minus n g).length = h at *
  induction h generalizing g with
  | zero => exact ⟨g,e,fun _ u => u,fun _ u => u,by omega,by omega⟩
  | succ h ih =>
    by_cases finish : m = h+1
    · exact ⟨g,e,fun _ u => u,fun _ u => u,by omega,by omega⟩
    obtain ⟨v,u,a,b,j,l⟩ := peel hn e (by omega)
    obtain ⟨z,r,x,y,d,t⟩ := ih u (by omega) (by omega)
    exact ⟨z,r,fun _ w => a (x w),fun _ w => b (y w),d,by omega⟩

theorem profile (hn : 20 ≤ n) (e : Edit n g) :
    total n g ≤ total n (reference n) + ((minus n g).length - 6) := by
  obtain ⟨u,w,_,_,k,l⟩ := slope hn e (Nat.min_le_right 6 _)
  have small : (plus n u).length ≤ (minus n u).length := by
    apply Nat.le_of_not_gt
    intro bad
    have v : count (minus n u) (Neighbours n u (fun _ => True)) < count (requests n u) (fun _ => True) := by
      rw [count_true,Layer.all_requests w.ok w.support]
      exact Nat.lt_of_le_of_lt (count_le _ _) bad
    have z := (Split.eight hn w.ok v).1
    have := Nat.le_trans z (count_le _ _)
    omega
  have b : total n u + (minus n u).length = total n (reference n) + (plus n u).length :=
    balance w.ok (BandRepair.repaired_legal n hn)
  omega

theorem cut_profile (hn : 20 ≤ n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (Neighbours n f Q) +
      (count (minus n f) (Neighbours n f Q) - 6) := by
  let g := prune n f Q
  have i := pruned_interior hn ok Q
  have e : Edit (side n) (packed n g) := ⟨packed_legal hn i,packed_support hn i⟩
  have r := profile (by unfold side;omega) e
  have b : total (side n) (packed n g) + (minus (side n) (packed n g)).length =
      total (side n) (reference (side n)) + (plus (side n) (packed n g)).length :=
    balance e.ok (BandRepair.repaired_legal _ (by unfold side;omega))
  have a : (plus (side n) (packed n g)).length = count (requests n f) Q :=
    Layer.demand_length hn ok Q
  have sub : minus (side n) (packed n g) ⊆
      (select (minus n f) (Neighbours n f Q)).map (pack n) := by
    intro v hv
    obtain ⟨x,h,rfl⟩ := Ledge.remove_source hv
    exact List.mem_map.mpr ⟨x,mem_select.mpr (prune_minus.mp h),rfl⟩
  have h := (holes_nodup _ _ _).length_le_of_subset sub
  rw [List.length_map] at h
  change (minus (side n) (packed n g)).length ≤ count (minus n f) (Neighbours n f Q) at h
  omega

theorem critical (c : Canonical n f) (e : Edit n g)
    (k : (minus n g).length = (minus n f).length) :
    total n g ≤ total n (reference n)+1 ∧
      (total n g = total n (reference n)+1 ↔ Canonical n g) :=
  super_one c e k (Twin.two c.large e (by have := size c; have := Split.fifteen c;omega))

theorem switch_near (c : Canonical n f) :
    ∃ left x, Twin.First left n f x ∧ (if left then x.1 ≤ x.2+4 else x.2+4 ≤ x.1) ∧
      ∃ g q D, close x q ∧ Switch n g f q D := by
  obtain ⟨l,x,a,b,q,m,h,D,k,w⟩ := Twin.two_near c.large (g:=f) ⟨c.ok,c.support⟩
    (by have := size c; have := Split.fifteen c;omega)
  exact ⟨l,x,a,b,_,q,D,h,switch_of_pair c m w k⟩

theorem switch_iff : ¬RegularHall ↔ ∃ n g f q D, Switch n g f q D := by
  constructor
  · intro no
    obtain ⟨n,f,c⟩ := canonical_iff.mp no
    obtain ⟨_,_,_,_,g,q,D,_,s⟩ := switch_near c
    exact ⟨n,g,f,q,D,s⟩
  rintro ⟨_,_,_,_,_,s⟩
  exact s.failure

end GuardStrips.SquareHall.RigidCut.Cost
