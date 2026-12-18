import GuardStrips.CircuitTreeWidth

/-! # Reverse neighbourhoods beyond a breadth-first prefix

The holes outside the neighbourhood of a ball are exactly the labels
of requests beyond the next ball. Their reverse neighbourhood contains
those requests plus the part of the next frontier that points outwards.
Consequently the unused part of that frontier can be added to the
prefix without incurring *any* additional holes. -/
namespace GuardStrips.Hall.CircuitTree
open Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {r x : α}
variable (T : CircuitTree xs ys R r)

def outside (d : Nat) (y : β) := ¬ near xs R (T.ball d) y

def back (d : Nat) := near ys (fun y x => R x y) (T.outside d)

def rim (d : Nat) (x : α) := T.depth x = d+1 ∧ T.back d x

def saturated (d : Nat) (x : α) := ¬ T.back d x

theorem outside_iff (m : x ∈ xs) (n : x ≠ r) (d : Nat) :
    T.outside d (T.pay x) ↔ d+1 < T.depth x := by
  rw [outside,T.ball_iff m n d]
  unfold ball
  omega

theorem beyond (m : x ∈ xs) (d : Nat) (deep : d+1 < T.depth x) : T.back d x := by
  have n : x ≠ r := fun e => by rw [e,T.start] at deep; omega
  obtain ⟨my,u⟩ := T.route.pay x m n
  exact ⟨T.pay x,my,(T.outside_iff m n d).mpr deep,u⟩

theorem inside (m : x ∈ xs) (d : Nat) (h : T.ball d x) : T.saturated d x := by
  rintro ⟨y,_,out,e⟩
  exact out ⟨x,m,h,e⟩

theorem back_iff (m : x ∈ xs) (d : Nat) :
    T.back d x ↔ d+1 < T.depth x ∨ T.rim d x := by
  constructor
  · intro h
    have a : ¬ T.ball d x := fun u => T.inside m d u h
    unfold ball at a
    exact (Nat.lt_or_eq_of_le (show d+1 ≤ T.depth x by omega)).imp_right (fun e => ⟨e.symm,h⟩)
  exact fun h => h.elim (T.beyond m d) And.right

theorem reverse_frontier (d : Nat) :
    count xs (T.back d) = count ys (T.outside d) + count xs (T.rim d) := by
  have pay := T.ball_count d
  have split := count_complement ys (near xs R (T.ball d))
  have size := T.size
  have eq : count xs (T.ball (d+1)) + count ys (T.outside d) = xs.length := by
    unfold outside
    omega
  have n := count_complement xs (T.ball (d+1))
  rw [← count_split xs (T.ball (d+1)) (T.back d),count_select,count_select]
  have a : count xs (fun i => T.ball (d+1) i ∧ T.back d i) = count xs (T.rim d) := by
    apply count_congr
    intro i m
    rw [T.back_iff m d]
    exact ⟨fun ⟨u,v⟩ => v.resolve_left (Nat.not_lt.mpr u),
      fun h => ⟨Nat.le_of_eq h.1,.inr h⟩⟩
  have b : count xs (fun i => ¬ T.ball (d+1) i ∧ T.back d i) =
      count xs (fun i => ¬ T.ball (d+1) i) :=
    count_congr fun _ m => ⟨And.left,fun h => ⟨h,T.beyond m d (Nat.lt_of_not_le h)⟩⟩
  omega

theorem saturated_eq (d : Nat) {y : β} (m : y ∈ ys) :
    near xs R (T.saturated d) y ↔ near xs R (T.ball d) y := by
  constructor
  · rintro ⟨i,_,a,e⟩
    exact Classical.byContradiction (fun out => a ⟨y,m,out,e⟩)
  rintro ⟨i,u,v,e⟩
  exact ⟨i,u,T.inside u d v,e⟩

theorem saturated_count (d : Nat) :
    count xs (T.saturated d) + count xs (T.rim d) = count xs (T.ball (d+1)) := by
  have := T.reverse_frontier d
  have := T.ball_count d
  have := count_complement xs (T.back d)
  have := count_complement ys (near xs R (T.ball d))
  have := T.size
  unfold outside saturated at *
  omega

theorem rim_pos {d : Nat} (m : x ∈ xs) (deep : d+1 < T.depth x) :
    0 < count xs (T.rim d) := by
  have h := T.beyond m d deep
  obtain ⟨y,my,out,_⟩ := h
  have v := T.reverse (T.outside d) (count_pos.mpr ⟨y,my,out⟩)
  change count ys (T.outside d) + 1 ≤ count xs (T.back d) at v
  have := T.reverse_frontier d
  omega

end GuardStrips.Hall.CircuitTree

namespace GuardStrips.SquareHall.RigidCut.TreeBoard
open Rings Hall
variable {n : Nat} {f : Field} {p : Point} {R : Point → Point → Prop}

theorem saturated_loss (h : Frost.Safe n f R) (hn : 20 ≤ n)
    (T : CircuitTree (plus n f) (minus n f) R p) (d : Nat) :
    total n (prefixEdit n f R (T.saturated d)) + count (plus n f) (T.rim d) =
      total n (reference n) + 1 := by
  let g := prefixEdit n f R (T.saturated d)
  have a : (plus n g).length = count (plus n f) (T.saturated d) := by
    apply Nat.le_antisymm
    · apply (extras_nodup _ _ _).length_le_of_subset
      exact fun _ u => mem_select.mpr (prefix_plus.mp u)
    apply (select_nodup T.left _).length_le_of_subset
    exact fun _ u => prefix_plus.mpr (mem_select.mp u)
  have b : (minus n g).length = count (minus n f) (near (plus n f) R (T.ball d)) := by
    rw [← count_congr (p:=near (plus n f) R (T.saturated d))
      (fun _ m => T.saturated_eq d m)]
    apply Nat.le_antisymm
    · apply (holes_nodup _ _ _).length_le_of_subset
      exact fun _ u => mem_select.mpr (prefix_minus.mp u)
    apply (select_nodup T.right _).length_le_of_subset
    exact fun _ u => prefix_minus.mpr (mem_select.mp u)
  have eq : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance (prefix_legal h _) (BandRepair.repaired_legal n hn)
  have := T.saturated_count d
  have := T.ball_count d
  change total n g + _ = _
  omega

end GuardStrips.SquareHall.RigidCut.TreeBoard
