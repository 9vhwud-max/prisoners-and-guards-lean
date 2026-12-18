import GuardStrips.CircuitTreeReverse
import GuardStrips.CircuitBlock

/-! # Marked roots and clashes across several periods

The strict four-request theorem forces the first two generations
together to contain at least five requests, even if some later
frontiers have width only one. Two independently rooted trees give
a stronger bound: their balls cannot meet before the sum of the
radii reaches three times the number of translated periods. -/
namespace GuardStrips.SquareHall.RigidCut.TreeBoard
open Rings Hall Wing Layer.Wall
set_option maxHeartbeats 1500000

variable {n t d i j : Nat} {f : Field} {p q : Point}
variable (c : Canonical n f) (T : CircuitTree (plus n f) (minus n f) (Active n f) p)

include c

theorem marked_width (mark : Bridge.marked n p)
    (small : count (plus n f) (T.ball d) ≤ 4) :
    2 ≤ count (plus n f) (fun z => T.depth z = d+1) := by
  have mp : p ∈ requests n f := c.regular_all.symm ▸ T.root
  have a : T.ball d p := by unfold CircuitTree.ball;rw [T.start];omega
  have v := CircuitBlock.strict_four c.large c.ok mp a mark (by rw [c.regular_all];exact small)
  unfold Neighbours at v
  rw [c.regular_all] at v
  have := T.frontier d
  omega

theorem marked_loss (mark : Bridge.marked n p)
    (small : count (plus n f) (T.ball d) ≤ 4) :
    total n (prefixEdit n f (Active n f) (T.ball d)) < total n (reference n) := by
  have := marked_width c T mark small
  have := prefix_loss (Frost.active_safe c.large c.ok) c.large T d
  omega

theorem marked_two (mark : Bridge.marked n p) :
    3 ≤ count (plus n f) (T.ball 1) ∧ 5 ≤ count (plus n f) (T.ball 2) := by
  have grow (d : Nat) :
      min 5 (count (plus n f) (T.ball d) + 2) ≤ count (plus n f) (T.ball (d+1)) := by
    have := (T.ball_count d).trans (T.frontier d)
    by_cases u : count (plus n f) (T.ball d) ≤ 4
    · have := marked_width c T mark u
      omega
    omega
  have pos : 0 < count (plus n f) (T.ball 0) :=
    count_pos.mpr ⟨p,T.root,by unfold CircuitTree.ball;rw [T.start];omega⟩
  have a := grow 0
  have b := grow 1
  rw [show 0+1=1 by rfl] at a
  rw [show 1+1=2 by rfl] at b
  omega

theorem marked_tie (mark : Bridge.marked n p) (mq : q ∈ plus n f)
    (clash : close q (p.1+10*t,p.2+10*t)) (few : count (plus n f) (T.ball (3*t)) < 6*t+1) :
    ∃ d < 3*t, 2 ≤ d ∧ 5 ≤ count (plus n f) (T.ball d) ∧
      count (plus n f) (T.ball d) ≤ 2*d+1 ∧
      count (plus n f) (fun z => T.depth z = d+1) = 1 ∧
      total n (prefixEdit n f (Active n f) (T.ball d)) = total n (reference n) := by
  obtain ⟨k,h,w,e,_,_,_,v⟩ := (clash_or_tie c T mq clash).resolve_left (Nat.not_le.mpr few)
  have lower : 5 ≤ count (plus n f) (T.ball k) := by
    by_cases u : count (plus n f) (T.ball k) ≤ 4
    · have := marked_width c T mark u
      omega
    omega
  exact ⟨k,h,by omega,lower,w,e,v⟩

theorem marked_population (mark : Bridge.marked n p) (mq : q ∈ plus n f)
    (lo : 2 ≤ d) (hi : d ≤ T.depth q) :
    d+3 ≤ count (plus n f) (T.ball d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases a : d = 2
    · subst d
      exact (marked_two c T mark).2
    obtain ⟨k,rfl⟩ : ∃ k, d=k+1 := ⟨d-1,by omega⟩
    have := ih k (by omega) (by omega) (by omega)
    have more : 0 < count (plus n f) (fun x => T.depth x=k+1) := count_pos.mpr (T.level mq hi)
    have := (T.ball_count k).trans (T.frontier k)
    omega

/-- The two trees may use unrelated matchings. -/
theorem disjoint_balls (U : CircuitTree (plus n f) (minus n f) (Active n f) q)
    (clash : close q (p.1+10*t,p.2+10*t)) (apart : i+j < 3*t) :
    count (plus n f) (T.ball i) + count (plus n f) (U.ball j) ≤ (plus n f).length := by
  have h : count (plus n f) (U.ball j) ≤ count (plus n f) (fun x => ¬ T.ball i x) := by
    apply count_mono
    intro x mx uj ti
    have w := (root_walk T mx).concat (root_walk U mx).flip
    have := w.six_per_period c.support T.root U.root clash
    unfold CircuitTree.ball at uj ti
    omega
  have := count_complement (plus n f) (T.ball i)
  omega

include T

theorem marked_clash (mark : Bridge.marked n p) (mq : q ∈ plus n f)
    (clash : close q (p.1+10*t,p.2+10*t)) (pos : 0 < t) :
    3*t+3 ≤ (plus n f).length :=
  Nat.le_trans (marked_population c T mark mq (by omega) (clash_depth T c.support mq clash).1)
    (count_le _ _)

theorem both_marked (mark : Bridge.marked n p) (mq : q ∈ plus n f)
    (marked : Bridge.marked n q) (clash : close q (p.1+10*t,p.2+10*t)) (far : 2 ≤ t) :
    3*t+5 ≤ (plus n f).length := by
  obtain ⟨U⟩ := c.active_tree mq
  have := (clash_depth T c.support mq clash).1
  have := marked_population (d:=3*t-3) c T mark mq (by omega) (by omega)
  have := (marked_two c U marked).2
  have := disjoint_balls (i:=3*t-3) (j:=2) c T U clash (by omega)
  omega

end GuardStrips.SquareHall.RigidCut.TreeBoard
