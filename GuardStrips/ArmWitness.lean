import GuardStrips.ArmPaint
import GuardStrips.ArmBasic

/-! The repaired diagonal witness has zero discrepancy on every straight
arm. The proof follows the actual recursive cell function and both outer
corner modifications. In particular no assumption on seed behaviour is
left for an external verifier. -/
namespace GuardStrips.Arms
open Rings Band Diagonal BandRepair Corner
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Witness

private def patch (i t : Nat) :=
  if i = 6 ∧ t = 0 then 1 else if i = 5 ∧ t = 1 then 0 else corner true 0 i t

private theorem local_stripe {i t : Nat} (hx : t+5 ≤ i) :
    patch i t = stripe t i := by
  unfold patch
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    rfl
  split
  · omega
  unfold corner
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
      Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),Nat.add_zero]

theorem aligned {n t x : Nat} (hn : 20 ≤ n) (ht : t < 5*blocks n)
    (hx : t+5 ≤ x) (hr : x+t+5 < n) :
    Agrees (repaired n) false n t x := by
  have h := painted n true ht hx hr
  have hw : t+10 < n := by omega
  have other (odd : n%2≠0) : patch (n-1-x) t = stripe t x := by
    have r := (reflect (n := n) (t := t) (x := x) (by omega)).2
    rw [local_stripe (by omega), r]
    simp [shift, odd]
  have free {i j : Nat} (low : 5 ≤ j) (high : j+5 < n) :
      repaired n i j = Diagonal.paint true n i j := by
    rw [repaired,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_right (by omega),improved,
        ite_eq_right (by omega),ite_eq_right (by omega)]
  refine ⟨?_,?_,fun _ => ?_⟩
  · rw [free (by omega) (by omega),h.1]
  · rw [free (by omega) (by omega),h.2.1]
  have deep : 9 ≤ n-1-t := by omega
  have ax : n-1-(n-1-x) = x := by omega
  have at' : n-1-(n-1-t) = t := by omega
  by_cases near : x<9 ∧ t<4
  · constructor
    · rw [repaired,ite_eq_left near]
      exact local_stripe hx
    · rw [repaired,ite_eq_right (by omega),ax,at',ite_eq_left near]
      exact local_stripe hx
  by_cases near' : n%2 ≠ 0 ∧ n-1-x<9 ∧ t<4
  · constructor
    · rw [repaired,ite_eq_right near,ite_eq_right (by omega),ite_eq_left near']
      exact other near'.1
    · rw [repaired,ite_eq_right (by omega),ax,at',ite_eq_right near,
          ite_eq_right (by omega),ite_eq_left near']
      exact other near'.1
  have p := h.2.2 (by unfold Far; omega)
  constructor
  · rw [repaired,ite_eq_right near,ite_eq_right (by omega),ite_eq_right near',
        ite_eq_right (by omega),improved,ite_eq_right (by omega),ite_eq_right (by omega),p.1]
  · rw [repaired,ite_eq_right (by omega),ax,at',ite_eq_right near,ite_eq_right (by omega),
        ite_eq_right near',improved,ite_eq_right (by omega),ite_eq_right (by omega),p.2]

/-- The same phase works at every depth, in absolute coordinates. -/
def plan (n : Nat) : Plan := fun _ high _ => if high then shift n else 0

theorem matches_plan (n : Nat) (hn : 20 ≤ n) (v h : Bool) (t x : Nat)
    (ht : t < 5*blocks n) (hx : t+5 ≤ x) (hr : x+t+5 < n) :
    actual n (repaired n) v h t x = target (plan n) v h t x := by
  have u := aligned hn ht hx hr
  have w := aligned hn ht (by omega : t+5 ≤ n-1-x) (by omega)
  have w1 := w.2.1
  have w2 := (w.2.2 (.inl rfl)).2
  rw [show n-1-(n-1-x) = x by omega] at w1 w2
  have r := reflect (n := n) (t := t) (x := x) (by omega)
  cases v <;> cases h
  · exact (u.2.2 (.inl rfl)).1
  · exact w2.trans r.2
  · exact w1.trans r.1
  · exact u.1

end Witness

theorem repaired_distance (n : Nat) (hn : 20 ≤ n) :
    distance n (repaired n) (Witness.plan n) = 0 :=
  distance_zero n _ _ (Witness.matches_plan n hn)

theorem repaired_straight (n : Nat) (hn : 20 ≤ n) :
    straight n (repaired n) :=
  ⟨_,repaired_distance n hn⟩

theorem straight_lower (n : Nat) (hn : 20 ≤ n) :
    ∃ f, legal n f ∧ straight n f ∧ 3*n^2+n ≤ 5*total n f+34 := by
  refine ⟨_,repaired_legal n hn,repaired_straight n hn,?_⟩
  rw [count_preserved n hn]
  exact improved_lower n hn

end GuardStrips.Arms
