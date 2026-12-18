import GuardStrips.FluxRibbon

/-! Exact mass and a bound on the number of failed blocks on the
four-ribbon witnesses. The failure bound needs no classification:
there are only four tests per five-layer block. -/
namespace GuardStrips.Band.Flux
open Rings

private def encode (a : M) : Nat :=
  (BitVec.ofBoolListLE ((List.range 9).map fun i => decide ((a.val.testBit i).toNat = 1))).toNat

private theorem code (t : Nat) : encode (word t) = (word t).val := by
  unfold word
  split
  · decide +kernel
  split <;> decide +kernel

private theorem depth_axis (q x : Nat) (h : x ≤ 15*q+10) (a : Bool) :
    depth q (if a then side q-1-x else x) = x := by
  unfold depth side
  split <;> omega

theorem trace_ribbons (q : Nat) (e s : Bool) (t : Nat) (ht : t ≤ 15*q+6) :
    trace (side q) (ribbons q) e s t = if t<5 then 0 else word t := by
  let a : M := if t<5 then 0 else word t
  have entries (i : Nat) (hi : i ∈ List.range 9) :
      view (side q) (ribbons q) e s t i = (a.val.testBit i).toNat := by
    have := List.mem_range.mp hi
    dsimp only [view,ribbons]
    rw [depth_axis q (t+(i-4)) (by omega),depth_axis q (t+(4-i)) (by omega)]
    rw [crop,show min (t+(i-4)) (t+(4-i))=t by omega]
    by_cases early : t<5
    · rw [ite_eq_right (by omega)]
      simp [a,early]
    · rw [ite_eq_left (by omega),tile,ite_eq_left (by omega),
        show min (t+(i-4)) (t+(4-i))=t by omega,
        show t+(i-4)+4-(t+(4-i))=i by omega]
      simp [a,early]
  have eq : ((List.range 9).map fun i => decide (view (side q) (ribbons q) e s t i = 1)) =
      ((List.range 9).map fun i => decide ((a.val.testBit i).toNat = 1)) := by
    apply List.map_congr_left
    intro i hi
    rw [entries i hi]
  have p : encode a = a.val := by
    unfold a
    split
    · decide +kernel
    · exact code t
  apply Fin.ext
  exact (congrArg (fun l : List Bool => (BitVec.ofBoolListLE l).toNat) eq).trans p

private theorem triple (t : Nat) : pop (word t) + pop (word (t+1)) + pop (word (t+2)) = 18 := by
  have r : t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 := by omega
  rcases r with h|h|h <;>
    simp only [word,show (t+1)%3=(t%3+1)%3 by omega,show (t+2)%3=(t%3+2)%3 by omega,h] <;>
    decide +kernel

private def points (u : Trace) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => pop (u j) + points u (j+1) k

private theorem convert (u : Trace) (j k : Nat) : tally u j k = points u j (5*k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [tally,ih,show 5*(k+1)=5*k+5 by omega,points,points,points,points,points,mass]
    simp only [Nat.add_assoc,Nat.reduceAdd]

private theorem count (q : Nat) (e s : Bool) (j k : Nat)
    (lo : 5 ≤ j) (hi : j+3*k ≤ 15*q+5) :
    points (trace (side q) (ribbons q) e s) j (3*k) = 18*k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega,points,points,points,
      ih _ (by omega) (by omega)]
    rw [show j+1+1=j+2 by omega,trace_ribbons q e s j (by omega),
      trace_ribbons q e s (j+1) (by omega),trace_ribbons q e s (j+2) (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    have := triple j
    omega

theorem blocks_side (q : Nat) : blocks (side q) = 3*q+1 := by unfold blocks side; omega

theorem tally_ribbons (q : Nat) (e s : Bool) :
    tally (trace (side q) (ribbons q) e s) 0 (blocks (side q)) = 90*q := by
  rw [blocks_side,tally,convert,show 5 * (3*q)=3*(5*q) by omega,
    count q e s _ _ (by omega) (by omega)]
  have h : mass 0 0 0 0 0 = 0 := by decide +kernel
  rw [trace_ribbons q e s 0 (by omega),trace_ribbons q e s (0+1) (by omega),
    trace_ribbons q e s (0+2) (by omega),trace_ribbons q e s (0+3) (by omega),
    trace_ribbons q e s (0+4) (by omega)]
  simp only [Nat.reduceAdd,Nat.reduceLT,ite_true,h]
  omega

theorem seam_ribbons (q : Nat) : seams (side q) (ribbons q) = 360*q := by
  simp only [seams,four,tally_ribbons]
  omega

private theorem faults_count (u : Trace) (j k : Nat) : faults u j k ≤ k := by
  induction k generalizing j with
  | zero => simp [faults]
  | succ k ih =>
    have := ih (j+5)
    rw [faults]
    split <;> omega

theorem breaks_count (n : Nat) (f : Field) : breaks n f ≤ 4*blocks n := by
  have c (e s : Bool) := faults_count (trace n f e s) 0 (blocks n)
  have := c false false
  have := c true false
  have := c false true
  have := c true true
  simp only [breaks,four]
  omega

end GuardStrips.Band.Flux
