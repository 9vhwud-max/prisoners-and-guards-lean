import GuardStrips.EdgeSwitchLaw
import GuardStrips.ArmShell

/-! The two exchanged pairs preserve population, the four corner
traces and the free centre. Hence the straight-arm population is
preserved exactly, even though the endpoints differ. -/
namespace GuardStrips.Arms.EdgeSwitch
open Rings Band
set_option maxHeartbeats 2000000

private def dot (i j x y : Nat) := if x=i ∧ y=j then 1 else 0

private theorem single (n i : Nat) (P : Prop) [Decidable P] :
    ((List.range n).map fun x => if x=i ∧ P then 1 else 0).sum =
      if i<n ∧ P then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,ih]
    grind

private theorem one {n i j : Nat} (hi : i<n) (hj : j<n) :
    total n (dot i j) = 1 := by
  simpa [total,dot,single,hi,hj] using single n j True

private theorem add (n : Nat) (f g : Field) :
    total n (fun x y => f x y + g x y) = total n f + total n g := by
  have plus (l : List Nat) (a b : Nat → Nat) :
      (l.map fun i => a i + b i).sum = (l.map a).sum + (l.map b).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  simp only [total,plus]

private theorem point {n a : Nat} (hn : 20*a+40 ≤ n) (x y : Nat) :
    board n (a+1) x y + dot (cx a) (cy a-1) x y + dot (cx a) (cy a+1) x y =
    board n a x y + dot (cx a-1) (cy a) x y + dot (cx a+1) (cy a) x y := by
  rw [board,insert]
  by_cases h : Switch.flip (cx a) (cy a) x y
  · rw [ite_eq_left h]
    unfold Switch.flip at h
    rw [stripe_box hn (by omega) (by omega) (by omega) (by omega)]
    unfold dot cx cy Diagonal.stripe
    unfold cx cy at h
    repeat' first | omega | split
  · rw [ite_eq_right h]
    unfold Switch.flip cx cy at h
    unfold dot cx cy
    repeat' first | omega | split

theorem board_count (n m : Nat) (hn : 20*m+20 ≤ n) :
    total n (board n m) = total n (BandRepair.repaired n) := by
  induction m with
  | zero => rfl
  | succ a ih =>
    have eq := congrArg (total n) (funext fun x => funext fun y => point (n:=n) (a:=a) (by omega) x y)
    simp only [add] at eq
    rw [one (by unfold cx; omega) (by unfold cy; omega),
        one (by unfold cx; omega) (by unfold cy; omega),
        one (by unfold cx; omega) (by unfold cy; omega),
        one (by unfold cx; omega) (by unfold cy; omega)] at eq
    exact (Nat.add_right_cancel (Nat.add_right_cancel eq)).trans (ih (by omega))

theorem same_trace (n m : Nat) (hn : 20*m+20 ≤ n) (e s : Bool) :
    trace n (board n m) e s = trace n (BandRepair.repaired n) e s := by
  funext j
  have eq : (List.range 9).map (fun i => decide (Band.view n (board n m) e s j i = 1)) =
      (List.range 9).map (fun i => decide (Band.view n (BandRepair.repaired n) e s j i = 1)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have val : Band.view n (board n m) e s j i = Band.view n (BandRepair.repaired n) e s j i := by
      unfold Band.view
      apply unchanged
      intro b hb
      unfold Switch.flip cx cy
      cases e <;> cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [val]
  apply Fin.ext
  exact congrArg (fun l => (BitVec.ofBoolListLE l).toNat) eq

theorem same_core (n m : Nat) (hn : 20*m+20 ≤ n) :
    core n (board n m) = core n (BandRepair.repaired n) := by
  let t := 5*blocks n
  let l := List.range (n-2*t)
  change (l.map fun j => (l.map fun i => board n m (t+i) (t+j)).sum).sum =
         (l.map fun j => (l.map fun i => BandRepair.repaired n (t+i) (t+j)).sum).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  apply unchanged
  intro b hb
  unfold Switch.flip cy t blocks
  omega

theorem same_arms (n m : Nat) (hn : 20*m+20 ≤ n) :
    amount n (actual n (board n m)) = amount n (actual n (BandRepair.repaired n)) := by
  have h := board_count n m hn
  rw [partition n (by omega) _ (board_legal n m hn),
      partition n (by omega) _ (BandRepair.repaired_legal n (by omega)),same_core n m hn] at h
  simp only [seams,four,same_trace n m hn] at h
  omega

end GuardStrips.Arms.EdgeSwitch
