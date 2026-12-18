import GuardStrips.SeamSwitchLaw
import GuardStrips.RigidBridge

/-! Simultaneous population conservation. Each new switch removes
two occupied neighbours on the horizontal axis of its centre and
inserts two on the vertical axis. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings
open Rigid (sum sum_add sum_step)
set_option maxHeartbeats 2000000

theorem indicator (n i : Nat) (P : Prop) [Decidable P] :
    sum n (fun x => if x=i ∧ P then 1 else 0) = if i<n ∧ P then 1 else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum_step,ih]; grind

theorem spike (n i : Nat) (hi : i<n) :
    sum n (fun x => if x=i then 1 else 0) = 1 := by
  simpa [hi] using indicator n i True

private def dot (i j x y : Nat) := if x=i ∧ y=j then 1 else 0

private theorem add_dot {n i j : Nat} (f : Field) (hi : i<n) (hj : j<n) :
    total n (fun x y => f x y + dot i j x y) = total n f + 1 := by
  change sum n (fun y => sum n (fun x => f x y + dot i j x y)) =
    sum n (fun y => sum n (fun x => f x y)) + 1
  simp only [dot, sum_add, indicator, hi, true_and,spike n j hj]

private theorem axis_bits {a x y : Nat} (h : Switch.flip (cx a) (cy a) x y) :
    Diagonal.corner false 0 (x-10*a) (y-10*a) = (if y=cy a then 1 else 0) := by
  unfold Switch.flip cx cy at h
  rcases h with ⟨u,v|v⟩|⟨u,v|v⟩
  · rw [show x-10*a=11 by omega,show y-10*a=15 by omega,ite_eq_right (by unfold cy; omega)]
    decide
  · rw [show x-10*a=11 by omega,show y-10*a=17 by omega,ite_eq_right (by unfold cy; omega)]
    decide
  · rw [show x-10*a=10 by omega,show y-10*a=16 by omega,ite_eq_left (show y=cy a from u)]
    decide
  · rw [show x-10*a=12 by omega,show y-10*a=16 by omega,ite_eq_left (show y=cy a from u)]
    decide

private theorem point {n a : Nat} (hn : 20*a+60 ≤ n) (x y : Nat) :
    board n (a+1) x y + dot (cx a-1) (cy a) x y + dot (cx a+1) (cy a) x y =
      board n a x y + dot (cx a) (cy a-1) x y + dot (cx a) (cy a+1) x y := by
  rw [board,insert]
  split
  · rename_i h
    have e := axis_bits h
    unfold Switch.flip at h
    rw [before hn (by omega) (by omega) (by omega) (by omega),e]
    unfold dot
    repeat' first | omega | split
  · rename_i h
    unfold Switch.flip cx cy at h
    unfold dot cx cy
    repeat' first | omega | split

theorem board_count (n m : Nat) (hn : 20*m+40 ≤ n) :
    total n (board n m) = total n (BandRepair.repaired n) := by
  induction m with
  | zero => rfl
  | succ a ih =>
    have eq := congrArg (total n) (funext fun x => funext fun y => point (n:=n) (a:=a) (by omega) x y)
    rw [add_dot _ (by unfold cx; omega) (by unfold cy; omega),
        add_dot _ (by unfold cx; omega) (by unfold cy; omega),
        add_dot _ (by unfold cx; omega) (by unfold cy; omega),
        add_dot _ (by unfold cx; omega) (by unfold cy; omega)] at eq
    exact (Nat.add_right_cancel (Nat.add_right_cancel eq)).trans (ih (by omega))

end GuardStrips.Arms.SeamSwitch
