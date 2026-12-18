import GuardStrips.EdgeSwitchModel

/-! Verify only the 25 centres within radius two of a new switch.
They all reduce to one finite reference switch on a pure stripe. -/
namespace GuardStrips.Arms.EdgeSwitch
open Rings
set_option maxHeartbeats 2000000

private def ref : Field := insert 0 (fun x y => Diagonal.stripe y x)

private theorem checked (x y : Nat) (lx : 12 ≤ x) (hx : x ≤ 16) (ly : 4 ≤ y) (hy : y ≤ 8) :
    test 8 (window ref 30 x y) := by
  have h : (List.range 5).all (fun u => (List.range 5).all fun v =>
    decide (test 8 (window ref 30 (12+u) (4+v)))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  specialize h (x-12) (by omega) (y-4) (by omega)
  rwa [Nat.add_sub_of_le lx,Nat.add_sub_of_le ly] at h

private theorem translate {n a i j : Nat} (hn : 20*a+40 ≤ n)
    (xi : cx a ≤ i+3) (ix : i ≤ cx a+3) (yj : cy a ≤ j+3) (jy : j ≤ cy a+3) :
    board n (a+1) i j = ref (i-10*a) (j-10*a) := by
  rw [board,insert, stripe_box hn xi ix yj jy,ref,insert]
  unfold cx at xi ix
  unfold cy at yj jy
  have e : Switch.flip (cx a) (cy a) i j ↔ Switch.flip (cx 0) (cy 0) (i-10*a) (j-10*a) := by
    unfold Switch.flip cx cy
    omega
  have r : Diagonal.stripe j i = Diagonal.stripe (j-10*a) (i-10*a) :=
    Witness.stripe_eq (by omega) (by omega)
  rw [r]
  split <;> split <;> first | rfl | grind

theorem board_legal (n m : Nat) (hn : 20*m+20 ≤ n) : legal n (board n m) := by
  induction m with
  | zero => exact BandRepair.repaired_legal n (by omega)
  | succ a ih =>
    intro x y hx hy
    have centre (f : Field) : window f n x y 1 1 = f x y := by
      unfold window pad
      rw [ite_eq_right (by omega)]
      rfl
    suffices goal : test (degree true n x y) (window (board n (a+1)) n x y) by
      unfold test at goal
      rw [centre] at goal
      exact goal
    by_cases near : cx a ≤ x+2 ∧ x ≤ cx a+2 ∧ cy a ≤ y+2 ∧ y ≤ cy a+2
    · unfold cx cy at near
      refine test_transfer ?_ ?_ (checked (x-10*a) (y-10*a) (by omega) (by omega) (by omega) (by omega))
      · simp [degree,span,show x≠0 by omega,show y≠0 by omega,show x+1<n by omega,show y+1<n by omega]
      intro i j hi hj
      unfold window pad
      rw [ite_eq_right (by omega),ite_eq_right (by omega),
        translate (by omega) (by unfold cx; omega) (by unfold cx; omega)
          (by unfold cy; omega) (by unfold cy; omega)]
      congr 1 <;> omega
    have old : test (degree true n x y) (window (board n a) n x y) := by
      unfold test
      rw [centre]
      exact ih (by omega) x y hx hy
    refine test_transfer rfl ?_ old
    intro i j hi hj
    unfold window pad
    split
    · rfl
    rw [board,insert,ite_eq_right (by unfold Switch.flip; omega)]

end GuardStrips.Arms.EdgeSwitch
