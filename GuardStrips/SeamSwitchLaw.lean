import GuardStrips.SeamSwitchFrame

/-! Local occupancy and legality at the seam. Unlike a bulk switch,
part of the radius-three neighbourhood uses the actual diagonal word.
We verify a single finite corner, not an unbounded sequence of boards. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def switched := insert 0 (Diagonal.corner false 0)

private theorem near_ok {x y : Nat} (lx : 9 ≤ x) (hx : x ≤ 13) (ly : 14 ≤ y) (hy : y ≤ 18) :
    test 8 (window switched 30 x y) := by
  have h : (List.range 5).all (fun u => (List.range 5).all fun v =>
    decide (test 8 (window switched 30 (9+u) (14+v)))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  specialize h (x-9) (by omega) (y-14) (by omega)
  rwa [Nat.add_sub_of_le lx,Nat.add_sub_of_le ly] at h

theorem before {n a i j : Nat} (hn : 20*a+60 ≤ n)
    (xi : cx a ≤ i+3) (ix : i ≤ cx a+3) (yj : cy a ≤ j+3) (jy : j ≤ cy a+3) :
    board n a i j = Diagonal.corner false 0 (i-10*a) (j-10*a) := by
  unfold cx at xi ix
  unfold cy at yj jy
  rw [unchanged (by intro b hb; unfold Switch.flip cx cy; omega)]
  exact nw n a i j hn (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem after {n a i j : Nat} (hn : 20*a+60 ≤ n)
    (xi : cx a ≤ i+3) (ix : i ≤ cx a+3) (yj : cy a ≤ j+3) (jy : j ≤ cy a+3) :
    board n (a+1) i j = switched (i-10*a) (j-10*a) := by
  rw [board,insert,before hn xi ix yj jy,switched,insert]
  unfold cx at xi ix
  unfold cy at yj jy
  have e : Switch.flip (cx a) (cy a) i j ↔ Switch.flip (cx 0) (cy 0) (i-10*a) (j-10*a) := by
    unfold Switch.flip cx cy
    omega
  split <;> split <;> first | rfl | grind

theorem board_legal (n m : Nat) (hn : 20*m+40 ≤ n) : legal n (board n m) := by
  induction m with
  | zero => exact BandRepair.repaired_legal n (by omega)
  | succ a ih =>
    intro x y hx hy
    have eq (f : Field) : test (degree true n x y) (window f n x y) ↔
        f x y = 0 ∨ (f x y = 1 ∧ 2 * around (window f n x y) ≤ span n x * span n y - 1) := by
      have c : window f n x y 1 1 = f x y := by
        unfold window pad
        rw [ite_eq_right (by omega)]
        rfl
      rw [test,c]; rfl
    apply (eq _).mp
    by_cases near : cx a ≤ x+2 ∧ x ≤ cx a+2 ∧ cy a ≤ y+2 ∧ y ≤ cy a+2
    · unfold cx cy at near
      have q := near_ok (x:=x-10*a) (y:=y-10*a) (by omega) (by omega) (by omega) (by omega)
      refine test_transfer ?_ ?_ q
      · simp [degree,span,show x≠0 by omega,show y≠0 by omega,show x+1<n by omega,show y+1<n by omega]
      intro i j hi hj
      unfold window pad
      rw [ite_eq_right (by omega),ite_eq_right (by omega),
        after (by omega) (by unfold cx; omega) (by unfold cx; omega)
          (by unfold cy; omega) (by unfold cy; omega)]
      congr 1 <;> omega
    refine test_transfer rfl ?_ ((eq (board n a)).mpr (ih (by omega) x y hx hy))
    intro i j hi hj
    unfold window pad
    split
    · rfl
    rw [board,insert,ite_eq_right (by unfold Switch.flip; omega)]

end GuardStrips.Arms.SeamSwitch
