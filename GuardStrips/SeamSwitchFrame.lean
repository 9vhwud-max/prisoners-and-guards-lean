import GuardStrips.SeamSwitchModel

/-! A closed local description of the initial pairs of blocks at
the northwest diagonal. The second half of the region crosses a
ten-layer recursion cut, but the corner phases agree there. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings.Diagonal
set_option maxHeartbeats 3000000

private theorem near (n i j : Nat) (c : Bool) (hn : 40 ≤ n) (hi : i ≤ 23) (hj : j ≤ 23)
    (lt : i<10 ∨ j<10) (safe : c=false ∨ 5 ≤ j) :
    paint c n i j = corner false 0 i j := by
  rw [paint,ite_eq_right (by omega),ite_eq_right (by unfold inside; omega)]
  have plain : corner c 0 i j = corner false 0 i j := by
    unfold corner
    simp only [Bool.false_eq_true,false_and,ite_false]
    rw [ite_eq_right (by grind)]
  by_cases top : j < 10
  · rw [ring,ite_eq_left (by omega)]
    by_cases left : i < 14
    · simpa [arm,left] using plain
    simp [arm,left,show ¬n-1-i<14 by omega,corner,show ¬i≤j+4 by omega,
      Nat.min_eq_right (show j ≤ i by omega),Nat.max_eq_left (show j ≤ i by omega)]
  rw [ring,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega)]
  by_cases up : j<14
  · simpa [arm,up,show ¬n-1-j<14 by omega] using plain
  have r := (Witness.reflect (n:=n) (x:=j) (t:=i) (by omega)).1
  simpa [arm,up,show ¬n-1-j<14 by omega,corner,show ¬j≤i+4 by omega,
    Nat.min_eq_left (show i ≤ j by omega),Nat.max_eq_right (show i ≤ j by omega),Witness.shift] using r

private theorem ten {i j : Nat} (hi : 10 ≤ i) (hj : 10 ≤ j) :
    corner false 0 (i-10) (j-10) = corner false 0 i j := by
  unfold corner
  simp only [Bool.false_eq_true,false_and,ite_false,Nat.add_zero]
  have a : min (i-10) (j-10) % 10 = min i j % 10 := by omega
  rw [a,show 4+(i-10)-(j-10)=4+i-j by omega]
  split <;> split
  · rfl
  · omega
  · omega
  · exact Witness.stripe_eq (by omega) (by omega)

private theorem local_formula (n a i j : Nat) (c : Bool) (hn : 20*a+60 ≤ n)
    (hi : 10*a+5 ≤ i) (hj : 10*a+5 ≤ j) (iu : i ≤ 10*a+23) (ju : j ≤ 10*a+23)
    (small : i < 10*a+20 ∨ j < 10*a+20) :
    paint c n i j = corner false 0 (i-10*a) (j-10*a) := by
  induction a generalizing c n i j with
  | zero =>
    rw [Nat.mul_zero,Nat.sub_zero,Nat.sub_zero]
    by_cases outside : i < 10 ∨ j < 10
    · exact near n i j c (by omega) (by omega) (by omega) outside (by omega)
    rw [paint,ite_eq_right (by omega),ite_eq_left (by unfold inside; omega)]
    rw [near _ _ _ false (by omega) (by omega) (by omega) (by omega) (.inl rfl)]
    exact ten (by omega) (by omega)
  | succ a ih =>
    rw [paint,ite_eq_right (by omega),ite_eq_left (by unfold inside; omega)]
    rw [ih _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [show i-10-10*a = i-10*(a+1) by omega,show j-10-10*a=j-10*(a+1) by omega]

open Rings in
theorem nw (n a i j : Nat) (hn : 20*a+60 ≤ n) (hi : 10*a+5 ≤ i) (hj : 10*a+5 ≤ j)
    (iu : i ≤ 10*a+23) (ju : j ≤ 10*a+23) (small : i < 10*a+20 ∨ j < 10*a+20) :
    BandRepair.repaired n i j = Diagonal.corner false 0 (i-10*a) (j-10*a) := by
  rw [BandRepair.repaired,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),
    Corner.improved,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact local_formula n a i j true hn hi hj iu ju small

end GuardStrips.Arms.SeamSwitch
