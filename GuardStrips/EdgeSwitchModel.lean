import GuardStrips.SwitchModel

/-!
A row of population-preserving switches which *straddles* the rim.
The centre on the a-th ten-layer frame has diagonal offset 8.
Two edited cells have offset 7, the other two offset 9. Thus the
four-cell endpoint test detects this deformation even though the
nine-bit diagonal words themselves never change.
-/
namespace GuardStrips.Arms.EdgeSwitch
open Rings
set_option maxHeartbeats 2000000

def cx (a : Nat) := 10*a+14
def cy (a : Nat) := 10*a+6

local instance flipDec (x y i j : Nat) : Decidable (Switch.flip x y i j) := by
  unfold Switch.flip; infer_instance

def insert (a : Nat) (f : Field) : Field := fun x y =>
  if Switch.flip (cx a) (cy a) x y then 1 - f x y else f x y

def board (n : Nat) : Nat → Field
  | 0 => BandRepair.repaired n
  | a+1 => insert a (board n a)

variable {i j n m a : Nat}

theorem unchanged (absent : ∀ b, b < m → ¬Switch.flip (cx b) (cy b) i j) :
    board n m i j = BandRepair.repaired n i j := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [board,insert,ite_eq_right (absent k (by omega))]
    exact ih (fun b hb => absent b (by omega))

/-- The finite near-corner part is crucial: the box of the switch
extends three positions inside the diagonal band. On these coordinates
the corner masks happen to agree with the straight stripe. -/
private theorem short_corner (c : Bool) (xi : 11≤i) (ix : i≤13) (yj : 3≤j) (jy : j≤9) :
    Diagonal.corner c 0 i j = Diagonal.stripe j i := by
  have check : (List.range 3).all (fun u => (List.range 7).all fun v =>
    decide (Diagonal.corner true 0 (11+u) (3+v) = Diagonal.stripe (3+v) (11+u) ∧
      Diagonal.corner false 0 (11+u) (3+v) = Diagonal.stripe (3+v) (11+u))) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  specialize check (i-11) (by omega) (j-3) (by omega)
  rw [Nat.add_sub_of_le xi,Nat.add_sub_of_le yj] at check
  cases c
  · exact check.2
  · exact check.1

private theorem frame (cut : Bool) (hn : 20*a+40 ≤ n)
    (xi : cx a ≤ i+3) (ix : i ≤ cx a+3) (yj : cy a ≤ j+3) (jy : j ≤ cy a+3) :
    Diagonal.paint cut n i j = Diagonal.stripe j i := by
  unfold cx at xi ix
  unfold cy at yj jy
  induction a generalizing cut n i j with
  | zero =>
    rw [Diagonal.paint,ite_eq_right (by omega),ite_eq_right (by unfold Diagonal.inside; omega),
      Diagonal.ring,ite_eq_left (by omega)]
    by_cases e : i < 14
    · simpa [Diagonal.arm,e] using short_corner (i:=i) (j:=j) cut (by omega) (by omega)
        (by omega) (by omega)
    simp [Diagonal.arm,e,show ¬n-1-i<14 by omega]
  | succ a ih =>
    rw [Diagonal.paint,ite_eq_right (by omega),ite_eq_left (by unfold Diagonal.inside; omega)]
    rw [ih false (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact Witness.stripe_eq (by omega) (by omega)

theorem stripe_box (hn : 20*a+40 ≤ n)
    (xi : cx a ≤ i+3) (ix : i ≤ cx a+3) (yj : cy a ≤ j+3) (jy : j ≤ cy a+3) :
    board n a i j = Diagonal.stripe j i := by
  have q := frame true hn xi ix yj jy
  unfold cx at xi ix
  unfold cy at yj jy
  rw [unchanged (by intro b hb; unfold Switch.flip cx cy; omega),
    BandRepair.repaired,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),
    Corner.improved,ite_eq_right (by omega),ite_eq_right (by omega),q]

theorem flipped (hn : 20*m+20 ≤ n) (ha : a < m) (h : Switch.flip (cx a) (cy a) i j) :
    board n m i j = 1 - Diagonal.stripe j i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [board,insert]
    by_cases e : a=m
    · subst m
      rw [ite_eq_left h]
      unfold Switch.flip at h
      rw [stripe_box (by omega) (by omega) (by omega) (by omega) (by omega)]
    · rw [ite_eq_right (by unfold Switch.flip cx cy at h ⊢; omega)]
      exact ih (by omega) (by omega)

end GuardStrips.Arms.EdgeSwitch
