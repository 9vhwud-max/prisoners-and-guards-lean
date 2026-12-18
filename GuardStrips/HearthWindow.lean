import GuardStrips.HearthWalk
import GuardStrips.CornerNormal

/-! Read offsets -4 through 5 on successive horizontal rows of the
packed board. The test drops all neighbours invisible in this readout. -/
namespace GuardStrips.Hearth
open Rings SquareHall
set_option maxHeartbeats 1000000

def loc (t i : Nat) : Point :=
  (16+t+i,20+t)

def get (f : Field) (p : Point) := f p.1 p.2

def sample (f : Field) (t : Nat) : M :=
  let bits := (List.range 10).map fun i => decide (get f (loc t i) = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

theorem sample_bit (f t i) (hi : i<10) :
    (sample f t).val.testBit i = decide (get f (loc t i) = 1) := by
  change (BitVec.ofBoolListLE
    ((List.range 10).map fun k => decide (get f (loc t k) = 1))).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [hi]

theorem sample_le (f t i) (hi : i<10) :
    one (sample f t) i ≤ get f (loc t i) := by
  rw [one,sample_bit _ _ _ hi]
  by_cases h : get f (loc t i) = 1 <;> simp [h]

theorem sample_eq {N f} (ok : legal N f) (t i) (hi : i<10) (h : t+26<N) :
    one (sample f t) i = get f (loc t i) := by
  have bd : get f (loc t i) ≤ 1 := by
    simp [get,loc] <;> apply bit ok <;> omega
  rw [one,sample_bit _ _ _ hi]
  rcases (show get f (loc t i) = 0 ∨ get f (loc t i) = 1 by omega) with a|a <;> simp [a]

theorem window_le {N : Nat} (f : Field) (t i s j : Nat)
    (hi : i<10) (hs : s≤2) (hj : j≤2) (bd : t+28<N) :
    let p := loc (t+1) i
    pixel (sample f (t+s)) i s j ≤ window f N p.1 p.2 j s := by
  dsimp only
  unfold pixel
  split
  · rename_i h
    apply Nat.le_trans (sample_le f (t+s) _ (by omega))
    unfold get window pad
    rw [ite_eq_right (by simp only [loc]; omega)]
    apply Nat.le_of_eq
    simp only [loc]
    congr 1 <;> omega
  · omega

theorem from_board {N f} (ok : legal N f) (t : Nat) (bd : t+28<N) :
    fits (sample f t) (sample f (t+1)) (sample f (t+2)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  unfold rule
  split
  · rfl
  rename_i nz
  let p := loc (t+1) i.val
  have hi := i.isLt
  have bx : p.1<N ∧ p.2<N := by simp [p,loc] <;> omega
  have pop : f p.1 p.2 ≠ 0 := by
    rw [sample_eq ok _ _ hi (by omega)] at nz
    exact nz
  have c := (ok _ _ bx.1 bx.2).resolve_left pop
  have u (x : Nat) : span N x ≤ 3 := by unfold span; split <;> split <;> omega
  have m := Nat.mul_le_mul (u p.1) (u p.2)
  let w := window f N p.1 p.2
  let w' : Field := fun j s => pixel (sample f (t+s)) i.val s j
  have le (j s : Nat) (hj : j≤2) (hs : s≤2) : w' j s ≤ w j s :=
    window_le f t i.val s j hi hs hj bd
  have e : around w' ≤ around w := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
  have a : around w ≤ 4 := by unfold w; omega
  have b : w' 1 1 ≤ 1 := by
    unfold w' pixel one
    have aux (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide
    split
    · apply aux
    · omega
  apply decide_eq_true
  change (w' 0 0+w' 1 0+w' 2 0)+
    ((w' 0 1+w' 1 1+w' 2 1)+(w' 0 2+w' 1 2+w' 2 2)) ≤ 5
  unfold around at e a
  omega

end GuardStrips.Hearth
