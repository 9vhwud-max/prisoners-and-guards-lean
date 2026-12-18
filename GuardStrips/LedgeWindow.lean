import GuardStrips.LedgeWalk
import GuardStrips.CornerNormal

/-! Read each side in increasing order of the shallower coordinate.
The first ten layers are left untouched by the corner packing. -/
namespace GuardStrips.Ledge
open Rings SquareHall
open Band (M)
set_option maxHeartbeats 1000000

def loc (v : Bool) (t i : Nat) : Point :=
  if v then (10+t,10+t+2+i) else (10+t+2+i,10+t)

def get (f : Field) (p : Point) := f p.1 p.2

def sample (v : Bool) (f : Field) (t : Nat) : M :=
  let bits := (List.range 9).map fun i => decide (get f (loc v t i) = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

theorem sample_bit (v f t i) (hi : i<9) :
    (sample v f t).val.testBit i = decide (get f (loc v t i) = 1) := by
  change (BitVec.ofBoolListLE
    ((List.range 9).map fun k => decide (get f (loc v t k) = 1))).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [hi]

theorem sample_le (v f t i) (hi : i<9) :
    one (sample v f t) i ≤ get f (loc v t i) := by
  rw [one,sample_bit _ _ _ _ hi]
  by_cases h : get f (loc v t i) = 1 <;> simp [h]

theorem sample_eq {N f} (ok : legal N f) (v t i) (hi : i<9) (h : t+20<N) :
    one (sample v f t) i = get f (loc v t i) := by
  have bd : get f (loc v t i) ≤ 1 := by
    cases v <;> simp [get,loc] <;> apply bit ok <;> omega
  rw [one,sample_bit _ _ _ _ hi]
  rcases (show get f (loc v t i) = 0 ∨ get f (loc v t i) = 1 by omega) with a|a <;> simp [a]

def rot (v : Bool) (w : Field) : Field := fun j s => if v then w s j else w j s

theorem rot_around (v : Bool) (w : Field) : around (rot v w) = around w := by
  cases v <;> simp [around,rot] <;> omega

theorem window_le {N : Nat} (v : Bool) (f : Field) (t i s j : Nat)
    (hi : i<9) (hs : s≤2) (hj : j≤2) (bd : t+22<N) :
    let p := loc v (t+1) i
    pixel (sample v f (t+s)) i s j ≤ rot v (window f N p.1 p.2) j s := by
  dsimp only
  unfold pixel
  split
  · rename_i h
    apply Nat.le_trans (sample_le v f (t+s) _ (by omega))
    cases v <;> simp only [loc,get,rot,window,pad,Bool.false_eq_true,ite_false,ite_true]
    all_goals rw [ite_eq_right (by omega)]
    all_goals apply Nat.le_of_eq; congr 1 <;> omega
  · omega

theorem from_board {N f} (ok : legal N f) (v : Bool) (t : Nat) (bd : t+22<N) :
    fits (sample v f t) (sample v f (t+1)) (sample v f (t+2)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  unfold rule
  split
  · rfl
  rename_i nz
  let p := loc v (t+1) i.val
  have hi := i.isLt
  have bx : p.1<N ∧ p.2<N := by cases v <;> simp [p,loc] <;> omega
  have pop : f p.1 p.2 ≠ 0 := by
    rw [sample_eq ok _ _ _ hi (by omega)] at nz
    exact nz
  have c := (ok _ _ bx.1 bx.2).resolve_left pop
  have u (x : Nat) : span N x ≤ 3 := by unfold span; split <;> split <;> omega
  have m := Nat.mul_le_mul (u p.1) (u p.2)
  let w := rot v (window f N p.1 p.2)
  let w' : Field := fun j s => pixel (sample v f (t+s)) i.val s j
  have le (j s : Nat) (hj : j≤2) (hs : s≤2) : w' j s ≤ w j s :=
    window_le v f t i.val s j hi hs hj bd
  have e : around w' ≤ around w := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
  have a : around w ≤ 4 := by unfold w; rw [rot_around]; omega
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

end GuardStrips.Ledge
