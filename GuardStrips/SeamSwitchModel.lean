import GuardStrips.SwitchModel

/-! Crosses centered at signed offset -5 move one seam occupant
from depth 10a+12 to depth 10a+11, while exchanging two arm bits. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings

def cx (a : Nat) := 10*a+11
def cy (a : Nat) := 10*a+16

local instance flipDec (x y i j : Nat) : Decidable (Switch.flip x y i j) := by
  unfold Switch.flip; infer_instance

def insert (a : Nat) (f : Field) : Field := fun x y =>
  if Switch.flip (cx a) (cy a) x y then 1-f x y else f x y

def board (n : Nat) : Nat → Field
  | 0 => BandRepair.repaired n
  | a+1 => insert a (board n a)

variable {i j n m a : Nat}

theorem unchanged (absent : ∀ b, b<m → ¬Switch.flip (cx b) (cy b) i j) :
    board n m i j = BandRepair.repaired n i j := by
  induction m with
  | zero => rfl
  | succ b ih =>
    rw [board,insert,ite_eq_right (absent b (by omega))]
    exact ih (fun c hc => absent c (by omega))

theorem flipped (ha : a<m) (h : Switch.flip (cx a) (cy a) i j) :
    board n m i j = 1 - BandRepair.repaired n i j := by
  induction m with
  | zero => omega
  | succ b ih =>
    rw [board,insert]
    unfold Switch.flip cx cy at h
    by_cases e : a=b
    · rw [ite_eq_left (by unfold Switch.flip cx cy; omega)]
      rw [unchanged (by intro c hc; unfold Switch.flip cx cy; omega)]
    · rw [ite_eq_right (by unfold Switch.flip cx cy; omega)]
      exact ih (by omega)

end GuardStrips.Arms.SeamSwitch
