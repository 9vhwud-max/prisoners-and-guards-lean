import GuardStrips.ArmWitness
import GuardStrips.WedgeModel

/-! Population-preserving switches in the bulk of the upper arm.
Each optional cross flips 4 bits in F E F. -/
namespace GuardStrips.Arms.Switch
open Rings Band
abbrev Choice := Nat → Nat → Bool

def X (m b : Nat) := 6*m+16+6*b
def Y (a : Nat) := 5*a+6

def flip (x y i j : Nat) : Prop :=
  (i=x ∧ (j+1=y ∨ j=y+1)) ∨ (j=y ∧ (i+1=x ∨ i=x+1))

def hit (m : Nat) (s : Choice) (i j : Nat) : Prop :=
  ∃ a b, a < m ∧ b < m ∧ s a b = true ∧ flip (X m b) (Y a) i j

noncomputable def board (n m : Nat) (s : Choice) : Field := by
  classical
  exact fun i j => if hit m s i j then 1 - BandRepair.repaired n i j
    else BandRepair.repaired n i j

def allOn : Choice := fun _ _ => true

end GuardStrips.Arms.Switch
