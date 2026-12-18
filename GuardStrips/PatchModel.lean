import GuardStrips.SquareHall

/-! Coordinate-free transplantation of a finite square disagreement. -/

namespace GuardStrips.SquareHall
open Rings

def changeSet (n : Nat) (f g : Field) : List Point :=
  extras n f g ++ holes n f g

noncomputable def plant (n : Nat) (f g b : Field) (J : Point → Point) : Field :=
  fun x y => if (x,y) ∈ (extras n f g).map J then 1
    else if (x,y) ∈ (holes n f g).map J then 0 else b x y

end GuardStrips.SquareHall
