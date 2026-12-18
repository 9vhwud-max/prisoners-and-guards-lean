import GuardStrips.RigidSum
import GuardStrips.RigidLaw

/-! # Symmetric local density cost

Count both four-row subwindows and all eight orientations of the
five-by-five square. The local summands are the original residuals,
without rounding or division. -/
namespace GuardStrips.Pressure
open Rigid

def trans (g : Grid) : Grid := fun i j => g j i

def rev5 (a : Nat) : Nat :=
  a/16%2 + 2*(a/8%2) + 4*(a/4%2) + 8*(a/2%2) + 16*(a%2)

def rows (t : Tile) : Tile := ⟨t.d,t.c,t.b,t.a⟩

def cols (t : Tile) : Tile := ⟨rev5 t.a,rev5 t.b,rev5 t.c,rev5 t.d⟩

def sym (t : Tile) : Nat :=
  slack t + slack (rows t) + slack (cols t) + slack (rows (cols t))

def halfCost (g : Grid) (i j : Nat) : Nat :=
  sym (window g i j) + sym (window g (i+1) j)

def cost (g : Grid) (i j : Nat) : Nat :=
  halfCost g i j + halfCost (trans g) j i

end GuardStrips.Pressure
