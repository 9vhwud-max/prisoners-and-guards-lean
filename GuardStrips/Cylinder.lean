import GuardStrips.RigidSum

/-! A cylinder of height h and circumference L (at least three) repeats
horizontally but has actual top and bottom edges. Using column j+1
as the centre covers the full period, including column zero via L.
All three inequalities are for closed neighbourhoods. -/
namespace GuardStrips.Rigid

def triple (f : Grid) (i j : Nat) := f i j + f i (j+1) + f i (j+2)

structure Cylinder (f : Grid) (h L : Nat) : Prop where
  bin : Binary f
  px : PX f L
  top : ∀ j, f 0 (j+1) = 1 → triple f 0 j + triple f 1 j ≤ 3
  body : ∀ i j, i+2 < h → f (i+1) (j+1) = 1 →
    triple f i j + triple f (i+1) j + triple f (i+2) j ≤ 5
  bottom : ∀ j, f (h-1) (j+1) = 1 → triple f (h-2) j + triple f (h-1) j ≤ 3

end GuardStrips.Rigid
