import GuardStrips.Cost
import GuardStrips.AnchorEdge
import GuardStrips.RigidWindow

/-! # A directional flux and a one-sided trace bound

The horizontal field lives on five rows of four columns, encoded as
a transposed tile. The vertical field uses the original tile order.
No hypothesis about the square's boundary enters the interior laws.
-/
namespace GuardStrips.Pressure
open Rigid

structure Certificate where
  M : Nat
  K : Nat
  a : Tile → Int
  b : Tile → Int
  c : Tile → Int
  d : Tile → Int

def A (e : Certificate) (g : Grid) (i j : Nat) := e.a (window (trans g) j i)
def B (e : Certificate) (g : Grid) (i j : Nat) := e.b (window g i j)
def C (e : Certificate) (g : Grid) (i j : Nat) := e.c (window (trans g) j i)
def D (e : Certificate) (g : Grid) (i j : Nat) := e.d (window g i j)

def div (a b : Nat → Nat → Int) (i j : Nat) : Int :=
  a i (j+1) - a i j + b (i+1) j - b i j

structure Laws (e : Certificate) : Prop where
  pos : 0 < e.K
  bound : ∀ t, (-(e.M : Int) ≤ e.a t ∧ e.a t ≤ e.M) ∧
    (-(e.M : Int) ≤ e.b t ∧ e.b t ≤ e.M) ∧
    (-(e.M : Int) ≤ e.c t ∧ e.c t ≤ e.M) ∧
    (-(e.M : Int) ≤ e.d t ∧ e.d t ≤ e.M)
  seam : ∀ t, HH t → Edge t → (e.K : Int) ≤ e.a t
  flux : ∀ {g}, Binary g → Law g → Law (trans g) → ∀ i j,
    -(4*(e.M : Int)*(cost g i j : Int)) ≤ div (A e g) (B e g) i j ∧
    div (A e g) (B e g) i j ≤ 4*(e.M : Int)*(cost g i j : Int)
  trace : ∀ {g}, Binary g → Law g → Law (trans g) → ∀ i j,
    A e g i j + A e (trans g) j i ≤
      div (C e g) (D e g) i j + 6*(e.M : Int)*(cost g i j : Int)

end GuardStrips.Pressure
