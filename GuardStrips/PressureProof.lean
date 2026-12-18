import GuardStrips.PressureCheck
import GuardStrips.PressureData

/-! # A positive directional certificate on the square

The sparse table is untrusted. Its entries are clipped by construction,
then checked on the complete set of legal low-cost five-row transitions.
-/
namespace GuardStrips.Pressure
open Rigid

private def index : Std.HashMap Nat Nat :=
  Data.words.foldl (fun h w => h.insert (w % 1048576) (w / 1048576)) ∅

private def read (t : Tile) (k : Nat) : Int :=
  let key := t.a + 32*t.b + 1024*t.c + 32768*t.d
  let w := index.getD key 0
  let m := 2^Data.width
  let x := (w >>> (Data.width*k)) % m
  if 2*x < m then x else (x : Int) - m

private def field (k : Nat) (t : Tile) : Int :=
  max (-(Data.M : Int)) (min (Data.M : Int) (read t k))

private def anchored (t : Tile) : Int :=
  if HH t ∧ Edge t then max (Data.K : Int) (field 0 t) else field 0 t

def certificate : Certificate :=
  ⟨Data.M,Data.K,anchored,field 1,field 2,field 3⟩

theorem cert_M : certificate.M = 15428 := rfl
theorem cert_K : certificate.K = 2436 := rfl

private theorem bounded : Bounded certificate := by
  intro t
  change (-(Data.M : Int) ≤ anchored t ∧ anchored t ≤ Data.M) ∧
    (-(Data.M : Int) ≤ field 1 t ∧ field 1 t ≤ Data.M) ∧
    (-(Data.M : Int) ≤ field 2 t ∧ field 2 t ≤ Data.M) ∧
    (-(Data.M : Int) ≤ field 3 t ∧ field 3 t ≤ Data.M)
  have h : Data.K ≤ Data.M := by decide
  unfold anchored field
  split <;> omega

private theorem checks : run certificate = true := by native_decide

theorem precise {g : Grid} (bin : Binary g) (ok : Law g) (flip : Law (trans g)) (i j : Nat) :
    -(3857*(cost g i j : Int)) ≤ div (A certificate g) (B certificate g) i j ∧
    div (A certificate g) (B certificate g) i j ≤ 3857*(cost g i j : Int) ∧
    A certificate g i j + A certificate (trans g) j i ≤
      div (C certificate g) (D certificate g) i j + 1798*(cost g i j : Int) :=
  of_run cert_M bounded checks bin ok flip i j

theorem certified : Laws certificate := by
  refine ⟨by decide,bounded,?_,?_,?_⟩
  · intro t hh ed
    change (Data.K : Int) ≤ anchored t
    rw [anchored,ite_eq_left ⟨hh,ed⟩]
    omega
  · intro g bin ok flip i j
    have := precise bin ok flip i j
    rw [cert_M]
    omega
  intro g bin ok flip i j
  have := precise bin ok flip i j
  rw [cert_M]
  omega

end GuardStrips.Pressure
