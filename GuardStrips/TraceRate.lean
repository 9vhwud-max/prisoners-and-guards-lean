import GuardStrips.TraceRepeat
import GuardStrips.TraceCut

/-! # Packing rate, with no endpoint loss

For pitch 10d the old linear coefficient only gave gain ≤ d. The
strict improvement excludes equality, already decisive at d = 1. -/
namespace GuardStrips.SquareHall.TracePlant
open Rings Normal
variable {n d : Nat} {f : Field}

theorem rate (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) (sep : Spaced n f d) :
    7904 * total n f ≤ 7904 * total n (reference n) + 7901*d := by
  let k := 7901*(2*n+1) + 284671
  let N := 2*n+1+20*(d*k)
  obtain ⟨b,bk,lo⟩ := repeat_four (k:=k) (N:=N) hn (by unfold N; omega)
    (by unfold N; omega) ok supp sep
  have ub := Pressure.Trace.legal_upper (by unfold N; omega) bk
  have ref : 3*N^2+N = 5*total N (reference N) + Corner.adjustment (N%20) :=
    BandRepair.repaired_count N (by unfold N; omega)
  have cor := Corner.adjustment_le N
  have price : 39520 * total N b ≤ 39520 * total N (reference N) + 7901*N + 284670 := by
    omega
  apply Nat.le_of_not_gt
  intro high
  have lt := Nat.mul_le_mul_right k (show
    7904*total n (reference n) + 7901*d + 1 ≤ 7904*total n f from high)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_comm (total n f) k,Nat.mul_comm (total n (reference n)) k] at lt
  rw [Nat.mul_assoc,Nat.mul_assoc] at lo
  have sz : 7901*N + 284670 < 20*k + 158020*(d*k) := by
    have : 7901*(2*n+1) + 284670 < k := by unfold k;omega
    unfold N
    omega
  omega

theorem stable (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) (sep : Spaced n f 1) :
    total n f ≤ total n (reference n) := by
  have := rate hn ok supp sep
  omega

end GuardStrips.SquareHall.TracePlant
