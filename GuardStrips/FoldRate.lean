import GuardStrips.FoldLegal
import GuardStrips.TraceSquare

/-! # Collision losses versus repeated-deletion savings

The collars have fixed cost independent of the length of the stack.
Even a single unit of positive gain after folding is impossible.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

variable {n : Nat} {f : Field} {s : Point → Prop}

private theorem amortize (n A H : Nat)
    (upper : ∀ k : Nat, (39520:Nat)*((4*k-8*n)*A) ≤
      39520*(4*k*H) + 7901*(2*n+1+20*k) + 284670) :
    A ≤ H := by
  apply Nat.le_of_not_gt
  intro bad
  let k := 39520*(8*n*A) + 7901*(2*n+1) + 284671 + 2*n
  have u := upper k
  have big : 8*n ≤ 4*k := by unfold k;omega
  have v : 4*k*H + 4*k ≤ 4*k*A := by
    simpa only [Nat.mul_add,Nat.mul_one] using
      Nat.mul_le_mul_left (4*k) (show H+1≤A from bad)
  have a : (4*k-8*n)*A + 8*n*A = 4*k*A := by rw [← Nat.add_mul,Nat.sub_add_cancel big]
  have b : 39520*(8*n*A) + 7901*(2*n+1) + 284670 < k := by unfold k;omega
  omega

/-- The retained count is at most the number of different deletion
phases. This does not even require legality of the initial edit. -/
theorem capacity (hn : 20≤n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (uniq : Unique n f s) (adm : Admissible n f s) :
    count (plus n f) s + savings n f ≤ (minus n f).length := by
  unfold savings
  apply amortize n
  intro k
  let N := 2*n+1+20*k
  have room : n+20*k+1 ≤ N := by unfold N;omega
  have odd : N%2=1 := by unfold N;omega
  have law := realizes hn room odd supp adm
  have lower := profit hn room odd supp uniq
  have ub := Pressure.Trace.legal_upper (by omega) law
  have ref : 3*N^2+N = 5*total N (reference N) + Corner.adjustment (N%20) :=
    BandRepair.repaired_count N (by omega)
  have cor := Corner.adjustment_le N
  have eq : N = 2*n+1+20*k := rfl
  omega

theorem price (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (uniq : Unique n f s) (adm : Admissible n f s) :
    total n f + savings n f ≤ total n (reference n) + loss n f s := by
  have := capacity hn supp uniq adm
  have t := count_complement (plus n f) s
  have e : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance ok (BandRepair.repaired_legal n hn)
  unfold loss
  omega

end GuardStrips.SquareHall.Fold
