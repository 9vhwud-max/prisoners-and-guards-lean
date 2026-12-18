import GuardStrips.WedgeBound
import GuardStrips.WedgePay
import GuardStrips.WedgeResidual
import GuardStrips.BandFreeBound

/-! Quantitative stability from two independent local certificates.
Positive diagonal overruns can be offset by measured cylinder deficits.
The last criterion is sufficient, not asserted for arbitrary optimizers. -/
namespace GuardStrips.Arms
open Rings Band

theorem compensated (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*under n f + 10*credits n f p ≤
    6*n^2+2*n+1236+5*over n f + 10*amount n (extra n f p) := by
  have h := graft_paid n hn f ok p
  have A := seam_balance n f
  have Q := boundary_le n f (5*blocks n)
  have s := split_side n hn
  have hs : 20 ≤ coreSide n := by unfold coreSide; omega
  have ht : coreSide n ≤ 29 := by unfold coreSide; omega
  have E := arms_count (coreSide n) (blocks n) hs
  have sq : 3*n^2 = 3*(coreSide n)^2 +
      5*(12*coreSide n*blocks n+60*(blocks n)^2) := by
    conv => lhs; rw [s]
    grind
  omega

def unpaid : Cost := fun n f p =>
  over n f + 2 * amount n (extra n f p) - 2 * credits n f p

theorem unpaid_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    unpaid n f p ≤ 52 + 26 * edgeDistance n f p := by
  have := over_legal n hn f ok
  have := edge_breaks n hn f ok p
  unfold unpaid edgeDistance
  omega

theorem unpaid_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*under n f ≤ 6*n^2+2*n+1236+5*unpaid n f p := by
  have := compensated n hn f ok p
  unfold unpaid
  omega

def unpaidBudget : Cost := fun n f p => unpaid n f p - 52

theorem unpaid_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt unpaidBudget n (r n) (S n)) ∧ Fifth S := by
  have inc : Includes unpaidBudget := by
    intro n f p hn ok e
    have := edge_includes n f p hn ok e
    have := unpaid_le n hn f ok p
    unfold unpaidBudget
    omega
  apply best_fifth inc 748 3 _ r hr
  intro n hn f h p
  have := unpaid_bound n hn f h p
  unfold unpaidBudget
  omega

/-- A sufficient condition not involving a distance to a fixed layout. -/
theorem fifth_from_unpaid (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (h : Small (fun n => unpaid n (F n) (p n)))
    (loss : Small (fun n => Digits.square n - total n (F n))) :
    Fifth Digits.square := by
  have S : Small (fun n => unpaid n (F n) (p n) + (Digits.square n - total n (F n))) := by
    intro c
    obtain ⟨M,H⟩ := h (2*c)
    obtain ⟨N,K⟩ := loss (2*c)
    refine ⟨M+N,?_⟩
    intro n hn
    have a := H n (by omega)
    have b := K n (by omega)
    dsimp only at a b
    rw [Nat.mul_assoc] at a b
    rw [Nat.mul_add]
    omega
  apply fifth_squeeze _ _ S 618 5
  intro n hn
  have := unpaid_bound n hn (F n) (ok n hn) (p n)
  exact ⟨Corner.linear_surplus n hn,by omega⟩

def windows (n : Nat) (f : Field) (p : Plan) (phase : Nat) : Nat :=
  let w := fun v h => Rigid.total (5*blocks n+5) (2*n) (residual n f p v h phase)
  w false false + w false true + w true false + w true true

theorem windows_sum (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (phase : Nat) : windows n f p phase = 1040*credits n f p := by
  simp only [windows,residual_credit n hn f ok,credits,Nat.mul_add]

/-- Few end errors plus high population force few nonzero residual
windows in the four completed cylinders, despite possible bulk disorder. -/
theorem optimal_windows (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (phase : Nat) (high : 3*n^2+n ≤ 5*total n f+34) :
    windows n f p phase + 520*under n f ≤ 162656+13520*edgeDistance n f p := by
  have := compensated n hn f ok p
  have := over_legal n hn f ok
  have := edge_breaks n hn f ok p
  rw [windows_sum n hn f ok]
  unfold edgeDistance
  omega

theorem windows_small (F : Nat → Field) (p : Nat → Plan) (phase : Nat)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (high : ∀ n, 20 ≤ n → 3*n^2+n ≤ 5*total n (F n)+34)
    (edge : Small (fun n => edgeDistance n (F n) (p n))) :
    Small (fun n => windows n (F n) (p n) phase + 520*under n (F n)) :=
  small_dom edge 162656 13520 (fun n hn => optimal_windows n hn _ (ok n hn) _ phase (high n hn))

end GuardStrips.Arms
