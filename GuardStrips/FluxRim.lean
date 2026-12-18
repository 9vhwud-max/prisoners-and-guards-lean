import GuardStrips.Signed
import GuardStrips.FluxTheorem

/-!
# Cylinder compensation with the sharp mixed seam charge

Only the number of failed tests, the excess sites in the rim and the
actual deficit of the inserted cylinders enter this sufficient criterion.
In particular it does not require explicit evaluation of either potential
table on the board being measured.
-/
namespace GuardStrips.Arms
open Rings Band

/-- Uncovered part of the mixed charge. -/
def flux : Cost := fun n f p =>
  7*breaks n f + 2*amount n (extra n f p) - 2*credits n f p

theorem flux_compensated (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 10*credits n f p ≤
      6*n^2+2*n+1096+35*breaks n f+10*amount n (extra n f p) := by
  have := population_identity n hn f ok p
  have := seam_balance n f
  have := Flux.charge n hn f ok
  have := clearing_bound n hn f ok p
  have := core_density n hn f ok
  have : coreSide n ≤ 29 := by unfold coreSide; omega
  omega

/-- The two-sided estimate retains the paid credit on the left. -/
theorem flux_edge (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    5*total n f + 5*credits n f p ≤
      3*n^2+n+618+35*amount n (missing n f p)+5*amount n (extra n f p) := by
  have := flux_compensated n hn f ok p
  have := edge_breaks n hn f ok p
  omega

theorem flux_restricted (n : Nat) (hn : 20 ≤ n) (r s : Nat)
    (best : BestAt edgeDistance n r s) :
    3*n^2+n ≤ 5*s+34 ∧ 5*s ≤ 3*n^2+n+618+35*r := by
  obtain ⟨f,h,⟨p,e⟩,low⟩ := straight_lower n hn
  have := best.2 f p h (by rw [edge_includes n f p hn h e]; omega)
  obtain ⟨g,q,ok,bound,eq⟩ := best.1
  have := flux_edge n hn g ok q
  unfold edgeDistance at bound
  omega

theorem debt_le_flux (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    debt n f p ≤ flux n f p + 44 := by
  have := Flux.net n hn f ok
  unfold debt flux
  omega

theorem flux_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    flux n f p ≤ 28 + 14*edgeDistance n f p := by
  have := edge_breaks n hn f ok p
  unfold flux edgeDistance
  omega

theorem flux_spread (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p q : Plan) :
    flux n f p ≤ flux n f q + 32 := by
  have := phase_spread n hn f ok p q
  unfold flux
  omega

theorem flux_sixteen (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    ∃ i : Fin 16, ∀ p : Plan, flux n f (plan16 i) ≤ flux n f p := by
  obtain ⟨i,e⟩ := best_index n f
  refine ⟨i,?_⟩
  intro p
  rw [e]
  have := clearing_best n f p
  have := credit_identity n hn f ok p
  have := credit_identity n hn f ok (bestPlan n f)
  unfold flux
  omega

def fluxBudget : Cost := fun n f p => flux n f p - 28

theorem flux_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt fluxBudget n (r n) (S n)) ∧ Fifth S := by
  have inc : Includes fluxBudget := by
    intro n f p hn ok e
    have := edge_includes n f p hn ok e
    have := flux_le n hn f ok p
    unfold fluxBudget
    omega
  apply best_fifth inc 618 3 _ r hr
  intro n hn f h p
  have := flux_compensated n hn f h p
  unfold fluxBudget flux
  omega

/-- A sufficient condition for the unrestricted coefficient, not an
assertion that this condition is satisfied by an optimizer. -/
theorem fifth_from_flux (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (h : Small (fun n => flux n (F n) (p n)))
    (loss : Small (fun n => Digits.square n - total n (F n))) :
    Fifth Digits.square := by
  apply (optimal_iff F p ok loss).mpr
  exact small_dom h 44 1 (fun n hn => by
    have := debt_le_flux n hn _ (ok n hn) (p n)
    omega)

end GuardStrips.Arms
