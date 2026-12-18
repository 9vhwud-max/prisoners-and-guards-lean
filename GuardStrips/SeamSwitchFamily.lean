import GuardStrips.ExchangeCollar
import GuardStrips.FluxRim
import GuardStrips.SeamSwitchNet
import GuardStrips.SeamSwitchFlux

/-! A strict separation between the signed local certificate and tests
charging positive steps or failed blocks without diagonal savings. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings Band Exchange

theorem no_shoulder (n m : Nat) (hn : 20*m+40 ≤ n) :
    amount n (shoulder n (board n m) (Witness.plan n)) = 0 := by
  have h : amount n (shoulder n (board n m) (Witness.plan n)) ≤
      amount n (diff n (BandRepair.repaired n) (Witness.plan n)) := by
    apply exchange_mono
    intro v h t x z
    unfold shoulder
    split
    · rename_i cond
      rw [bulk_unchanged n m hn v h t x z cond.2.1]
      omega
    · omega
  have := repaired_distance n (by omega)
  unfold distance at this
  omega

theorem cancellation (n m : Nat) (hn : 20*m+40 ≤ n) :
    localDebt n (board n m) (Witness.plan n) = 0 ∧
    ∀ p, 2*m ≤ edgeDistance n (board n m) p ∧
      m ≤ credits n (board n m) p ∧
      3*m ≤ unpaid n (board n m) p + 136 ∧
      7*m ≤ flux n (board n m) p + 136 ∧ debt n (board n m) p = 0 := by
  have net := zero_net n m hn
  have steps := seam_flux n m hn
  constructor
  · have := rim_exact n m hn
    have := no_shoulder n m hn
    unfold localDebt rebate
    omega
  · intro p
    have := edge_lower n m hn p
    have := credit_exact n m hn p
    have := extra_lower n m hn p
    have := clearing_bound n (by omega) _ (board_legal n m hn) p
    unfold unpaid flux debt
    omega

def size (n : Nat) := (n-40)/20
def layout (n : Nat) := board n (size n)

theorem family (n : Nat) (hn : 20 ≤ n) :
    legal n (layout n) ∧ 5*total n (layout n) + Corner.adjustment (n%20) = 3*n^2+n ∧
    localDebt n (layout n) (Witness.plan n) = 0 := by
  by_cases h : 40 ≤ n
  · have m : 20*size n+40 ≤ n := by unfold size; omega
    unfold layout
    refine ⟨board_legal n _ m,?_,(cancellation n _ m).1⟩
    rw [board_count n _ m]
    exact (BandRepair.repaired_count n hn).symm
  · rw [layout,show size n = 0 by unfold size; omega,board]
    have ok := BandRepair.repaired_legal n hn
    exact ⟨ok,(BandRepair.repaired_count n hn).symm,
      repaired_zero n hn⟩

theorem layout_fifth : Fifth (fun n => total n (layout n)) := by
  apply fifth_squeeze _ _ small_zero 0 0
  intro n hn
  have := (family n hn).2.1
  have := Corner.adjustment_le n
  omega

theorem separation (p : Nat → Plan) :
    Small (fun n => debt n (layout n) (p n)) ∧
    ¬ Small (fun n => unpaid n (layout n) (p n)) ∧
    ¬ Small (fun n => flux n (layout n) (p n)) ∧
    ¬ Small (fun n => edgeDistance n (layout n) (p n)) := by
  refine ⟨small_debt_of_fifth layout p (fun n hn => (family n hn).1) layout_fifth,?_,?_,?_⟩
  all_goals
    intro bad
    obtain ⟨N,H⟩ := bad 21
    let n := N+5000
    have h := H n (by unfold n; omega)
    have a := (cancellation n (size n) (by unfold size n; omega)).2 (p n)
    simp only [layout,size,n] at h a
    omega

end GuardStrips.Arms.SeamSwitch
