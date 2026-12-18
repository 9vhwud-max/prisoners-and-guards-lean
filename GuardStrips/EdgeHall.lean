import GuardStrips.EdgeHallMark
import GuardStrips.EdgeHallPhase

/-! A strict separation between the first-four rebate and a cut
reaching one site farther. At diagonal offset nine the switch has
both a missing occupant and an extra occupant. Counting the latter
without the former loses one full unit per switch. -/
namespace GuardStrips.Arms.EdgeSwitch
open Rings Band Exchange
set_option maxHeartbeats 2000000

def nine (n : Nat) : Mask := fun _ _ t x => decide (x ≤ t+9 ∨ n ≤ x+t+10)

variable {n m t x : Nat} {v h : Bool}

private theorem profile (hn : 20*m+20 ≤ n) (z : zone n t x) (v h : Bool) :
    extra n (board n m) (Witness.plan n) v h t x = mark m 6 7 v h t x ∧
    missing n (board n m) (Witness.plan n) v h t x = mark m 7 7 v h t x ∧
    shoulder n (board n m) (Witness.plan n) v h t x = mark m 6 9 v h t x ∧
    loss n (board n m) (Witness.plan n) allSites v h t x = mark m 6 9 v h t x ∧
    mark m 5 9 v h t x + mark m 7 7 v h t x ≤
      gain n (board n m) (Witness.plan n) (nine n) v h t x := by
  by_cases hit : edited m v h t x
  · obtain ⟨value,template⟩ := inside hn hit (Witness.plan n)
    have low : x ≤ t+9 := by unfold edited at hit; omega
    have far : x+t+9 < n := by unfold edited at hit; omega
    have last : t+1 ≠ 5*blocks n := by unfold edited at hit; omega
    rcases hit with ⟨rfl,rfl,b,c⟩
    simp only [extra,missing,shoulder,loss,gain,nine,allSites,graft,z,value,template,rim,
      show ¬ n ≤ x+t+9 by omega,or_false,last,ite_false,ite_true,
      show x ≤ t+12 by omega,true_or,low,decide_true,mark,b,true_and]
    rcases c with ⟨r,rfl⟩|⟨r,rfl|rfl⟩|⟨r,rfl⟩ <;> simp [r] <;> omega
  · have eq := outside hn z hit
    have none (r d : Nat) (allowed : (r=5 ∧ d=9) ∨ (r=6 ∧ (d=7 ∨ d=9)) ∨ (r=7 ∧ d=7)) :
        mark m r d v h t x = 0 := by
      unfold mark
      split
      · rename_i s
        exact False.elim (hit ⟨s.1,s.2.1,s.2.2.1,by omega⟩)
      · rfl
    rw [none 6 7 (by decide),none 7 7 (by decide),none 6 9 (by decide),none 5 9 (by decide)]
    simp [extra,missing,shoulder,loss,graft,z,eq]
    split <;> omega

private theorem same_amount {a b : Values}
    (e : ∀ v h t x, zone n t x → a v h t x = b v h t x) :
    amount n a = amount n b :=
  Nat.le_antisymm (exchange_mono _ _ _ (fun v h _ _ z => Nat.le_of_eq (e v h _ _ z)))
    (exchange_mono _ _ _ (fun v h _ _ z => Nat.le_of_eq (e v h _ _ z).symm))

theorem rim_exact (n m : Nat) (hn : 20*m+20 ≤ n) :
    amount n (extra n (board n m) (Witness.plan n)) = m ∧
    amount n (missing n (board n m) (Witness.plan n)) = m := by
  constructor
  · exact (same_amount (fun v h _ _ z => (profile hn z v h).1)).trans
      (amount_mark n m 6 7 hn (by decide) (by decide) (by decide))
  · exact (same_amount (fun v h _ _ z => (profile hn z v h).2.1)).trans
      (amount_mark n m 7 7 hn (by decide) (by decide) (by decide))

theorem shoulder_exact (n m : Nat) (hn : 20*m+20 ≤ n) :
    amount n (shoulder n (board n m) (Witness.plan n)) = m :=
  (same_amount (fun v h _ _ z => (profile hn z v h).2.2.1)).trans
    (amount_mark n m 6 9 hn (by decide) (by decide) (by decide))

theorem loss_all (n m : Nat) (hn : 20*m+20 ≤ n) :
    amount n (loss n (board n m) (Witness.plan n) allSites) = m :=
  (same_amount (fun v h _ _ z => (profile hn z v h).2.2.2.1)).trans
    (amount_mark n m 6 9 hn (by decide) (by decide) (by decide))

theorem gain_nine (n m : Nat) (hn : 20*m+20 ≤ n) :
    2*m ≤ amount n (gain n (board n m) (Witness.plan n) (nine n)) := by
  have e := amount_pair (n:=n) (a:=mark m 5 9) (b:=mark m 7 7)
    (c:=gain n (board n m) (Witness.plan n) (nine n)) (fun v h _ _ z => (profile hn z v h).2.2.2.2)
  rw [amount_mark _ _ _ _ hn (by decide) (by decide) (by decide),
    amount_mark _ _ _ _ hn (by decide) (by decide) (by decide)] at e
  omega

theorem missing_eq_extra (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    amount n (missing n (board n m) p) = amount n (extra n (board n m) p) := by
  have := rim_exact n m hn
  have := rim_phase_balance n (board n m) p (Witness.plan n)
  omega

theorem shoulder_lower (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    m ≤ amount n (shoulder n (board n m) p) := by
  conv => lhs; rw [← amount_mark n m 6 9 hn (by decide) (by decide) (by decide)]
  apply exchange_mono
  intro v h t x z
  by_cases e : t%10 = 6
  · have q := (profile hn z v h).2.2.1
    have phase : target p v h t x = target (Witness.plan n) v h t x := by
      simp [target,Diagonal.stripe,show t%5=1 by omega]
    rw [← q]
    unfold shoulder
    rw [phase]
    exact Nat.le_refl _
  · simp [mark,e]

theorem no_over (n m : Nat) (hn : 20*m+20 ≤ n) :
    over n (board n m) = 0 := by
  have a := repaired_no_over n (by omega)
  simp only [over,four,same_trace n m hn] at a ⊢
  exact a

theorem local_lower (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    2*m ≤ localDebt n (board n m) p + 228 := by
  have ok := board_legal n m hn
  have eq := board_count n m hn
  have := BandRepair.repaired_count n (by omega)
  have := Corner.adjustment_le n
  have := (two_sided n (by omega) _ ok p).1
  have := credit_covers n m hn p
  have := missing_eq_extra n m hn p
  have := extra_lower n m hn p
  have := shoulder_lower n m hn p
  unfold localDebt rebate
  omega

theorem local_not_small (p : Nat → Plan) :
    ¬ Small (fun n => localDebt n (layout n) (p n)) := by
  intro small
  obtain ⟨N,H⟩ := small 11
  let n := N+30000
  have hn : 20*size n + 20 ≤ n := by unfold size n; omega
  have a : 11*localDebt n (board n (size n)) (p n) ≤ n := H n (by unfold n; omega)
  have b := local_lower n _ hn (p n)
  unfold size n at *
  omega

theorem nine_zero (n m : Nat) (hn : 20*m+20 ≤ n) :
    cutDebt n (board n m) (Witness.plan n) (nine n) allSites = 0 := by
  unfold cutDebt
  rw [no_over n m hn,(rim_exact n m hn).1,loss_all n m hn]
  have := gain_nine n m hn
  omega

end GuardStrips.Arms.EdgeSwitch
