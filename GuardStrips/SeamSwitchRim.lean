import GuardStrips.SeamSwitchArms
import GuardStrips.CreditIdentity

/-! The low endpoint of the left arm contains a deleted F-site and an
added E-site for each switch. No choice of phase can remove the defects.
For the canonical plan there are no other endpoint changes. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings Band

private theorem mono {n : Nat} {g u : Values}
    (h : ∀ v h t x, zone n t x → g v h t x ≤ u v h t x) : amount n g ≤ amount n u := by
  have e : amount n g + amount n (fun _ _ _ _ => 0) ≤ amount n u :=
    amount_pair (fun v a t x z => h v a t x z)
  omega

private theorem rim_exact_aux {n m t x : Nat} (hn : 20*m+40 ≤ n)
    (v h : Bool) (z : zone n t x) :
    extra n (board n m) (Witness.plan n) v h t x = edits m 1 v h t x ∧
    missing n (board n m) (Witness.plan n) v h t x = edits m 0 v h t x := by
  have e := arm_value hn z v h
  unfold missing extra
  unfold edits at e ⊢
  split
  · split at e <;> split at e <;> grind
  · rename_i out
    unfold rim at out
    split <;> split <;> omega

theorem rim_exact (n m : Nat) (hn : 20*m+40 ≤ n) :
    amount n (extra n (board n m) (Witness.plan n)) = m ∧
    amount n (missing n (board n m) (Witness.plan n)) = m := by
  have a := amount_edits n m 1 hn (by decide)
  have b := amount_edits n m 0 hn (by decide)
  constructor
  · refine Eq.trans ?_ a
    apply Nat.le_antisymm
    · exact mono (fun v h _ _ z => Nat.le_of_eq (rim_exact_aux hn v h z).1)
    · exact mono (fun v h _ _ z => Nat.le_of_eq (rim_exact_aux hn v h z).1.symm)
  · refine Eq.trans ?_ b
    apply Nat.le_antisymm
    · exact mono (fun v h _ _ z => Nat.le_of_eq (rim_exact_aux hn v h z).2)
    · exact mono (fun v h _ _ z => Nat.le_of_eq (rim_exact_aux hn v h z).2.symm)

private theorem phase_independent {t : Nat} (ht : t%10≤1) (n x : Nat)
    (v h : Bool) (p : Plan) : target p v h t x = target (Witness.plan n) v h t x := by
  unfold target Diagonal.stripe
  split
  · rfl
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]

theorem extra_lower (n m : Nat) (hn : 20*m+40 ≤ n) (p : Plan) :
    m ≤ amount n (extra n (board n m) p) := by
  conv => lhs; rw [← amount_edits n m 1 hn (by omega)]
  apply mono
  intro v h t x z
  by_cases e : t%10≤1
  · have w := (rim_exact_aux hn v h z).1
    unfold extra at w ⊢
    rw [phase_independent e n x v h p,w]
    exact Nat.le_refl _
  · simp [edits,show t%10≠1 by omega]

theorem missing_lower (n m : Nat) (hn : 20*m+40 ≤ n) (p : Plan) :
    m ≤ amount n (missing n (board n m) p) := by
  conv => lhs; rw [← amount_edits n m 0 hn (by omega)]
  apply mono
  intro v h t x z
  by_cases e : t%10≤1
  · have w := (rim_exact_aux hn v h z).2
    unfold missing at w ⊢
    rw [phase_independent e n x v h p,w]
    exact Nat.le_refl _
  · simp [edits,show t%10≠0 by omega]

theorem edge_lower (n m : Nat) (hn : 20*m+40 ≤ n) (p : Plan) :
    2*m ≤ edgeDistance n (board n m) p := by
  have := extra_lower n m hn p
  have := missing_lower n m hn p
  unfold edgeDistance
  omega

theorem credit_exact (n m : Nat) (hn : 20*m+40 ≤ n) (p : Plan) :
    credits n (board n m) p = amount n (extra n (board n m) p) + clearing n (board n m) p := by
  have q := credit_identity n (by omega) _ (board_legal n m hn) p
  rw [arm_population n m hn] at q
  omega

end GuardStrips.Arms.SeamSwitch
