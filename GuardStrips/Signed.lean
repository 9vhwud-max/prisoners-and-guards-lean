import GuardStrips.CreditSharp

/-! Signed compensation on a genuine square, without any geometric
hypothesis on the optimizer.  Keep both signs until the last step. -/
namespace GuardStrips.Arms
open Rings Band

/-- The positive remainder after *both* diagonal and cylindrical rebates. -/
def debt : Cost := fun n f p =>
  over n f + 2*amount n (extra n f p) - (under n f + 2*credits n f p)

theorem debt_eq (n : Nat) (f : Field) (p : Plan) :
    debt n f p = unpaid n f p - under n f := by
  unfold debt unpaid
  omega

theorem debt_spread (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p q : Plan) :
    debt n f p ≤ debt n f q + 32 := by
  rw [debt_eq,debt_eq]
  have := unpaid_spread n hn f ok p q
  omega

theorem debt_sixteen (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    ∃ i : Fin 16, ∀ p : Plan, debt n f (plan16 i) ≤ debt n f p := by
  obtain ⟨i,hi⟩ := sixteen_suffice n hn f ok
  exact ⟨i,fun p => by rw [debt_eq,debt_eq]; exact Nat.sub_le_sub_right (hi p) _⟩

theorem population_identity (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*under n f + 10*credits n f p + 5*boundary n f 0 +
        6*(coreSide n)^2 + 2*coreSide n =
    6*n^2 + 2*n + 5*over n f + 10*amount n (extra n f p) +
        5*boundary n f (5*blocks n) + 10*core n f + 10*clearing n f p := by
  have := partition n hn f ok
  have := credit_identity n hn f ok p
  have := seam_balance n f
  have s := split_side n hn
  have := arms_count (coreSide n) (blocks n) (by unfold coreSide; omega)
  have sq : 3*n^2 = 3*(coreSide n)^2 +
      5*(12*coreSide n*blocks n+60*(blocks n)^2) := by
    conv => lhs; rw [s]
    grind
  omega

/-- Endpoint errors are uniform in the schedule and the square. -/
theorem two_sided (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    let lhs := 10*total n f + 5*under n f + 10*credits n f p
    let rhs := 6*n^2 + 2*n + 5*over n f + 10*amount n (extra n f p)
    lhs ≤ rhs + 1076 ∧ rhs ≤ lhs + 5204 := by
  dsimp only
  have := population_identity n hn f ok p
  have := boundary_le n f 0
  have := boundary_le n f (5*blocks n)
  have := clearing_bound n hn f ok p
  have := core_density n hn f ok
  have ht : coreSide n ≤ 29 := by unfold coreSide; omega
  have he := Nat.mul_le_mul ht ht
  rw [← Nat.pow_two] at he
  omega

theorem debt_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f ≤ 6*n^2+2*n+1076+5*debt n f p ∧
    5*debt n f p ≤ 5204+10*total n f - (6*n^2+2*n) := by
  have := two_sided n hn f ok p
  unfold debt
  omega

theorem debt_high (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (high : 3*n^2+n ≤ 5*total n f+34) :
    under n f + debt n f p ≤ unpaid n f p + 228 ∧
    unpaid n f p ≤ under n f + debt n f p := by
  have := two_sided n hn f ok p
  unfold debt unpaid
  omega

theorem add_small {a b : Nat → Nat} (ha : Small a) (hb : Small b) :
    Small (fun n => a n + b n) := by
  intro c
  obtain ⟨M,H⟩ := ha (2*c)
  obtain ⟨N,K⟩ := hb (2*c)
  refine ⟨M+N,?_⟩
  intro n hn
  have h := H n (by omega)
  have k := K n (by omega)
  rw [Nat.mul_assoc] at h k
  rw [Nat.mul_add]
  omega

/-- Necessity needs no high-score assumption. -/
theorem small_debt_of_fifth (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (rate : Fifth (fun n => total n (F n))) :
    Small (fun n => debt n (F n) (p n)) := by
  have u : Small (fun n => 5*total n (F n)-(3*n^2+n)) := by
    intro c
    obtain ⟨N,H⟩ := rate c
    exact ⟨N,fun n h => (H n h).1⟩
  refine small_dom u 1040 1 ?_
  intro n hn
  have := debt_bound n hn (F n) (ok n hn) (p n)
  omega

theorem rate_iff (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (high : ∀ n, 20 ≤ n → 3*n^2+n ≤ 5*total n (F n)+34) :
    Fifth (fun n => total n (F n)) ↔ Small (fun n => debt n (F n) (p n)) := by
  refine ⟨small_debt_of_fifth F p ok,fun h => fifth_squeeze _ _ h 538 3 ?_⟩
  intro n hn
  have := debt_bound n hn (F n) (ok n hn) (p n)
  exact ⟨high n hn,by omega⟩

/-- What V6's unsigned test additionally requires on a high sequence. -/
theorem unpaid_iff (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (high : ∀ n, 20 ≤ n → 3*n^2+n ≤ 5*total n (F n)+34) :
    Small (fun n => unpaid n (F n) (p n)) ↔
      Fifth (fun n => total n (F n)) ∧ Small (fun n => under n (F n)) := by
  rw [rate_iff F p ok high]
  constructor
  · intro h
    constructor
    · exact small_dom h 0 1 (fun n _ => by simp [debt_eq])
    · refine small_dom h 228 1 ?_
      intro n hn
      have := debt_high n hn _ (ok n hn) (p n) (high n hn)
      omega
  · rintro ⟨d,u⟩
    refine small_dom (add_small d u) 0 1 ?_
    intro n hn
    have := debt_high n hn _ (ok n hn) (p n) (high n hn)
    omega

/-- For *any* sequence within o(n) of the optimum, and any schedules,
the missing global step is exactly sublinear net debt. -/
theorem optimal_iff (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (loss : Small (fun n => Digits.square n - total n (F n))) :
    Fifth Digits.square ↔ Small (fun n => debt n (F n) (p n)) := by
  constructor
  · intro rate
    have u : Small (fun n => 5*Digits.square n-(3*n^2+n)) := by
      intro c
      obtain ⟨N,H⟩ := rate c
      exact ⟨N,fun n h => (H n h).1⟩
    refine small_dom u 1040 1 ?_
    intro n hn
    have := debt_bound n hn _ (ok n hn) (p n)
    have := (exact_square n (by omega)).1 _ (ok n hn)
    omega
  · intro h
    apply fifth_squeeze _ _ (add_small h loss) 538 5
    intro n hn
    have := debt_bound n hn _ (ok n hn) (p n)
    exact ⟨Corner.linear_surplus n hn,by omega⟩

end GuardStrips.Arms
