import GuardStrips.CreditIdentity

/-! Only four phase bits matter to the corrected cost. The following
choice attains the minimum over all plans, even those varying arbitrarily
from one five-layer block to the next. -/
namespace GuardStrips.Arms
open Rings Band

def constantPlan (b : Bool → Bool → Bool) : Plan :=
  fun v h _ => (b v h).toNat

def bestBit (n : Nat) (f : Field) (v h : Bool) : Bool :=
  decide (clearSide n f (fun _ _ _ => 0) v h <
          clearSide n f (fun _ _ _ => 1) v h)

def bestPlan (n : Nat) (f : Field) : Plan := constantPlan (bestBit n f)

theorem clearSide_congr (n : Nat) (f : Field) (p q : Plan) (v h : Bool)
    (same : p v h (blocks n-1)%2 = q v h (blocks n-1)%2) :
    clearSide n f p v h = clearSide n f q v h := by
  unfold clearSide
  split
  · rfl
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have e : (5*blocks n-1)/5 = blocks n-1 := by omega
  have per (x : Nat) : target p v h (5*blocks n-1) x = target q v h (5*blocks n-1) x := by
    unfold target Diagonal.stripe
    rw [e]
    split
    · rfl
    split
    · rfl
    omega
  simp only [retained,per]

theorem best_side (n : Nat) (f : Field) (p : Plan) (v h : Bool) :
    clearSide n f p v h ≤ clearSide n f (bestPlan n f) v h := by
  let q : Plan := fun _ _ _ => 0
  let r : Plan := fun _ _ _ => 1
  have eq : clearSide n f p v h = clearSide n f q v h ∨
      clearSide n f p v h = clearSide n f r v h := by
    by_cases e : p v h (blocks n-1)%2 = 0
    · exact .inl (clearSide_congr n f p q v h e)
    · exact .inr (clearSide_congr n f p r v h (by unfold r; omega))
  by_cases e : clearSide n f q v h < clearSide n f r v h
  · rw [clearSide_congr n f (bestPlan n f) r v h (by
      have t : bestBit n f v h = true := decide_eq_true e
      simp [bestPlan,constantPlan,t,r])]
    omega
  · rw [clearSide_congr n f (bestPlan n f) q v h (by
      have t : bestBit n f v h = false := decide_eq_false e
      simp [bestPlan,constantPlan,t,q])]
    omega

theorem clearing_best (n : Nat) (f : Field) (p : Plan) :
    clearing n f p ≤ clearing n f (bestPlan n f) := by
  have := best_side n f p false false
  have := best_side n f p false true
  have := best_side n f p true false
  have := best_side n f p true true
  unfold clearing
  omega

theorem unpaid_best (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    unpaid n f (bestPlan n f) ≤ unpaid n f p := by
  rw [unpaid_identity n hn f ok,unpaid_identity n hn f ok]
  have := clearing_best n f p
  omega

/-- The four bits are top, bottom, left, right in order from the low bit. -/
def plan16 (i : Fin 16) : Plan :=
  constantPlan (fun v h => i.val.testBit (2*v.toNat + h.toNat))

private theorem four_bits : ∀ a b c d : Bool, ∃ i : Fin 16,
    i.val.testBit 0 = a ∧ i.val.testBit 1 = b ∧
    i.val.testBit 2 = c ∧ i.val.testBit 3 = d := by decide

theorem best_index (n : Nat) (f : Field) :
    ∃ i : Fin 16, plan16 i = bestPlan n f := by
  obtain ⟨i,a,b,c,d⟩ := four_bits (bestBit n f false false) (bestBit n f false true)
    (bestBit n f true false) (bestBit n f true true)
  refine ⟨i,?_⟩
  funext v h t
  cases v <;> cases h
  · exact congrArg Bool.toNat a
  · exact congrArg Bool.toNat b
  · exact congrArg Bool.toNat c
  · exact congrArg Bool.toNat d

theorem sixteen_suffice (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    ∃ i : Fin 16, ∀ p : Plan, unpaid n f (plan16 i) ≤ unpaid n f p := by
  obtain ⟨i,e⟩ := best_index n f
  exact ⟨i,fun p => by rw [e]; exact unpaid_best n hn f ok p⟩

end GuardStrips.Arms
