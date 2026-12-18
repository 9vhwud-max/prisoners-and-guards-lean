import GuardStrips.BankOverlap

/-! A violation with no core and at most one bridge forces one of two
specific local types; even these have to be part of twin switches.
The conclusion is a necessary condition, not a counterexample. -/
namespace GuardStrips.SquareHall.Bank
open Rings Wing Hall Bridge
variable {n : Nat} {f : Field} {Q : Point → Prop} {q : Point}

def rare (n : Nat) (q : Point) :=
  delta n q=9 ∧ phase n q=7 ∨ delta n q=10 ∧ phase n q=2

theorem obstruction (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q)
    (empty : ∀ p ∈ requests n f, Q p → ¬core n p) :
    (∃ q ∈ minus n f, ∃ z ∈ minus n f, q≠z ∧ Bridge.joint n f Q q ∧ Bridge.joint n f Q z) ∨
    (∃ q ∈ minus n f, Bridge.joint n f Q q ∧ Twin n f (east n Q) q ∧ rare n q) := by
  obtain a|⟨q,m,t⟩ := bank_or_core Ledge.checked hn ok bad
  · obtain ⟨p,h,r,u⟩ := a
    exact False.elim (empty p h r u)
  by_cases d : Twin n f (east n Q) q
  · exact .inr ⟨q,m,t,d,
      (span (A:=east n Q) (fun _ _ a => a.1) m d).2 t.2.1⟩
  have eq : count (requests n f) (fun p => core n p ∧ Q p) = 0 :=
    Nat.eq_zero_of_not_pos (fun u => by
      obtain ⟨p,h,w,r⟩ := count_pos.mp u
      exact empty p h r w)
  have := discount hn ok d t.1
  obtain ⟨z,h,j,e⟩ := count_pos.mp
    (show 0<count (minus n f) (fun z => Bridge.joint n f Q z ∧ z≠q) by omega)
  exact .inl ⟨z,h,q,m,e,j,t⟩

/-- This also covers the case of many right-bank requests interacting
with the same hole: no bound on their number enters this theorem. -/
theorem single (hn : 20≤n) (ok : legal n f)
    (empty : ∀ p ∈ requests n f, ¬core n p)
    (one : ∀ q ∈ minus n f, ∀ z ∈ minus n f, Bridge.joint n f (fun _ => True) q →
      Bridge.joint n f (fun _ => True) z → q=z)
    (avoid : ∀ q ∈ minus n f, Bridge.joint n f (fun _ => True) q → rare n q →
      ¬Twin n f (east n (fun _ => True)) q) :
    Condition (requests n f) (minus n f) close 0 := by
  intro Q
  rw [Nat.add_zero]
  have j {z} (a : Bridge.joint n f Q z) : Bridge.joint n f (fun _ => True) z := by
    obtain ⟨l,r,⟨p,m,⟨b,_⟩,d⟩,s,h,⟨e,_⟩,t⟩ := a
    exact ⟨l,r,⟨p,m,⟨b,trivial⟩,d⟩,s,h,⟨e,trivial⟩,t⟩
  apply Nat.le_of_not_gt
  intro bad
  rcases obstruction hn ok bad (fun p h _ => empty p h) with
    ⟨q,m,z,h,e,a,b⟩|⟨q,m,a,b,d⟩
  · exact e (one q m z h (j a) (j b))
  · exact avoid q m (j a) d (twin_mono b (fun _ _ e => ⟨e.1,trivial⟩))

end GuardStrips.SquareHall.Bank
