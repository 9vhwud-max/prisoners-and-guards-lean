import GuardStrips.ArmShell
import GuardStrips.ArmFault
import GuardStrips.ArmWitness

/-! Full V5 geometric bound. The affine rates use only naturals:
for every fixed multiplier c the scaled error eventually fits in n.
All quantities refer to actual square boards. -/
namespace GuardStrips.Arms
open Rings Band

theorem distance_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*defects n f ≤ 6*n^2+2*n+4246+430*distance n f p :=
  arm_corollary n hn f _ (breaks_le n hn f ok p) (excess_le n hn f ok p)

/-- r(n) = o(n) in integer form. -/
def Small (r : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n, N ≤ n → c * r n ≤ n

/-- (S(n)-3n²/5)/n tends to 1/5, with the two signs written separately. -/
def Fifth (S : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n, N ≤ n →
    c*(5*S n-(3*n^2+n)) ≤ n ∧ c*(3*n^2+n-5*S n) ≤ n

theorem small_zero : Small (fun _ => 0) := by
  exact fun c => ⟨0, fun n _ => by simp⟩

theorem small_dom {r t : Nat → Nat} (hr : Small r) (a b : Nat)
    (bound : ∀ n, 20 ≤ n → t n ≤ a+b*r n) : Small t := by
  intro c
  obtain ⟨N,H⟩ := hr (2*c*b)
  refine ⟨20+N+2*c*a,?_⟩
  intro n hn
  have he := H n (by omega)
  have hm := Nat.mul_le_mul_left (2*c) (bound n (by omega))
  rw [Nat.mul_add,← Nat.mul_assoc] at hm
  rw [Nat.mul_assoc 2 c (t n)] at hm
  omega

theorem fifth_squeeze (S r : Nat → Nat) (hr : Small r) (a b : Nat)
    (h : ∀ n, 20 ≤ n → 3*n^2+n ≤ 5*S n+34 ∧ 5*S n ≤ 3*n^2+n+a+b*r n) :
    Fifth S := by
  have upper := small_dom (t:=fun n => 5*S n-(3*n^2+n)) hr a b
    (fun n hn => by have := (h n hn).2; omega)
  intro c
  obtain ⟨N,H⟩ := upper c
  refine ⟨N+20+c*34,?_⟩
  intro n hn
  refine ⟨H n (by omega),?_⟩
  have := (h n (by omega)).1
  exact Nat.le_trans (Nat.mul_le_mul_left c (show 3*n^2+n-5*S n ≤ 34 by omega)) (by omega)

abbrev Cost := Nat → Field → Plan → Nat

/-- Capacity under an existential choice of schedule. This definition
does not assume existence of maximizing fields. -/
def BestAt (C : Cost) (n r s : Nat) : Prop :=
  (∃ f p, legal n f ∧ C n f p ≤ r ∧ total n f = s) ∧
  (∀ f p, legal n f → C n f p ≤ r → total n f ≤ s)

theorem greatest (P : Nat → Prop) (m : Nat)
    (hit : ∃ s, s ≤ m ∧ P s) : ∃ s, P s ∧ ∀ t, t ≤ m → P t → t ≤ s := by
  induction m with
  | zero =>
    obtain ⟨s,_,h⟩ := hit
    exact ⟨s,h,fun t _ _ => by omega⟩
  | succ m ih =>
    by_cases h : P (m+1)
    · exact ⟨m+1,h,fun t ht _ => ht⟩
    have lt (t : Nat) (ht : t ≤ m+1) (pt : P t) : t ≤ m := by
      have : t ≠ m+1 := by intro e; subst t; contradiction
      omega
    obtain ⟨s,hs,ps⟩ := hit
    obtain ⟨z,hz,ub⟩ := ih ⟨s,lt s hs ps,ps⟩
    exact ⟨z,hz,fun t ht pt => ub t (lt t ht pt) pt⟩

def Includes (C : Cost) : Prop :=
  ∀ n f p, 20 ≤ n → legal n f → distance n f p = 0 → C n f p = 0

theorem best_exists {C : Cost} (inc : Includes C) (n r : Nat) (hn : 20 ≤ n) :
    ∃ s, BestAt C n r s := by
  obtain ⟨f,ok,⟨p,e⟩,_⟩ := straight_lower n hn
  have ub := (exact_square n (by omega)).1
  obtain ⟨s,hit,H⟩ := greatest (fun s => ∃ g q, legal n g ∧ C n g q ≤ r ∧ total n g = s)
    (Digits.square n) ⟨total n f,ub _ ok,f,p,ok,by rw [inc n f p hn ok e]; omega,rfl⟩
  exact ⟨s,hit,fun g q h c => H _ (ub g h) ⟨g,q,h,c,rfl⟩⟩

theorem best_fifth {C : Cost} (inc : Includes C) (a b : Nat)
    (ub : ∀ n, 20 ≤ n → ∀ f, legal n f → ∀ p, 5*total n f ≤ 3*n^2+n+a+b*C n f p)
    (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt C n (r n) (S n)) ∧ Fifth S := by
  have ex (n : Nat) : ∃ s, 20 ≤ n → BestAt C n (r n) s := by
    by_cases h : 20 ≤ n
    · obtain ⟨s,ok⟩ := best_exists inc n (r n) h
      exact ⟨s,fun _ => ok⟩
    exact ⟨0,fun hn => False.elim (h hn)⟩
  let S n := Classical.choose (ex n)
  have H (n : Nat) := Classical.choose_spec (ex n)
  refine ⟨S,H,fifth_squeeze S r hr a b ?_⟩
  intro n hn
  have t : BestAt C n (r n) (S n) := H n hn
  obtain ⟨f,ok,⟨p,e⟩,lo⟩ := straight_lower n hn
  have low := t.2 f p ok (by rw [inc n f p hn ok e]; omega)
  obtain ⟨g,q,h,d,u⟩ := t.1
  have := ub n hn g h q
  have := Nat.mul_le_mul_left b d
  omega

theorem straight_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt distance n (r n) (S n)) ∧ Fifth S := by
  apply best_fifth (fun _ _ _ _ _ e => e) 2123 215 _ r hr
  intro n hn f h p
  have := distance_bound n hn f h p
  omega

end GuardStrips.Arms
