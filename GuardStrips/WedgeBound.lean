import GuardStrips.WedgeEdge
import GuardStrips.ArmCore

/-! Surface stability under an end-only hypothesis.
The corners can use one-sided coverage. The entire middle of each
straight interval may then be repainted, at a cost bounded only by
the extra occupants against the template on its two four-site ends. -/
namespace GuardStrips.Arms
open Rings Band

theorem cap_shell (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*defects n f ≤ 6*n^2+2*n+1236+
      210*breaks n f + 10*amount n (extra n f p) := by
  have h := graft_core n hn f ok p (hybrid_bound n hn f ok p)
  have A := seam_stability n f
  have s := split_side n hn
  have hs : 20 ≤ coreSide n := by unfold coreSide; omega
  have ht : coreSide n ≤ 29 := by unfold coreSide; omega
  have E := arms_count (coreSide n) (blocks n) hs
  have sq : 3*n^2 = 3*(coreSide n)^2 +
      5*(12*coreSide n*blocks n+60*(blocks n)^2) := by
    conv => lhs; rw [s]
    grind
  omega

/-- Two different schedules can be used: r for the local lower coverage
at individual ends, and p for capping straight-arm population. -/
theorem independent_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : EndPlan) (g : Values) (fr : Fringe n f g r) :
    10*total n f + 5*defects n f ≤ 6*n^2+2*n+2076+
      210*(amount n g + starts n g) + 10*amount n (extra n f p) := by
  have := cap_shell n hn f ok p
  have := breaks_fringe hn ok fr
  omega

theorem collar_stability (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*defects n f ≤ 6*n^2+2*n+2076+
      420*amount n (missing n f p) + 10*amount n (extra n f p) := by
  have := cap_shell n hn f ok p
  have := edge_breaks n hn f ok p
  omega

theorem edge_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    5*total n f ≤ 3*n^2+n+1038+210*edgeDistance n f p := by
  have := collar_stability n hn f ok p
  unfold edgeDistance
  omega

theorem edge_escape (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (gain : Nat) (large : 3*n^2+n+1038+gain ≤ 5*total n f) :
    gain ≤ 210*amount n (missing n f p) + 5*amount n (extra n f p) := by
  have := collar_stability n hn f ok p
  omega

theorem edge_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt edgeDistance n (r n) (S n)) ∧ Fifth S :=
  best_fifth edge_includes 1038 210 edge_bound r hr

/-- Only a one-sided count on the ends and the independently tested
diagonal words matter here. In particular there is no charge for
vacancies that cause no failed test. -/
def charge : Cost := fun n f p => 21*breaks n f + amount n (extra n f p)

theorem charge_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    5*total n f ≤ 3*n^2+n+618+5*charge n f p := by
  have := cap_shell n hn f ok p
  unfold charge
  omega

/-- A bounded extra 84 allows the last four block tests to fail. -/
def relaxed : Cost := fun n f p => charge n f p - 84

theorem relaxed_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt relaxed n (r n) (S n)) ∧ Fifth S := by
  have inc : Includes relaxed := by
    intro n f p hn ok e
    have := edge_includes n f p hn ok e
    have := edge_breaks n hn f ok p
    unfold edgeDistance at *
    unfold relaxed charge
    omega
  apply best_fifth inc 1038 5 _ r hr
  intro n hn f h p
  have := charge_bound n hn f h p
  unfold relaxed
  omega

theorem loose_small (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (edge : Small (fun n => edgeDistance n (F n) (p n)))
    (score : Fifth (fun n => total n (F n))) :
    Small (fun n => defects n (F n)) := by
  have S := small_dom (t:=fun n => 2076+420*edgeDistance n (F n) (p n)) edge 2076 420
    (fun _ _ => Nat.le_refl _)
  intro c
  obtain ⟨N,H⟩ := S (2*c)
  obtain ⟨M,K⟩ := score (4*c)
  refine ⟨20+N+M,?_⟩
  intro n hn
  let L := 3*n^2+n-5*total n (F n)
  let J := 2076+420*edgeDistance n (F n) (p n)
  have a : (2*c)*J ≤ n := H n (by omega)
  have b : (4*c)*L ≤ n := (K n (by omega)).2
  have h : defects n (F n) ≤ J+2*L := by
    have := collar_stability n (by omega) (F n) (ok n (by omega)) (p n)
    unfold J L edgeDistance
    omega
  have z := Nat.mul_le_mul_left (2*c) h
  rw [Nat.mul_add,← Nat.mul_assoc (2*c) 2, show 2*c*2 = 4*c by omega,
      Nat.mul_assoc 2 c (defects n (F n))] at z
  change c * defects n (F n) ≤ n
  omega

/-- Explicitly conditional. Even o(n) suboptimality is enough; no
assumption about all maximizers is made. -/
theorem fifth_from_near (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (ch : Small (fun n => charge n (F n) (p n)))
    (loss : Small (fun n => Digits.square n - total n (F n))) :
    Fifth Digits.square := by
  have S : Small (fun n => charge n (F n) (p n) + (Digits.square n - total n (F n))) := by
    intro c
    obtain ⟨M,H⟩ := ch (2*c)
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
  have := charge_bound n hn (F n) (ok n hn) (p n)
  exact ⟨Corner.linear_surplus n hn,by omega⟩

theorem fifth_from_optimal (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (opt : ∀ n, 20 ≤ n → total n (F n) = Digits.square n)
    (edge : Small (fun n => edgeDistance n (F n) (p n))) :
    Fifth Digits.square := by
  apply fifth_squeeze _ _ edge 1038 210
  intro n hn
  have := edge_bound n hn (F n) (ok n hn) (p n)
  exact ⟨Corner.linear_surplus n hn,by rwa [opt n hn] at this⟩

end GuardStrips.Arms
