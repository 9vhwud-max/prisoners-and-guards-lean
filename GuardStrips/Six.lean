import GuardStrips.Recurrence
import GuardStrips.CountArithmetic

namespace GuardStrips.Exact

/-- Compare every one of the 4096 positions in four tables of exact counts. -/
def seedCheck : Bool :=
  let t := moves 6
  checkAll (iterate t 14) (iterate t 17) (iterate t 20) (iterate t 23)

theorem seed_ok : seedCheck = true := by native_decide

theorem relation_from (k : Nat) (hk : 14 ≤ k) : Relation k := by
  induction hk with
  | refl =>
    apply checkAll_sound
    exact seed_ok
  | step _ ih => exact ih.succ

def prediction (n : Nat) : Nat :=
  if n = 6 then 8 else if n = 7 then 130 else if n = 8 then 44 else count n

def answer (n : Nat) := close (table 6 (n-2))

def initialTests (t : Moves 6) (n : Nat) (v : Table 6) : Nat → Bool
  | 0 => true
  | r+1 => decide (close v = some (11*n / 3, prediction n)) &&
    initialTests t (n+1) (advance t v) r

def checkShort : Bool :=
  let t := moves 6
  initialTests t 6 (iterate t 4) 19

theorem short_ok : checkShort = true := by native_decide

theorem initial_sound {j r n : Nat} (hj : 2 ≤ j)
    (ok : initialTests (moves 6) j (table 6 (j-2)) r = true)
    (lo : j ≤ n) (hi : n < j+r) : answer n = some (11*n / 3, prediction n) := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [initialTests, Bool.and_eq_true, decide_eq_true_eq, ← table_succ,
        show j-2+1 = j+1-2 by omega] at ok
    by_cases e : j = n
    · subst j; exact ok.1
    · exact ih (by omega) ok.2 (by omega) (by omega)

theorem terminal_relation (n : Nat) (hn : 16 ≤ n) :
    Quad (answer n) (answer (n+3)) (answer (n+6)) (answer (n+9)) := by
  unfold answer
  rw [show n+3-2 = n-2+3 by omega, show n+6-2 = n-2+6 by omega,
      show n+9-2 = n-2+9 by omega]
  exact Together.terminal (relation_from (n-2) (by omega))

theorem fourth {x y z t : Entry} {a b c d s u v : Nat} (q : Quad x y z t)
    (hx : x = some (s,a)) (hy : y = some (u,b)) (hz : z = some (v,c))
    (eq : d + 12*b = 6*c + 8*a) : t = some (s+33,d) := by
  cases q with
  | empty => contradiction
  | full s' a' b' c' d' e =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hx hy hz ⊢
    omega

theorem answer_formula (n : Nat) (hn : 6 ≤ n) :
    answer n = some (11*n / 3, prediction n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 25
    · exact initial_sound (j := 6) (r := 19) (by decide) short_ok hn small
    let m := n-9
    have hm : 16 ≤ m := by omega
    have hp (k : Nat) (hk : 9 ≤ k) : prediction k = count k := by
      simp [prediction, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega]
    have eq : prediction (m+9) + 12 * prediction (m+3) =
        6 * prediction (m+6) + 8 * prediction m := by
      rw [hp _ (by omega), hp _ (by omega), hp _ (by omega), hp _ (by omega)]
      exact count_recurrence m (by omega)
    have e := fourth (terminal_relation m hm)
      (ih m (by omega) (by omega)) (ih (m+3) (by omega) (by omega))
      (ih (m+6) (by omega) (by omega)) eq
    rw [show m+9 = n by omega, show 11*m/3+33 = 11*n/3 by omega] at e
    exact e

end GuardStrips.Exact
