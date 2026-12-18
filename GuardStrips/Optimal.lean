import GuardStrips.Square
import GuardStrips.SeedCheck
import GuardStrips.SevenBound

/-!
Sharp uniform deficit, with a stronger tail. The original frame is kept.
Only the core and the small ordinary witnesses change. At a seam we test
the two rows or columns on opposite sides of the join, not just the
internal legality of the seed.
-/
namespace GuardStrips.Rings.Optimal

def placement (cut : Bool) (n : Nat) : Field :=
  if n < 42 then seed cut n else shell cut n (placement false (n-10))
termination_by n
decreasing_by omega

private theorem basic {n : Nat} (h : n < 42) (cut : Bool) :
    placement cut n = seed cut n := by rw [placement, ite_eq_left h]

private theorem grow {n : Nat} (h : 42 ≤ n) (cut : Bool) :
    placement cut n = shell cut n (placement false (n-10)) := by
  rw [placement, ite_eq_right (by omega)]

private theorem seed_pass {n : Nat} (cut : Bool) (h : n < 42) (lo : cut = false → 32 ≤ n) :
    checkGrid cut n (seed cut n) false = true := by
  cases cut
  · have p := (core_ok n (lo rfl) h).1
    simp only [validCore, Bool.and_eq_true] at p
    exact p.1
  · have p := small_ok n h
    simp only [validSmall, Bool.and_eq_true] at p
    exact p.1

private theorem seam_pass {n : Nat} (cut : Bool) (lo : 42 ≤ n) (hi : n < 52) :
    checkGrid cut n (placement cut n) true = true := by
  rw [grow lo, basic (n := n-10) (by omega)]
  have p := core_ok (n-10) (by omega) (by omega)
  have ok : seamTest cut (n-10) = true := by
    cases cut
    · exact p.2.2
    · exact p.2.1
  simpa only [seamTest, Nat.sub_add_cancel (show 10 ≤ n by omega)] using ok

variable {n x y i j : Nat}

/-- A neighbourhood at depth at least six lies in the smaller, uncut square. -/
private theorem peel (cut : Bool) (hn : 42 ≤ n) (h : deep n x y)
    (hi : i ≤ 2) (hj : j ≤ 2) :
    window (placement cut n) n x y i j =
    window (placement false (n-10)) (n-10) (x-5) (y-5) i j := by
  unfold deep at h
  rw [grow hn]
  unfold window pad shell
  rw [ite_eq_right (by omega), ite_eq_left (by unfold inside; omega),
    ite_eq_right (by omega),
    show x+i-1-5 = x-5+i-1 by omega, show y+j-1-5 = y-5+j-1 by omega]

/-- Elsewhere the entire window agrees with the original, already certified
frame construction, except at the ten possible first joins. -/
private theorem unchanged (cut : Bool) (hn : 42 ≤ n) (h : ¬deep n x y)
    (outside : ¬ (n < 52 ∧ near n x y = true)) (hi : i ≤ 2) (hj : j ≤ 2) :
    window (placement cut n) n x y i j = window (paint cut n) n x y i j := by
  unfold window pad
  split
  · rfl
  · rename_i valid
    rw [grow hn, paint, ite_eq_right (show ¬ n < 22 by omega)]
    unfold shell
    split
    · rename_i inner
      unfold inside at inner
      simp only [near, decide_eq_true_eq] at outside
      unfold deep at h
      have large : 42 ≤ n-10 := by omega
      have rim : ¬inside (n-10) (x+i-1-5) (y+j-1-5) := by
        unfold inside
        omega
      rw [grow large, paint, ite_eq_right (show ¬ n-10 < 22 by omega)]
      simp only [shell, rim, ite_false]
    · rfl

theorem all_windows (n : Nat) :
    ∀ cut, (cut = false → 32 ≤ n) → ∀ x y, x < n → y < n →
      fits cut n (placement cut n) x y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cut lo x y hx hy
    by_cases small : n < 42
    · rw [basic small]
      exact run_grid (seed_pass cut small lo) hx hy (by simp)
    have hn : 42 ≤ n := by omega
    by_cases h : deep n x y
    · have b := h
      unfold deep at b
      exact test_transfer (inner_degree cut h) (fun _ _ hi hj => peel cut hn h hi hj)
        (ih (n-10) (by omega) false (by omega) (x-5) (y-5) (by omega) (by omega))
    by_cases join : n < 52 ∧ near n x y = true
    · exact run_grid (seam_pass cut hn join.1) hx hy (fun _ => join.2)
    exact test_transfer rfl (fun _ _ hi hj => unchanged cut hn h join hi hj)
      (safe_all n cut x y hx hy)

theorem legal_all (n : Nat) : legal n (placement true n) := by
  intro x y hx hy
  have t := all_windows n true (by simp) x y hx hy
  have e : window (placement true n) n x y 1 1 = placement true n x y := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  unfold fits test at t
  rw [e] at t
  exact t

/-- A full frame has density 3/5. Only the outermost frame pays for four deletions. -/
theorem balance (cut : Bool) (hn : 42 ≤ n) :
    5 * total n (placement cut n) + 3 * (n-10)^2 + (if cut then 20 else 0) =
      5 * total (n-10) (placement false (n-10)) + 3 * n^2 := by
  have e := exchange_core cut (n := n) (by omega) (placement false (n-10))
  have step := total_step cut n (by omega)
  have poly (k : Nat) : 3*k^2 + 5*(12*k+60) = 3*(k+10)^2 := by grind
  have area := poly (n-10)
  rw [Nat.sub_add_cancel (by omega)] at area
  rw [grow hn]
  unfold shell
  cases cut <;> simp only [Bool.false_eq_true, ite_false, ite_true] at step ⊢ <;> omega

theorem uncut_surplus (n : Nat) (hn : 32 ≤ n) :
    3*n^2 + 22 ≤ 5*total n (placement false n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 42
    · rw [basic h]
      have p := (core_ok n hn h).1
      simp only [validCore, Bool.and_eq_true, decide_eq_true_eq] at p
      exact p.2
    have p := ih (n-10) (by omega) (by omega)
    have q := balance false (n := n) (by omega)
    simp at q
    omega

theorem quality_all (n : Nat) : quality n (total n (placement true n)) := by
  by_cases h : n < 42
  · rw [basic h]
    have p := small_ok n h
    simp only [validSmall, Bool.and_eq_true, decide_eq_true_eq] at p
    exact p.2
  have p := uncut_surplus (n-10) (by omega)
  have q := balance true (n := n) (by omega)
  simp at q
  unfold quality
  split <;> omega

/-- One explicit placement proves the uniform bound, the off-seven bound,
the zero-loss tail and the strict tail with no use of native evaluation. -/
theorem strengthened (n : Nat) : ∃ f, legal n f ∧ quality n (total n f) :=
  ⟨placement true n, legal_all n, quality_all n⟩

theorem sharp_lower (n : Nat) : ∃ f, legal n f ∧ 3*n^2 ≤ 5*total n f + 7 := by
  obtain ⟨f, ok, h, _⟩ := strengthened n
  exact ⟨f, ok, by split at h <;> omega⟩

theorem off_seven (n : Nat) (ne : n ≠ 7) :
    ∃ f, legal n f ∧ 3*n^2 ≤ 5*total n f + 5 := by
  obtain ⟨f, ok, h, _⟩ := strengthened n
  exact ⟨f, ok, by simpa [ne] using h⟩

theorem no_loss (n : Nat) (hn : 15 ≤ n) :
    ∃ f, legal n f ∧ 3*n^2 ≤ 5*total n f := by
  obtain ⟨f, ok, _, h, _⟩ := strengthened n
  exact ⟨f, ok, h hn⟩

theorem strict_surplus (n : Nat) (hn : 21 ≤ n) :
    ∃ f, legal n f ∧ 3*n^2+2 ≤ 5*total n f := by
  obtain ⟨f, ok, _, _, h⟩ := strengthened n
  exact ⟨f, ok, h hn⟩

theorem seven_exact :
    (∃ f, legal 7 f ∧ total 7 f = 28) ∧ (∀ f, legal 7 f → total 7 f ≤ 28) := by
  obtain ⟨f, ok, h⟩ := sharp_lower 7
  have k := SevenBound.upper ok
  exact ⟨⟨f, ok, by omega⟩, fun _ v => SevenBound.upper v⟩

/-- A uniform bound with deficit p/q holds exactly when 5p ≥ 7q.
Using products rather than fractions avoids any division or rounding. -/
theorem best_constant (p q : Nat) (hq : 1 ≤ q) :
    (∀ n, 1 ≤ n → ∃ f, legal n f ∧ 3*n^2*q ≤ 5*total n f*q + 5*p) ↔ 7*q ≤ 5*p := by
  constructor
  · exact SevenBound.sharp_fraction p q hq
  · intro h n _
    obtain ⟨f, ok, count⟩ := sharp_lower n
    have c := Nat.mul_le_mul_right q count
    rw [Nat.add_mul] at c
    exact ⟨f, ok, by omega⟩

end GuardStrips.Rings.Optimal
