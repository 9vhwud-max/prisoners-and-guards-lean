import GuardStrips.Blank
import GuardStrips.Transfer

/-!
Uniform bounds on the *residual* score. After subtracting the population
of the last pair, imposing a reachable pair costs at most one column.
No exhaustive search or assumptions on the height occur here.
-/
namespace GuardStrips

variable {h k s : Nat} {u : Bool} {a b : Col h}

theorem pop_le (c : Col h) : pop c ≤ h := by
  unfold pop
  exact Nat.le_trans List.countP_le_length (by simp)

theorem weaken {c : Col h} {xs : Board h} (ok : checkFrom (some c) xs) :
    checkFrom (some (blank h)) xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨good_blank_right ok.1, ok.2⟩

theorem empty_checks (h k : Nat) (r : Option (Col h)) :
    checkFrom r (List.replicate k (blank h)) := by
  induction k generalizing r with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨good_blank _ _, ih _⟩

/-- The anchor at width k+2: the best score with two all-guard end columns. -/
def anchor (h k : Nat) : Nat :=
  ((read (layer h k) (blank h) (blank h)).getD (0,false)).1

theorem anchor_spec (h k : Nat) :
    (∀ x, Pending k (blank h) (blank h) x → score x ≤ anchor h k) ∧
    ∃ x, Pending k (blank h) (blank h) x ∧ score x = anchor h k := by
  have p := layer_spec k (blank h) (blank h)
  unfold anchor
  cases e : read (layer h k) (blank h) (blank h) with
  | none =>
    rw [e] at p
    let ys := List.replicate k (blank h)
    exact False.elim (p (blank h :: blank h :: ys)
      ⟨ys, rfl, List.length_replicate, good_blank _ _, empty_checks h k _⟩)
  | some v =>
    rw [e] at p
    obtain ⟨ub, x, ok, sc, _⟩ := p
    exact ⟨ub, x, ok, sc⟩

theorem anchor_mono (h : Nat) {i j : Nat} (le : i ≤ j) : anchor h i ≤ anchor h j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    obtain ⟨_, ⟨ys, rfl, len, ok⟩, sc⟩ := (anchor_spec h j).2
    have hh := (anchor_spec h (j+1)).1 (blank h :: blank h :: blank h :: ys)
      ⟨blank h :: ys, rfl, by simp [len], good_blank _ _, ok⟩
    simp only [score, pop_blank, Nat.zero_add] at hh sc
    change anchor h i ≤ anchor h (j+1)
    omega

/-- Subtracting the two compulsory columns yields a score in the same
interval of width h for every reachable pair. -/
theorem residual_bounds (hk : 1 ≤ k)
    (e : read (layer h k) a b = some (s,u)) :
    anchor h k + pop a + pop b ≤ s + h ∧ s ≤ anchor h k + pop a + pop b := by
  have p := layer_spec k a b
  rw [e] at p
  obtain ⟨ub, _, ⟨xs, rfl, len, ok⟩, sc, _⟩ := p
  constructor
  · -- Replace the third column from the end by a guard column. This
    -- protects both the untouched prefix and the prescribed last pair.
    obtain ⟨_, ⟨ys, rfl, n, valid⟩, ref⟩ := (anchor_spec h k).2
    cases xs with
    | nil => simp at len; omega
    | cons c cs =>
      cases ys with
      | nil => simp at n; omega
      | cons d ds =>
        have gate : good (some (blank h)) a (some b) = true :=
          good_blank_left (a := c) ok.1
        have tail : checkFrom (some (blank h)) ds := weaken (c := d) valid.2.2
        have bound := ub (b :: a :: blank h :: ds)
          ⟨blank h :: ds, rfl, n, gate, good_blank _ _, tail⟩
        simp only [score, pop_blank, Nat.zero_add] at ref bound
        have := pop_le d
        omega
  · -- Removing the two prescribed populations can only help the rest.
    have bound := (anchor_spec h k).1 (blank h :: blank h :: xs)
      ⟨xs, rfl, len, good_blank _ _, weaken (c := a) ok.2⟩
    simp only [score, pop_blank, Nat.zero_add] at sc bound
    omega

theorem terminal_exists (h k : Nat) : ∃ s u, finish (layer h k) = some (s,u) := by
  have spec := finish_spec h k
  cases e : finish (layer h k) with
  | none =>
    rw [e] at spec
    exact False.elim (spec (List.replicate (k+2) (blank h))
      ⟨List.length_replicate, empty_checks h (k+2) _⟩)
  | some v => exact ⟨v.1, v.2, rfl⟩

end GuardStrips
