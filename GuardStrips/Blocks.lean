import GuardStrips.Census
import GuardStrips.Six

namespace GuardStrips.Exact

/-- Exact population and exact number of maximizers, for all widths ≥ 6. -/
theorem six_census (n : Nat) (hn : 6 ≤ n) :
    Census 6 n (11*n / 3) (prediction n) := by
  have hc := census_of_close (h := 6) (k := n-2) (answer_formula n hn)
  rwa [show n-2+2 = n by omega] at hc

theorem six_long (n : Nat) (hn : 9 ≤ n) : Census 6 n (11*n / 3) (count n) := by
  simpa [prediction, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega]
    using six_census n (by omega)

theorem six_triples (k : Nat) (hk : 3 ≤ k) : Census 6 (3*k) (11*k) (2^k) := by
  simpa only [count_multiple, show 11*(3*k)/3 = 11*k by omega]
    using six_long (3*k) (by omega)

theorem six_plus_one (k : Nat) (hk : 3 ≤ k) :
    Census 6 (3*k+1) (11*k+3) (2^(k-2) * (9*k^2 + 31*k + 32)) := by
  simpa only [count_one, show 11*(3*k+1)/3 = 11*k+3 by omega]
    using six_long (3*k+1) (by omega)

theorem six_plus_two (k : Nat) (hk : 3 ≤ k) :
    Census 6 (3*k+2) (11*k+7) (2^k * (3*k + 4)) := by
  simpa only [count_two, show 11*(3*k+2)/3 = 11*k+7 by omega]
    using six_long (3*k+2) (by omega)

/-- Bit zero is the top row. In each block the middle mask is either
37 or 41. Its two neighbours are both 45. -/
def block (b : Col 6) (xs : Board 6) : Board 6 := 45 :: b :: 45 :: xs

def family : Nat → List (Board 6)
  | 0 => [[]]
  | k+1 => (family k).map (block 37) ++ (family k).map (block 41)

theorem family_size (k : Nat) : (family k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [family, List.length_append, List.length_map, ih, Nat.two_pow_succ]

theorem family_nodup (k : Nat) : (family k).Nodup := by
  induction k with
  | zero => simp [family]
  | succ k ih =>
    have inj (b : Col 6) : ((family k).map (block b)).Nodup := by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun d e => d (by simpa [block] using e)) ih
    refine List.nodup_append.mpr ⟨inj _, inj _, ?_⟩
    intro x hx y hy
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hy
    simp [block, show (37 : Col 6) ≠ 41 by decide]

/-- The induction invariant allows an additional boundary column of
mask 45 on either side of a join. -/
def Ready (k : Nat) (x : Board 6) : Prop :=
  x.length = 3*k ∧ score x = 11*k ∧
  (x.head? = none ∨ x.head? = some 45) ∧
  checkFrom none x ∧ checkFrom (some 45) x

theorem extend_ready {k : Nat} {x : Board 6} (hx : Ready k x)
    {b : Col 6} (hb : b = 37 ∨ b = 41) : Ready (k+1) (block b x) := by
  obtain ⟨len, sc, hd, _, valid⟩ := hx
  have weight : pop (45 : Col 6) = 4 ∧ pop b = 3 := by
    rcases hb with rfl | rfl <;> decide
  have ok : good (some b) 45 none = true ∧ good (some b) 45 (some 45) = true ∧
      good (some 45) b (some 45) = true ∧ good x.head? 45 (some b) = true := by
    rcases hd with h | h <;> rw [h] <;> rcases hb with rfl | rfl <;> decide
  refine ⟨?_, ?_, Or.inr rfl, ?_, ?_⟩
  · simp only [block, List.length_cons]; omega
  · simp only [block, score, sc, weight.1, weight.2]; omega
  · exact ⟨ok.1, ok.2.2.1, ok.2.2.2, valid⟩
  · exact ⟨ok.2.1, ok.2.2.1, ok.2.2.2, valid⟩

theorem family_ready {k : Nat} {x : Board 6} (hx : x ∈ family k) : Ready k x := by
  induction k generalizing x with
  | zero =>
    simp only [family, List.mem_singleton] at hx
    subst x
    exact ⟨rfl, rfl, Or.inl rfl, trivial, trivial⟩
  | succ k ih =>
    rw [family, List.mem_append] at hx
    rcases hx with left | right
    · obtain ⟨xs, h, rfl⟩ := List.mem_map.mp left
      exact extend_ready (ih h) (.inl rfl)
    · obtain ⟨xs, h, rfl⟩ := List.mem_map.mp right
      exact extend_ready (ih h) (.inr rfl)

/-- Every optimum at width 3k is a concatenation of the two blocks,
and every such concatenation is optimal. -/
theorem classification (k : Nat) (hk : 3 ≤ k) (x : Board 6) :
    Valid (3*k) x ∧ score x = 11*k ↔ x ∈ family k := by
  have sound {y : Board 6} (hy : y ∈ family k) : Valid (3*k) y ∧ score y = 11*k := by
    obtain ⟨len, sc, _, ok, _⟩ := family_ready hy
    exact ⟨⟨len, ok⟩, sc⟩
  refine ⟨?_, sound⟩
  intro opt
  obtain ⟨_, xs, _, len, _, mem⟩ := six_triples k hk
  apply Classical.byContradiction
  intro missing
  have nd := List.nodup_cons.mpr ⟨missing, family_nodup k⟩
  have sub : x :: family k ⊆ xs := by
    intro y hy
    apply (mem y).mpr
    rcases List.mem_cons.mp hy with eq | h
    · exact eq.symm ▸ opt
    · exact sound h
  have bad := nd.length_le_of_subset sub
  rw [List.length_cons, family_size, len] at bad
  omega

end GuardStrips.Exact
