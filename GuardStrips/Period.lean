import GuardStrips.FiniteRange
import GuardStrips.Gap

/-!
At arbitrary fixed height, the full table, including uniqueness, eventually
repeats up to translation. No oracle or computation is used in the proof.
The width index for the normalized table is n+3.
-/
namespace GuardStrips

def statePairs (h : Nat) : List (Col h × Col h) :=
  (List.finRange (2^h)).flatMap fun a => (List.finRange (2^h)).map fun b => (a,b)

theorem pairs_length (h : Nat) : (statePairs h).length = 4^h := by
  have aux (l : List (Col h)) :
      (l.map (fun _ => 2^h)).sum = l.length * 2^h := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simp [statePairs, List.length_flatMap, aux, ← Nat.mul_pow]
  <;> rfl

theorem all_pairs {h : Nat} (a b : Col h) : (a,b) ∈ statePairs h := by
  simp [statePairs]

/-- Absent = 0, otherwise 1 + twice the loss of the prefix + a uniqueness bit. -/
def digit (h n : Nat) (i : Col h × Col h) : Nat :=
  match read (layer h (n+1)) i.1 i.2 with
  | none => 0
  | some (s,u) => 1 + 2*(anchor h (n+1) + pop i.1 + pop i.2 - s) + u.toNat

theorem digit_lt (h n : Nat) (i : Col h × Col h) : digit h n i < 2*h+3 := by
  unfold digit
  split
  · omega
  · rename_i s u e
    have bounds := residual_bounds (by omega) e
    cases u <;> simp [Bool.toNat] <;> omega

theorem same_digit {h i j : Nat} (le : i ≤ j) (a b : Col h)
    (eq : digit h i (a,b) = digit h j (a,b)) :
    read (layer h (j+1)) a b =
    shift (anchor h (j+1) - anchor h (i+1)) (read (layer h (i+1)) a b) := by
  have m := anchor_mono h (Nat.succ_le_succ le)
  simp only [digit] at eq
  cases x : read (layer h (i+1)) a b with
  | none =>
    cases y : read (layer h (j+1)) a b with
    | none => rfl
    | some v => rw [x, y] at eq; simp at eq; omega
  | some v =>
    obtain ⟨s,u⟩ := v
    cases y : read (layer h (j+1)) a b with
    | none => rw [x, y] at eq; simp at eq
    | some w =>
      obtain ⟨t,z⟩ := w
      have u1 := residual_bounds (by omega) x
      have u2 := residual_bounds (by omega) y
      rw [x, y] at eq
      cases u <;> cases z <;>
        simp only [shift, Option.some.injEq, Prod.mk.injEq, Bool.toNat] at eq ⊢ <;>
        simp at * <;> omega

/-- A deliberately conservative bound, valid without knowing the periods. -/
def horizon (h : Nat) := (2*h+3)^(4^h)

theorem table_period (h : Nat) :
    ∃ a p d : Nat, 1 ≤ a ∧ 0 < p ∧ a+p ≤ 1 + horizon h ∧
      ∀ k, a ≤ k → layer h (k+p) = raiseAll d (layer h k) := by
  obtain ⟨i,j,lt,hi,eq⟩ :=
    duplicate_of_bounded (statePairs h) (digit h) (2*h+3) (digit_lt h)
  rw [pairs_length] at hi
  change j ≤ horizon h at hi
  let d := anchor h (j+1) - anchor h (i+1)
  have first : layer h (i+1+(j-i)) = raiseAll d (layer h (i+1)) := by
    rw [show i+1+(j-i) = j+1 by omega]
    apply grid_ext
    intro x y
    rw [raiseAll, read_tab]
    exact same_digit (by omega) x y (eq (x,y) (all_pairs x y))
  exact ⟨i+1, j-i, d, by omega, by omega, by omega, fun _ hk => propagate first hk⟩

/-- Simultaneous eventual affine periodicity of capacity and periodicity
of uniqueness, for every fixed height. The score and flag are genuine
properties of valid boards, not just entries in the dynamic program. -/
theorem eventual_periodicity (h : Nat) :
    ∃ a p d : Nat, 3 ≤ a ∧ 0 < p ∧ a+p ≤ 3 + horizon h ∧
      ∀ n, a ≤ n → ∃ s u, Result h n s u ∧ Result h (n+p) (s+d) u := by
  obtain ⟨i,p,d,lo,hp,hi,tail⟩ := table_period h
  refine ⟨i+2,p,d,by omega,hp,by omega,?_⟩
  intro n hn
  obtain ⟨s,u,e⟩ := terminal_exists h (n-2)
  have x := finish_spec h (n-2)
  have y := finish_spec h (n-2+p)
  rw [e, show n-2+2 = n by omega] at x
  rw [tail _ (by omega), finish_shift, e, shift, show n-2+p+2 = n+p by omega] at y
  exact ⟨s,u,x,y⟩

end GuardStrips
