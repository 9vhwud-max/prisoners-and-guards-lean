import GuardStrips.ExtensionJoined
import GuardStrips.Corner

/-! A surface-sized bound on non-tight 4-by-5 windows of every optimal
ordinary square, without any arm hypothesis. All old sites survive in
the specified (n+2)-periodic extension, including at the four corners. -/

namespace GuardStrips.Extension
open Rings

structure Embeds (n : Nat) (f : Field) (g : Rigid.Grid) : Prop where
  bin : Rigid.Binary g
  ok : Rigid.Law g
  px : Rigid.PX g (n+2)
  py : Rigid.PY g (n+2)
  keep : ∀ x y, x < n → y < n → g (y+1) (x+1) = f x y
  count : Rigid.total (n+2) (n+2) g = total n f + 2*n + 2

theorem embedding_exists (n : Nat) (hn : 2 ≤ n) (f : Field) (hf : legal n f) :
    ∃ g, Embeds n f g := by
  by_cases he : n%2=0
  · obtain ⟨a,ha⟩ := choose_corner hn hf
    refine ⟨joined n f a,joined_binary hf a,joined_law hn he hf ha,
      joined_px n f a,joined_py n f a,?_,?_⟩
    · intro x y hx hy
      simp [joined,original_cell f hx hy,cap_old hx]
    · rw [joined_count hf]; omega
  · refine ⟨extend n f,binary hf,law hn hf,px n f,py n f,
      fun _ _ hx hy => original_cell f hx hy,?_⟩
    rw [extend_count hf]
    omega

def slackSum (n : Nat) (g : Rigid.Grid) : Nat :=
  Rigid.total (n+2) (n+2) (fun i j => Rigid.slack (Rigid.window g i j))

def positiveCount (n : Nat) (g : Rigid.Grid) : Nat :=
  Rigid.total (n+2) (n+2) (fun i j => if 0 < Rigid.slack (Rigid.window g i j) then 1 else 0)

theorem positive_le_sum (n : Nat) (g : Rigid.Grid) :
    positiveCount n g ≤ slackSum n g := by
  have mono (m : Nat) (a b : Nat → Nat) (h : ∀ i, a i ≤ b i) : Rigid.sum m a ≤ Rigid.sum m b := by
    induction m with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      simpa [Rigid.sum,List.range_succ] using Nat.add_le_add ih (h m)
  unfold positiveCount slackSum Rigid.total
  apply mono
  intro i
  apply mono
  intro j
  dsimp only
  split <;> omega

theorem square_balance {n : Nat} {f : Field} {g : Rigid.Grid} (e : Embeds n f g) :
    slackSum n g + 1040*total n f = 208*(3*n^2 + 2*n + 2) := by
  have eq := Rigid.balance e.bin e.ok e.px e.py
  rw [e.count,Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at eq
  unfold slackSum
  rw [Nat.pow_two]
  omega

theorem optimal_sparse (n : Nat) (hn : 20 ≤ n) (f : Field) (hf : legal n f)
    (opt : total n f = Digits.square n) :
    ∃ g, Embeds n f g ∧ positiveCount n g ≤ slackSum n g ∧ slackSum n g ≤ 208*(n+36) := by
  obtain ⟨g,e⟩ := embedding_exists n (by omega) f hf
  refine ⟨g,e,positive_le_sum _ _,?_⟩
  have := square_balance e
  have := Corner.linear_surplus n hn
  omega

/-- Integer form of vanishing density. The threshold is uniform in the board. -/
theorem sparse_limit (c : Nat) : ∃ N, ∀ n, N ≤ n → ∀ f, legal n f →
    total n f = Digits.square n →
    ∃ g, Embeds n f g ∧ c * positiveCount n g ≤ n^2 ∧ c * slackSum n g ≤ n^2 := by
  refine ⟨36 + c*416,?_⟩
  intro n hn f hf opt
  obtain ⟨g,e,u,v⟩ := optimal_sparse n (by omega) f hf opt
  have h : slackSum n g ≤ 416*n := by omega
  have k := Nat.mul_le_mul_left c h
  rw [← Nat.mul_assoc] at k
  have bound := Nat.le_trans k (Nat.mul_le_mul_right n (show c*416 ≤ n by omega))
  rw [← Nat.pow_two] at bound
  exact ⟨g,e,Nat.le_trans (Nat.mul_le_mul_left c u) bound,bound⟩

end GuardStrips.Extension
