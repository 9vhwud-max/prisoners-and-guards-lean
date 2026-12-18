import GuardStrips.Terminal
import GuardStrips.Corner

/-!
# Reachability of terminal checkerboards

Colour is forgotten. A path of ordinary single insertions suffices,
and all intermediate boards must be valid. The final gap theorem is
stated directly for the square optimum, not for a surrogate density.
-/
namespace GuardStrips.Terminal

open Rings

inductive Reachable (w h : Nat) : Field → Prop
  | start (f : Field) (empty : ∀ p, inside w h p → f p.1 p.2 = 0) :
      Reachable w h f
  | add {f g : Field} (before : Reachable w h f) (p : Point) (hp : inside w h p)
      (guard : f p.1 p.2 = 0) (legal : ValidField w h g)
      (edit : ∀ t, inside w h t → g t.1 t.2 = f t.1 t.2 + delta p t.1 t.2) :
      Reachable w h g

variable {w h n : Nat} {f g : Field}

private theorem less (l : List Nat) (a b : Nat → Nat) (e : ∀ i, a i ≤ b i) :
    (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (e i) ih

theorem hereditary (ok : ValidField w h g) (e : ∀ i j, f i j ≤ g i j) :
    ValidField w h f := by
  intro p hp
  have count : box w h f p ≤ box w h g p := by
    apply less
    intro j
    apply less
    intro i
    exact e i j
  have cell := e p.1 p.2
  rcases ok p hp with z | ⟨o,b⟩
  · exact Or.inl (by omega)
  by_cases z : f p.1 p.2 = 0
  · exact Or.inl z
  exact Or.inr ⟨by omega,Nat.le_trans count b⟩

private def rank (w : Nat) (p : Point) := w*p.2+p.1

private theorem earlier {p : Point} (hp : inside w h p) (d : p.2 < n) :
    rank w p < w*n := by
  have e := Nat.mul_le_mul_left w (show p.2+1 ≤ n from d)
  rw [Nat.mul_succ] at e
  have := hp.1
  unfold rank
  omega

private theorem unique {p q : Point} (hp : inside w h p) (hq : inside w h q)
    (e : rank w p = rank w q) : p = q := by
  have row : p.2 = q.2 := by
    by_cases lo : p.2 < q.2
    · have a := earlier hp lo
      rw [e,rank] at a
      omega
    by_cases hi : q.2 < p.2
    · have a := earlier hq hi
      rw [← e,rank] at a
      omega
    omega
  apply Prod.ext _ row
  unfold rank at e
  rw [row] at e
  omega

private theorem reachable_below (k : Nat) (ok : ValidField w h f)
    (done : ∀ p, inside w h p → f p.1 p.2 ≠ 0 → rank w p < k) :
    Reachable w h f := by
  induction k generalizing f with
  | zero =>
    apply Reachable.start
    intro p hp
    by_cases z : f p.1 p.2 = 0
    · exact z
    have := done p hp z
    omega
  | succ k ih =>
    by_cases final : ∃ u, inside w h u ∧ f u.1 u.2 ≠ 0 ∧ rank w u = k
    · obtain ⟨u, hu, occupied, last⟩ := final
      let old : Field := fun i j => if (i,j)=u then 0 else f i j
      have valid : ValidField w h old := hereditary ok (by intro i j; unfold old; split <;> omega)
      have path : Reachable w h old := by
        apply ih valid
        intro p hp here
        have ne : p ≠ u := by
          rintro rfl
          simp [old] at here
        have cell : f p.1 p.2 ≠ 0 := by simpa [old,ne] using here
        have a := done p hp cell
        have b : rank w p ≠ rank w u := fun e => ne (unique hp hu e)
        omega
      refine Reachable.add path u hu (by simp [old]) ok ?_
      intro p _
      by_cases e : p=u
      · subst p
        have full : f u.1 u.2 = 1 := (ok u hu).resolve_left occupied |>.1
        simp [delta,old,full]
      · simp [old,delta,e]
    · apply ih ok
      intro p hp pos
      have a := done p hp pos
      have b : rank w p ≠ k := fun e => final ⟨p,hp,pos,e⟩
      omega

/-- Ignoring player colours, every valid configuration can be reached
by a play using only the first game rule. -/
theorem valid_reachable (ok : ValidField w h f) : Reachable w h f :=
  reachable_below (w*h) ok (fun _ hp _ => earlier hp hp.2)

/-- Both checkerboard phases can actually occur as terminal positions. -/
theorem reachable_terminal (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    Reachable w h (checker c) ∧ ValidField w h (checker c) ∧
    ¬ ruleI w h (checker c) ∧ ¬ ruleII w h (checker c) ∧
    ∃ g, ValidField w h g ∧ population w h (checker c) < population w h g :=
  ⟨valid_reachable (checker_legal hw hh c),terminal_not_maximum hw hh c⟩

theorem square_strict (hn : 4 ≤ n) (c : Nat) :
    total n (checker c) < Digits.square n := by
  obtain ⟨g, legalG, better⟩ := checker_not_maximum hn hn c
  have upper := (exact_square n (by omega)).1 _ ((square_model n g).mp legalG)
  exact Nat.lt_of_lt_of_le better upper

/-- The gap between these terminal boards and the optimum is at least
one tenth the area from side 37 on. -/
theorem square_gap (hn : 37 ≤ n) (c : Nat) :
    10*total n (checker c) + n^2 ≤ 10*Digits.square n := by
  have lo := Corner.linear_surplus n (by omega)
  have hi : 2 * total n (checker c) ≤ n*n + 1 := checker_bound n n c
  rw [← Nat.pow_two] at hi
  omega

end GuardStrips.Terminal
