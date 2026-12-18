import GuardStrips.SquareHallLaw
import GuardStrips.Capacity

/-! Hall's inequalities are forced by maximal population.
Choosing the optimum closest to a prescribed legal reference
forces strict inequalities for every nonempty subset. -/
namespace GuardStrips.SquareHall
open Rings Hall
set_option maxHeartbeats 1000000

variable {n : Nat} {f g : Field}

private theorem select_eq {a b : Point → Bool} {p : Point → Prop}
    (eq : ∀ q ∈ cells n, a q = true ↔ b q = true ∧ p q) :
    (cells n).filter a = select ((cells n).filter b) p := by
  unfold select
  rw [List.filter_filter]
  apply List.filter_congr
  intro q hq
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq q hq,and_comm]

theorem extras_splice (n : Nat) (f g : Field) (u : Point → Prop) :
    extras n (splice n f g u) g =
      select (extras n f g) (fun q => ¬near (holes n f g) close u q) := by
  apply select_eq
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := cells_mem.mp h
  simp only at hx hy
  simp only [decide_eq_true_eq]
  have A := @holes_mem n f g (x,y)
  have B := @extras_mem n f g (x,y)
  simp only [hx,hy,true_and] at A B
  unfold splice
  split <;> (try split) <;> grind

theorem holes_splice (n : Nat) (f g : Field) (u : Point → Prop) :
    holes n (splice n f g u) g = select (holes n f g) (fun q => ¬u q) := by
  apply select_eq
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := cells_mem.mp h
  simp only at hx hy
  simp only [decide_eq_true_eq]
  have A := @holes_mem n f g (x,y)
  have B := @extras_mem n f g (x,y)
  simp only [hx,hy,true_and] at A B
  unfold splice
  split <;> (try split) <;> grind

theorem splice_count (ok : legal n f) (refok : legal n g) (u : Point → Prop) :
    total n (splice n f g u) + count (extras n f g) (near (holes n f g) close u) =
      total n f + count (holes n f g) u := by
  have a := balance ok refok
  have b := balance (splice_legal ok refok u) refok
  rw [extras_splice,holes_splice] at b
  have c := count_complement (holes n f g) u
  have d := count_complement (extras n f g) (near (holes n f g) close u)
  unfold count at *
  omega

/-- The deficiency bound works for any board, not just an optimizer. -/
theorem condition (n : Nat) (hn : 1 ≤ n) (f g : Field) (ok : legal n f) (refok : legal n g) :
    Condition (holes n f g) (extras n f g) close (Digits.square n - total n f) := by
  intro u
  have := (exact_square n hn).1 _ (splice_legal ok refok u)
  have := splice_count ok refok u
  omega

theorem optimal_condition (hn : 1 ≤ n) (ok : legal n f) (refok : legal n g)
    (opt : total n f = Digits.square n) :
    Condition (holes n f g) (extras n f g) close 0 := by
  simpa only [opt,Nat.sub_self] using condition n hn f g ok refok

theorem strict_of_closest (hn : 1 ≤ n) (ok : legal n f) (refok : legal n g)
    (opt : total n f = Digits.square n) (best : Closest n f g) :
    Strict n f g := by
  intro u pos
  have b := splice_count ok refok u
  have e := (exact_square n hn).1 _ (splice_legal ok refok u)
  by_cases tie : total n (splice n f g u) = total n f
  · have low := best _ (splice_legal ok refok u) tie
    rw [extras_splice] at low
    have := count_complement (extras n f g) (near (holes n f g) close u)
    unfold count at *
    omega
  omega

private theorem minimize (n : Nat) (g : Field) (k : Nat) (f : Field)
    (ok : legal n f) (opt : total n f = Digits.square n) (hk : (extras n f g).length = k) :
    ∃ h, legal n h ∧ total n h = Digits.square n ∧ Closest n h g := by
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    by_cases best : Closest n f g
    · exact ⟨f,ok,opt,best⟩
    unfold Closest at best
    simp only [Classical.not_forall,Nat.not_le] at best
    obtain ⟨b,v,eq,lt⟩ := best
    exact ih _ (hk ▸ lt) b v (eq.trans opt) rfl

/-- Tie breaking is done separately for each reference; this is not a
claim that one optimizer works simultaneously against all references. -/
theorem strict_exists (n : Nat) (hn : 1 ≤ n) (g : Field) (refok : legal n g) :
    ∃ f, legal n f ∧ total n f = Digits.square n ∧ Closest n f g ∧ Strict n f g := by
  obtain ⟨f,ok,opt⟩ := (exact_square n hn).2
  obtain ⟨h,v,eq,best⟩ := minimize n g _ f ok opt rfl
  exact ⟨h,v,eq,best,strict_of_closest hn v refok eq best⟩

end GuardStrips.SquareHall
