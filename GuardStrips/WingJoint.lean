import GuardStrips.WingPrice

/-! # Simultaneous use of the two one-sided injections

The left test and all right cases from offset seven onwards have
disjoint images: the range cut is between offsets three and four.
At the only two critical source offsets, zero stripe bits exclude
a common target. No further separation is assumed.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Normal Hall
variable {n : Nat} {f : Field} {p q : Point}

private theorem far_left (m : p ∈ cells n) (d : delta n p ≤ -4) : subHalo false (pack n p) := by
  rw [delta_eq m] at d
  intro i j
  have e : (haloPoint (pack n p) i j).1 ≤ (haloPoint (pack n p) i j).2 := by
    simp only [haloPoint]
    omega
  unfold subAt
  rw [left_stripe _ _ e]
  exact Nat.le_refl _

private theorem far_right (m : p ∈ cells n) (d : 9 ≤ delta n p) : subHalo true (pack n p) := by
  rw [delta_eq m] at d
  intro i j
  have e : (haloPoint (pack n p) i j).2+5 ≤ (haloPoint (pack n p) i j).1 := by
    simp only [haloPoint]
    omega
  unfold subAt
  rw [right_stripe _ _ e]
  exact Nat.le_refl _

theorem left_phase (m : p ∈ plus n f) (r : regular n p) :
    usable false n p ↔ leftRule (delta n p) (phase n p) := by
  have e : p ∈ cells n := change_mem (List.mem_append.mpr (.inl m))
  by_cases l : delta n p ≤ -4
  · exact iff_of_true ⟨r,by simp [wing]; omega,far_left e l⟩ (.inl (by omega))
  by_cases h : 9 ≤ delta n p
  · simp only [usable,wing,Bool.false_eq_true,ite_false,leftRule]
    omega
  have a := (table m r (by omega) (by omega)).2.1
  simp only [usable,wing,Bool.false_eq_true,ite_false,a,r,true_and,leftRule]
  omega

theorem right_phase (m : p ∈ plus n f) (r : regular n p) :
    usable true n p ↔ rightRule (delta n p) (phase n p) := by
  have e : p ∈ cells n := change_mem (List.mem_append.mpr (.inl m))
  by_cases h : 9 ≤ delta n p
  · exact iff_of_true ⟨r,by simp [wing]; omega,far_right e h⟩ (.inl (by omega))
  by_cases l : delta n p ≤ -4
  · simp only [usable,wing,ite_true,rightRule]
    omega
  have a := (table m r (by omega) (by omega)).2.2
  simp only [usable,wing,ite_true,a,r,true_and,rightRule]
  omega

private theorem coords (m : p ∈ plus n f) (r : regular n p) (e : q ∈ minus n f)
    (c : close p q) :
    delta n p = ((pack n p).1 : Int) - (pack n p).2 ∧
    delta n q = ((pack n q).1 : Int) - (pack n q).2 ∧ close (pack n p) (pack n q) := by
  have a : p ∈ cells n := change_mem (List.mem_append.mpr (.inl m))
  have b : q ∈ cells n := change_mem (List.mem_append.mpr (.inr e))
  exact ⟨delta_eq a,delta_eq b,pack_close a r b c⟩

theorem left_range (m : p ∈ plus n f) (r : regular n p) (e : q ∈ minus n f)
    (l : leftRule (delta n p) (phase n p)) (c : pays false n p q) :
    delta n q ≤ 3 := by
  obtain ⟨a,b,t⟩ := coords m r e c.1
  have v := delta_step (n:=n) c.1
  have s := c.2
  change Diagonal.stripe (pack n q).1 (pack n q).2 = 1 at s
  unfold leftRule phase at l
  unfold close at t
  by_cases d : delta n p < 0
  · omega
  unfold Diagonal.stripe at s
  split at s <;> first | omega | split at s <;> omega

theorem right_range (m : p ∈ plus n f) (r : regular n p) (e : q ∈ minus n f)
    (d : 7 ≤ delta n p) (h : rightRule (delta n p) (phase n p)) (c : pays true n p q) :
    4 ≤ delta n q := by
  obtain ⟨a,b,t⟩ := coords m r e c.1
  have v := delta_step (n:=n) c.1
  have s := c.2
  change Diagonal.stripe (pack n q).2 (pack n q).1 = 1 at s
  unfold rightRule phase at h
  unfold close at t
  by_cases high : 8 ≤ delta n p
  · omega
  unfold Diagonal.stripe at s
  split at s <;> first | omega | split at s <;> omega

def chosen (n : Nat) (p : Point) := regular n p ∧ routed (delta n p) (phase n p)

theorem joint (hn : 20 ≤ n) (ok : legal n f) :
    ∃ J : Point → Point,
      (∀ p ∈ plus n f, chosen n p → J p ∈ minus n f ∧ close p (J p) ∧
        (delta n p ≤ 0 → delta n (J p) ≤ 3) ∧ (7 ≤ delta n p → 4 ≤ delta n (J p))) ∧
      (∀ p ∈ plus n f, chosen n p → ∀ q ∈ plus n f, chosen n q → J p = J q → p=q) := by
  obtain ⟨L,la,li⟩ := usable_matching hn ok false
  obtain ⟨R,ra,ri⟩ := usable_matching hn ok true
  let J := fun p => if delta n p ≤ 0 then L p else R p
  have left {p} (m : p ∈ plus n f) (u : chosen n p) (d : delta n p ≤ 0) :
      usable false n p := (left_phase m u.1).mpr (u.2.resolve_right (by rintro ⟨z,_⟩; omega))
  have right {p} (m : p ∈ plus n f) (u : chosen n p) (d : ¬delta n p ≤ 0) :
      7 ≤ delta n p ∧ usable true n p := by
    obtain ⟨l,h⟩ := u.2.resolve_left (by unfold leftRule;omega)
    exact ⟨l,(right_phase m u.1).mpr h⟩
  have valid (p : Point) (m : p ∈ plus n f) (u : chosen n p) :
      J p ∈ minus n f ∧ close p (J p) ∧
      (delta n p ≤ 0 → delta n (J p) ≤ 3) ∧ (7 ≤ delta n p → 4 ≤ delta n (J p)) := by
    unfold J
    split
    · rename_i d
      have g := left m u d
      obtain ⟨e,c⟩ := la p m g
      exact ⟨e,c.1,fun _ => left_range m u.1 e ((left_phase m u.1).mp g) c,by omega⟩
    · rename_i d
      obtain ⟨s,g⟩ := right m u d
      obtain ⟨e,c⟩ := ra p m g
      exact ⟨e,c.1,by omega,fun _ => right_range m u.1 e s ((right_phase m u.1).mp g) c⟩
  refine ⟨J,valid,?_⟩
  intro p m u q e v eq
  have a := (valid p m u).2.2
  have b := (valid q e v).2.2
  rw [eq] at a
  unfold J at eq
  split at eq <;> rename_i d <;> split at eq <;> rename_i k
  · exact li p m (left m u d) q e (left e v k) eq
  · have := (right e v k).1; omega
  · have := (right m u d).1; omega
  · exact ri p m (right m u d).2 q e (right e v k).2 eq

end GuardStrips.SquareHall.Wing
