import GuardStrips.BulkCut

/-! From low area discrepancy to confinement to an asymptotically
thin diagonal belt, with only a sublinear population loss. No a priori
macroscopic regularity of the optimizer is assumed in the finite bound. -/
namespace GuardStrips.SquareHall
open Rings Arms Hall

def SmallArea (a : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n, N ≤ n → c * a n ≤ n*n

def Near (F : Nat → Field) : Prop :=
  (∀ n, 20 ≤ n → legal n (F n)) ∧ Small (fun n => Digits.square n - total n (F n))

theorem root_compress (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    let a := Nat.sqrt (plus n f).length
    ∃ g, legal n g ∧ Belt n (21+8*a) g ∧ total n f ≤ total n g + a := by
  let a := Nat.sqrt (plus n f).length
  obtain ⟨g,h,b,p⟩ := compress hn ok (a+1) (by omega)
  rw [show 13+8*(a+1)=21+8*a by omega] at b
  have t : (plus n f).length < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  refine ⟨g,h,b,?_⟩
  change total n f ≤ total n g+a
  apply Nat.le_of_not_gt
  intro no
  have := Nat.mul_le_mul_left (a+1) (show a+1 ≤ total n f-total n g by omega)
  omega

theorem small_root {a : Nat → Nat} (h : SmallArea a) : Small (fun n => Nat.sqrt (a n)) := by
  intro c
  obtain ⟨N,H⟩ := h (c*c)
  refine ⟨N,?_⟩
  intro n hn
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [Nat.mul_mul_mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sqrt_le _)) (H n hn)

theorem thin_of_sparse (F : Nat → Field) (h : Near F)
    (s : SmallArea (fun n => (plus n (F n)).length)) :
    ∃ G w, Near G ∧ Small w ∧ ∀ n, 20 ≤ n → Belt n (w n) (G n) := by
  let a n := Nat.sqrt (plus n (F n)).length
  have ah : Small a := small_root s
  have ex (n : Nat) : ∃ g, 20 ≤ n → legal n g ∧ Belt n (21+8*a n) g ∧
      total n (F n) ≤ total n g + a n := by
    by_cases hn : 20 ≤ n
    · obtain ⟨g,hg⟩ := root_compress n hn _ (h.1 n hn)
      exact ⟨g,fun _ => hg⟩
    exact ⟨F n,fun e => False.elim (hn e)⟩
  let G n := Classical.choose (ex n)
  have good (n : Nat) (hn : 20 ≤ n) :
      legal n (G n) ∧ Belt n (21+8*a n) (G n) ∧ total n (F n) ≤ total n (G n)+a n :=
    Classical.choose_spec (ex n) hn
  refine ⟨G,fun n => 21+8*a n,⟨fun n hn => (good n hn).1,?_⟩,
    small_dom ah 21 8 (fun _ _ => Nat.le_refl _),fun n hn => (good n hn).2.1⟩
  refine small_dom (add_small h.2 ah) 0 1 ?_
  intro n hn
  have := (good n hn).2.2
  omega

theorem sparse_of_thin (F : Nat → Field) (w : Nat → Nat) (h : Small w)
    (belt : ∀ n, 20 ≤ n → Belt n (w n) (F n)) :
    SmallArea (fun n => (plus n (F n)).length+(minus n (F n)).length) := by
  have s : Small (fun n => 4*w n+2) := small_dom h 2 4 (fun n _ => by omega)
  intro c
  obtain ⟨N,H⟩ := s c
  refine ⟨20+N,?_⟩
  intro n hn
  have b := Nat.mul_le_mul_left c (belt_count (belt n (by omega)))
  rw [← Nat.mul_assoc] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (H n (by omega)))

/-- Equivalence of two structural conjectures, not a claim that either holds. -/
theorem confinement_iff :
    (∃ F, Near F ∧ SmallArea (fun n => (plus n (F n)).length+(minus n (F n)).length)) ↔
    (∃ G w, Near G ∧ Small w ∧ ∀ n, 20 ≤ n → Belt n (w n) (G n)) := by
  constructor
  · rintro ⟨F,h,s⟩
    apply thin_of_sparse F h
    intro c
    obtain ⟨N,H⟩ := s c
    exact ⟨N,fun n hn => Nat.le_trans (Nat.mul_le_mul_left c
      (Nat.le_add_right _ (minus n (F n)).length)) (H n hn)⟩
  · rintro ⟨G,w,h,s,b⟩
    exact ⟨G,h,sparse_of_thin G w s b⟩

/-- If a linear gain is impossible for every sublinear belt, it also
cannot arise on any sequence with o(n^2) one-sided discrepancy. -/
theorem fifth_transfer (F : Nat → Field) (h : Near F)
    (s : SmallArea (fun n => (plus n (F n)).length))
    (thin : ∀ G w, Near G → Small w → (∀ n, 20 ≤ n → Belt n (w n) (G n)) →
      Small (fun n => total n (G n)-total n (reference n))) :
    Fifth Digits.square := by
  obtain ⟨G,w,g,v,b⟩ := thin_of_sparse F h s
  apply fifth_squeeze _ _ (add_small g.2 (thin G w g v b)) 0 5
  intro n hn
  have a := BandRepair.repaired_count n hn
  unfold reference
  exact ⟨Corner.linear_surplus n hn,by omega⟩

/-- For a fixed optimal sequence the full positive part of the gap
is counted by unpaired physical sites on the belt. -/
theorem ports_iff (F : Nat → Field) (J : Nat → Point → Point)
    (h : ∀ n, 20 ≤ n → legal n (F n)) (opt : ∀ n, 20 ≤ n → total n (F n) = Digits.square n)
    (a : ∀ n, 20 ≤ n → Routed n (F n) (J n)) :
    Fifth Digits.square ↔ Small (fun n => portsLeft n (F n) (J n)) := by
  have eq (n : Nat) (hn : 20 ≤ n) :
      5*Digits.square n + Corner.adjustment (n%20) =
        3*n^2+n+5*portsLeft n (F n) (J n) := by
    have pop := (a n hn).account hn (h n hn)
    have := opt n hn
    have := BandRepair.repaired_count n hn
    unfold reference at pop
    omega
  constructor
  · intro rate
    have small : Small (fun n => 5*Digits.square n-(3*n^2+n)) := by
      intro c
      obtain ⟨N,H⟩ := rate c
      exact ⟨N,fun n hn => (H n hn).1⟩
    refine small_dom small 6 1 ?_
    intro n hn
    have := eq n hn
    have := Corner.adjustment_le n
    omega
  · intro small
    apply fifth_squeeze _ _ small 0 5
    intro n hn
    have := eq n hn
    exact ⟨Corner.linear_surplus n hn,by omega⟩

end GuardStrips.SquareHall
