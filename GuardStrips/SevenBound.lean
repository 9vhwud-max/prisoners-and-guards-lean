import GuardStrips.RingLocal

/-!
A kernel-only certificate at order seven. Each of the six local inequalities
is quadratic in the cells of a 3 × 3 window. Every hypothesis uses only a
neighbourhood contained in the window. The sum under all eight symmetries
cancels every mixed term and leaves 480 times the prison population.
-/
namespace GuardStrips.Rings.SevenBound

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def w00L (p : Field) : Nat :=
  240 * (p 0 0) + 240 * (p 0 1) + 66 * (p 0 2) + 226 * (p 1 0) + 226 * (p 1 1) + 54 * (p 1 2) + 106 * (p 2 0) + 80 * (p 2 1) + 14 * (p 1 0 * p 2 1) + 14 * (p 1 1 * p 2 1) + 12 * (p 1 2 * p 2 1)
private def w00R (p : Field) : Nat :=
  40 * (p 2 0 * p 2 1)

private theorem w00 : ∀ a b c d e f g h i : Fin 2,
    (a.val = 0 ∨ (a.val = 1 ∧ 2 * (d.val + b.val + e.val) ≤ 3)) →
    (b.val = 0 ∨ (b.val = 1 ∧ 2 * (a.val + d.val + e.val + c.val + f.val) ≤ 5)) →
    (d.val = 0 ∨ (d.val = 1 ∧ 2 * (a.val + g.val + b.val + e.val + h.val) ≤ 5)) →
    (e.val = 0 ∨ (e.val = 1 ∧ 2 * (a.val + d.val + g.val + b.val + h.val + c.val + f.val + i.val) ≤ 8)) →
    240 * (a.val) + 240 * (b.val) + 66 * (c.val) + 226 * (d.val) + 226 * (e.val) + 54 * (f.val) + 106 * (g.val) + 80 * (h.val) + 14 * (d.val * h.val) + 14 * (e.val * h.val) + 12 * (f.val * h.val) ≤
    692 + (40 * (g.val * h.val)) := by
  decide +kernel

private theorem w00_apply (p : Field) (h : legal 7 p) :
    w00L p ≤ 692 + w00R p := by
  have small (i j : Nat) (hi : i < 7) (hj : j < 7) : p i j < 2 := by
    have := h i j hi hj
    omega
  apply w00
    ⟨p 0 0, small 0 0 (by decide) (by decide)⟩
    ⟨p 0 1, small 0 1 (by decide) (by decide)⟩
    ⟨p 0 2, small 0 2 (by decide) (by decide)⟩
    ⟨p 1 0, small 1 0 (by decide) (by decide)⟩
    ⟨p 1 1, small 1 1 (by decide) (by decide)⟩
    ⟨p 1 2, small 1 2 (by decide) (by decide)⟩
    ⟨p 2 0, small 2 0 (by decide) (by decide)⟩
    ⟨p 2 1, small 2 1 (by decide) (by decide)⟩
    ⟨p 2 2, small 2 2 (by decide) (by decide)⟩
  · simpa [span, around, window, pad] using h 0 0 (by decide) (by decide)
  · simpa [span, around, window, pad] using h 0 1 (by decide) (by decide)
  · simpa [span, around, window, pad] using h 1 0 (by decide) (by decide)
  · simpa [span, around, window, pad] using h 1 1 (by decide) (by decide)

private def w01L (p : Field) : Nat :=
  14 * (p 0 1) + 28 * (p 0 2) + 14 * (p 0 3) + 14 * (p 1 1) + 54 * (p 1 2) + 12 * (p 1 3) + 2 * (p 0 3 * p 1 3)
private def w01R (p : Field) : Nat :=
  14 * (p 0 1 * p 1 2) + 26 * (p 0 2 * p 1 2) + 14 * (p 0 3 * p 1 2) + 14 * (p 1 1 * p 1 2) + 12 * (p 1 2 * p 1 3)

private theorem w01 : ∀ a b c d e f g h i : Fin 2,
    (b.val = 0 ∨ (b.val = 1 ∧ 2 * (a.val + d.val + e.val + c.val + f.val) ≤ 5)) →
    (e.val = 0 ∨ (e.val = 1 ∧ 2 * (a.val + d.val + g.val + b.val + h.val + c.val + f.val + i.val) ≤ 8)) →
    14 * (a.val) + 28 * (b.val) + 14 * (c.val) + 14 * (d.val) + 54 * (e.val) + 12 * (f.val) + 2 * (c.val * f.val) ≤
    56 + (14 * (a.val * e.val) + 26 * (b.val * e.val) + 14 * (c.val * e.val) + 14 * (d.val * e.val) + 12 * (e.val * f.val)) := by
  decide +kernel

private theorem w01_apply (p : Field) (h : legal 7 p) :
    w01L p ≤ 56 + w01R p := by
  have small (i j : Nat) (hi : i < 7) (hj : j < 7) : p i j < 2 := by
    have := h i j hi hj
    omega
  apply w01
    ⟨p 0 1, small 0 1 (by decide) (by decide)⟩
    ⟨p 0 2, small 0 2 (by decide) (by decide)⟩
    ⟨p 0 3, small 0 3 (by decide) (by decide)⟩
    ⟨p 1 1, small 1 1 (by decide) (by decide)⟩
    ⟨p 1 2, small 1 2 (by decide) (by decide)⟩
    ⟨p 1 3, small 1 3 (by decide) (by decide)⟩
    ⟨p 2 1, small 2 1 (by decide) (by decide)⟩
    ⟨p 2 2, small 2 2 (by decide) (by decide)⟩
    ⟨p 2 3, small 2 3 (by decide) (by decide)⟩
  · simpa [span, around, window, pad] using h 0 2 (by decide) (by decide)
  · simpa [span, around, window, pad] using h 1 2 (by decide) (by decide)

private def w02L (p : Field) : Nat :=
  140 * (p 0 2) + 226 * (p 0 3) + 140 * (p 0 4) + 86 * (p 1 2) + 58 * (p 1 3) + 130 * (p 1 4) + 108 * (p 2 2) + 140 * (p 2 3) + 64 * (p 2 4) + 40 * (p 0 2 * p 1 2) + 14 * (p 0 3 * p 1 2) + 26 * (p 0 4 * p 1 4) + 56 * (p 1 2 * p 1 3) + 26 * (p 1 3 * p 1 4) + 50 * (p 1 3 * p 2 2) + 34 * (p 1 3 * p 2 3) + 50 * (p 1 3 * p 2 4)
private def w02R (p : Field) : Nat :=
  2 * (p 0 3 * p 1 3) + 24 * (p 1 2 * p 1 4) + 16 * (p 1 2 * p 2 3) + 16 * (p 1 4 * p 2 3) + 76 * (p 2 2 * p 2 3) + 32 * (p 2 2 * p 2 4) + 32 * (p 2 3 * p 2 4)

private theorem w02 : ∀ a b c d e f g h i : Fin 2,
    (b.val = 0 ∨ (b.val = 1 ∧ 2 * (a.val + d.val + e.val + c.val + f.val) ≤ 5)) →
    (e.val = 0 ∨ (e.val = 1 ∧ 2 * (a.val + d.val + g.val + b.val + h.val + c.val + f.val + i.val) ≤ 8)) →
    140 * (a.val) + 226 * (b.val) + 140 * (c.val) + 86 * (d.val) + 58 * (e.val) + 130 * (f.val) + 108 * (g.val) + 140 * (h.val) + 64 * (i.val) + 40 * (a.val * d.val) + 14 * (b.val * d.val) + 26 * (c.val * f.val) + 56 * (d.val * e.val) + 26 * (e.val * f.val) + 50 * (e.val * g.val) + 34 * (e.val * h.val) + 50 * (e.val * i.val) ≤
    678 + (2 * (b.val * e.val) + 24 * (d.val * f.val) + 16 * (d.val * h.val) + 16 * (f.val * h.val) + 76 * (g.val * h.val) + 32 * (g.val * i.val) + 32 * (h.val * i.val)) := by
  decide +kernel

private theorem w02_apply (p : Field) (h : legal 7 p) :
    w02L p ≤ 678 + w02R p := by
  have small (i j : Nat) (hi : i < 7) (hj : j < 7) : p i j < 2 := by
    have := h i j hi hj
    omega
  apply w02
    ⟨p 0 2, small 0 2 (by decide) (by decide)⟩
    ⟨p 0 3, small 0 3 (by decide) (by decide)⟩
    ⟨p 0 4, small 0 4 (by decide) (by decide)⟩
    ⟨p 1 2, small 1 2 (by decide) (by decide)⟩
    ⟨p 1 3, small 1 3 (by decide) (by decide)⟩
    ⟨p 1 4, small 1 4 (by decide) (by decide)⟩
    ⟨p 2 2, small 2 2 (by decide) (by decide)⟩
    ⟨p 2 3, small 2 3 (by decide) (by decide)⟩
    ⟨p 2 4, small 2 4 (by decide) (by decide)⟩
  · simpa [span, around, window, pad] using h 0 3 (by decide) (by decide)
  · simpa [span, around, window, pad] using h 1 3 (by decide) (by decide)

private def w11L (p : Field) : Nat :=
  24 * (p 1 2) + 24 * (p 2 1) + 24 * (p 2 3) + 24 * (p 3 2)
private def w11R (p : Field) : Nat :=
  12 * (p 1 2 * p 2 1) + 12 * (p 1 2 * p 2 3) + 12 * (p 1 2 * p 3 2) + 12 * (p 2 1 * p 2 3) + 12 * (p 2 1 * p 3 2) + 12 * (p 2 3 * p 3 2)

private theorem w11 : ∀ a b c d e f g h i : Fin 2,
    (e.val = 0 ∨ (e.val = 1 ∧ 2 * (a.val + d.val + g.val + b.val + h.val + c.val + f.val + i.val) ≤ 8)) →
    24 * (b.val) + 24 * (d.val) + 24 * (f.val) + 24 * (h.val) ≤
    36 + (12 * (b.val * d.val) + 12 * (b.val * f.val) + 12 * (b.val * h.val) + 12 * (d.val * f.val) + 12 * (d.val * h.val) + 12 * (f.val * h.val)) := by
  decide +kernel

private theorem w11_apply (p : Field) (h : legal 7 p) :
    w11L p ≤ 36 + w11R p := by
  have small (i j : Nat) (hi : i < 7) (hj : j < 7) : p i j < 2 := by
    have := h i j hi hj
    omega
  apply w11
    ⟨p 1 1, small 1 1 (by decide) (by decide)⟩
    ⟨p 1 2, small 1 2 (by decide) (by decide)⟩
    ⟨p 1 3, small 1 3 (by decide) (by decide)⟩
    ⟨p 2 1, small 2 1 (by decide) (by decide)⟩
    ⟨p 2 2, small 2 2 (by decide) (by decide)⟩
    ⟨p 2 3, small 2 3 (by decide) (by decide)⟩
    ⟨p 3 1, small 3 1 (by decide) (by decide)⟩
    ⟨p 3 2, small 3 2 (by decide) (by decide)⟩
    ⟨p 3 3, small 3 3 (by decide) (by decide)⟩
  · simpa [span, around, window, pad] using h 2 2 (by decide) (by decide)

private def w12L (p : Field) : Nat :=
  170 * (p 1 3) + 28 * (p 1 4) + 30 * (p 2 2) + 38 * (p 2 4) + 40 * (p 3 2) + 50 * (p 3 3) + 24 * (p 1 2 * p 1 4) + 42 * (p 1 2 * p 2 3) + 14 * (p 1 4 * p 2 3) + 24 * (p 1 4 * p 3 4) + 36 * (p 2 2 * p 2 3) + 6 * (p 2 2 * p 3 2) + 16 * (p 2 2 * p 3 4) + 32 * (p 2 3 * p 2 4) + 18 * (p 2 3 * p 3 2) + 20 * (p 2 3 * p 3 3) + 14 * (p 2 3 * p 3 4) + 2 * (p 2 4 * p 3 2) + 12 * (p 2 4 * p 3 4)
private def w12R (p : Field) : Nat :=
  24 * (p 2 3) + 24 * (p 1 2 * p 1 3) + 46 * (p 1 3 * p 1 4) + 52 * (p 1 3 * p 2 2) + 34 * (p 1 3 * p 2 3) + 48 * (p 1 3 * p 2 4) + 4 * (p 2 4 * p 3 3) + 40 * (p 3 2 * p 3 3) + 6 * (p 3 3 * p 3 4)

private theorem w12 : ∀ a b c d e f g h i : Fin 2,
    (e.val = 0 ∨ (e.val = 1 ∧ 2 * (a.val + d.val + g.val + b.val + h.val + c.val + f.val + i.val) ≤ 8)) →
    170 * (b.val) + 28 * (c.val) + 30 * (d.val) + 38 * (f.val) + 40 * (g.val) + 50 * (h.val) + 24 * (a.val * c.val) + 42 * (a.val * e.val) + 14 * (c.val * e.val) + 24 * (c.val * i.val) + 36 * (d.val * e.val) + 6 * (d.val * g.val) + 16 * (d.val * i.val) + 32 * (e.val * f.val) + 18 * (e.val * g.val) + 20 * (e.val * h.val) + 14 * (e.val * i.val) + 2 * (f.val * g.val) + 12 * (f.val * i.val) ≤
    220 + (24 * (e.val) + 24 * (a.val * b.val) + 46 * (b.val * c.val) + 52 * (b.val * d.val) + 34 * (b.val * e.val) + 48 * (b.val * f.val) + 4 * (f.val * h.val) + 40 * (g.val * h.val) + 6 * (h.val * i.val)) := by
  decide +kernel

private theorem w12_apply (p : Field) (h : legal 7 p) :
    w12L p ≤ 220 + w12R p := by
  have small (i j : Nat) (hi : i < 7) (hj : j < 7) : p i j < 2 := by
    have := h i j hi hj
    omega
  apply w12
    ⟨p 1 2, small 1 2 (by decide) (by decide)⟩
    ⟨p 1 3, small 1 3 (by decide) (by decide)⟩
    ⟨p 1 4, small 1 4 (by decide) (by decide)⟩
    ⟨p 2 2, small 2 2 (by decide) (by decide)⟩
    ⟨p 2 3, small 2 3 (by decide) (by decide)⟩
    ⟨p 2 4, small 2 4 (by decide) (by decide)⟩
    ⟨p 3 2, small 3 2 (by decide) (by decide)⟩
    ⟨p 3 3, small 3 3 (by decide) (by decide)⟩
    ⟨p 3 4, small 3 4 (by decide) (by decide)⟩
  · simpa [span, around, window, pad] using h 2 3 (by decide) (by decide)

private def w22L (p : Field) : Nat :=
  22 * (p 2 3) + 8 * (p 3 2) + 10 * (p 3 3) + 6 * (p 4 3) + 2 * (p 2 2 * p 2 3) + 9 * (p 2 2 * p 2 4) + 7 * (p 2 2 * p 3 2) + 7 * (p 2 2 * p 4 2) + 2 * (p 2 4 * p 3 4) + 9 * (p 2 4 * p 4 4) + 7 * (p 3 2 * p 3 3) + 2 * (p 3 2 * p 4 2) + 11 * (p 3 3 * p 3 4) + 8 * (p 3 3 * p 4 3) + 4 * (p 3 3 * p 4 4) + 5 * (p 3 4 * p 4 4) + 4 * (p 4 2 * p 4 3) + 7 * (p 4 2 * p 4 4)
private def w22R (p : Field) : Nat :=
  5 * (p 2 2 * p 4 3) + 11 * (p 2 3 * p 3 2) + 4 * (p 2 3 * p 3 4) + 2 * (p 2 3 * p 4 2) + 7 * (p 2 3 * p 4 4) + 2 * (p 2 4 * p 3 2) + 2 * (p 3 2 * p 4 3) + 2 * (p 3 2 * p 4 4) + 3 * (p 3 4 * p 4 3)

private theorem w22 : ∀ a b c d e f g h i : Fin 2,
    (e.val = 0 ∨ (e.val = 1 ∧ 2 * (a.val + d.val + g.val + b.val + h.val + c.val + f.val + i.val) ≤ 8)) →
    22 * (b.val) + 8 * (d.val) + 10 * (e.val) + 6 * (h.val) + 2 * (a.val * b.val) + 9 * (a.val * c.val) + 7 * (a.val * d.val) + 7 * (a.val * g.val) + 2 * (c.val * f.val) + 9 * (c.val * i.val) + 7 * (d.val * e.val) + 2 * (d.val * g.val) + 11 * (e.val * f.val) + 8 * (e.val * h.val) + 4 * (e.val * i.val) + 5 * (f.val * i.val) + 4 * (g.val * h.val) + 7 * (g.val * i.val) ≤
    52 + (5 * (a.val * h.val) + 11 * (b.val * d.val) + 4 * (b.val * f.val) + 2 * (b.val * g.val) + 7 * (b.val * i.val) + 2 * (c.val * d.val) + 2 * (d.val * h.val) + 2 * (d.val * i.val) + 3 * (f.val * h.val)) := by
  decide +kernel

private theorem w22_apply (p : Field) (h : legal 7 p) :
    w22L p ≤ 52 + w22R p := by
  have small (i j : Nat) (hi : i < 7) (hj : j < 7) : p i j < 2 := by
    have := h i j hi hj
    omega
  apply w22
    ⟨p 2 2, small 2 2 (by decide) (by decide)⟩
    ⟨p 2 3, small 2 3 (by decide) (by decide)⟩
    ⟨p 2 4, small 2 4 (by decide) (by decide)⟩
    ⟨p 3 2, small 3 2 (by decide) (by decide)⟩
    ⟨p 3 3, small 3 3 (by decide) (by decide)⟩
    ⟨p 3 4, small 3 4 (by decide) (by decide)⟩
    ⟨p 4 2, small 4 2 (by decide) (by decide)⟩
    ⟨p 4 3, small 4 3 (by decide) (by decide)⟩
    ⟨p 4 4, small 4 4 (by decide) (by decide)⟩
  · simpa [span, around, window, pad] using h 3 3 (by decide) (by decide)


private def flip (p : Field) : Field := fun i j => p (6-i) j
private def swap (p : Field) : Field := fun i j => p j i

private theorem legal_flip {p : Field} (ok : legal 7 p) : legal 7 (flip p) := by
  intro x y hx hy
  have rev (i j : Nat) (hi : i ≤ 2) :
      window (flip p) 7 x y i j = window p 7 (6-x) y (2-i) j := by
    unfold window pad flip
    split <;> split <;> first | rfl | omega | congr 1 <;> omega
  have around_eq : around (window (flip p) 7 x y) = around (window p 7 (6-x) y) := by
    unfold around
    simp only [rev 0 _ (by decide), rev 1 _ (by decide), rev 2 _ (by decide), Nat.reduceSub]
    omega
  have side : span 7 x = span 7 (6-x) := by
    unfold span
    grind
  rw [around_eq, side]
  exact ok _ _ (by omega) hy

private theorem legal_swap {p : Field} (ok : legal 7 p) : legal 7 (swap p) := by
  intro x y hx hy
  have rev (i j : Nat) : window (swap p) 7 x y i j = window p 7 y x j i := by
    unfold window pad swap
    split <;> split <;> first | rfl | omega
  have around_eq : around (window (swap p) 7 x y) = around (window p 7 y x) := by
    simp only [around, rev]
    omega
  rw [around_eq, Nat.mul_comm (span 7 x)]
  exact ok y x hy hx

private def left (p : Field) :=
  w00L p + w01L p + w02L p + w11L p + w12L p + w22L p
private def right (p : Field) :=
  w00R p + w01R p + w02R p + w11R p + w12R p + w22R p

private theorem bound {p : Field} (ok : legal 7 p) : left p ≤ 1734 + right p := by
  have a := w00_apply p ok
  have b := w01_apply p ok
  have c := w02_apply p ok
  have d := w11_apply p ok
  have e := w12_apply p ok
  have g := w22_apply p ok
  unfold left right
  omega

private def sum8 (g : Field → Nat) (p : Field) :=
  g p + g (flip p) + g (swap p) + g (flip (swap p)) +
  g (swap (flip p)) + g (flip (swap (flip p))) +
  g (swap (flip (swap p))) + g (flip (swap (flip (swap p))))

private theorem bound8 {p : Field} (ok : legal 7 p) :
    sum8 left p ≤ 13872 + sum8 right p := by
  have a := bound ok
  have b := bound (legal_flip ok)
  have c := bound (legal_swap ok)
  have d := bound (legal_flip (legal_swap ok))
  have e := bound (legal_swap (legal_flip ok))
  have g := bound (legal_flip (legal_swap (legal_flip ok)))
  have i := bound (legal_swap (legal_flip (legal_swap ok)))
  have j := bound (legal_flip (legal_swap (legal_flip (legal_swap ok))))
  unfold sum8
  omega

private theorem cancel (p : Field) : sum8 left p = 480 * total 7 p + sum8 right p := by
  simp only [sum8, left, right, w00L, w01L, w02L, w11L, w12L, w22L,
    w00R, w01R, w02R, w11R, w12R, w22R, flip, swap, total,
    show List.range 7 = [0,1,2,3,4,5,6] by rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceSub]
  grind

theorem upper {p : Field} (ok : legal 7 p) : total 7 p ≤ 28 := by
  have h := bound8 ok
  rw [cancel] at h
  omega

/-- No uniform deficit p/q below 7/5 is possible. -/
theorem sharp_fraction (p q : Nat) (_hq : 1 ≤ q)
    (bound : ∀ n, 1 ≤ n → ∃ f, legal n f ∧ 3*n^2*q ≤ 5*total n f*q + 5*p) :
    7*q ≤ 5*p := by
  obtain ⟨f, ok, count⟩ := bound 7 (by decide)
  have ub := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5 (upper ok))
  omega

theorem sharp_fifths (d : Nat)
    (bound : ∀ n, 1 ≤ n → ∃ f, legal n f ∧ 3*n^2 ≤ 5*total n f+d) : 7 ≤ d := by
  obtain ⟨f, ok, count⟩ := bound 7 (by decide)
  have ub := upper ok
  omega

end GuardStrips.Rings.SevenBound
