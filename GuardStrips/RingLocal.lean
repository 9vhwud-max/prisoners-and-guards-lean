import GuardStrips.RingModel

/-!
The square theorem uses a coordinate board rather than packing arbitrarily
large columns into machine words. The flag is true at the real boundary;
an uncut inner square temporarily has the degree-eight rule.
-/
namespace GuardStrips.Rings

abbrev Field := Nat → Nat → Nat

/-- Actual count of columns in a clipped three-column window. -/
def span (n x : Nat) : Nat := 1 + (if x = 0 then 0 else 1) + (if x+1 < n then 1 else 0)

def degree (cut : Bool) (n x y : Nat) : Nat :=
  if cut then span n x * span n y - 1 else 8

/-- One-based padded coordinates, returning zero for off-board cells. -/
def pad (f : Field) (n i j : Nat) : Nat :=
  if i = 0 ∨ n < i ∨ j = 0 ∨ n < j then 0 else f (i-1) (j-1)

def window (f : Field) (n x y : Nat) : Field :=
  fun i j => pad f n (x+i) (y+j)

/-- Number of prisoners in the eight surrounding positions; no centre term. -/
def around (v : Field) : Nat :=
  v 0 0 + v 1 0 + v 2 0 + v 0 1 + v 2 1 + v 0 2 + v 1 2 + v 2 2

def test (d : Nat) (v : Field) : Prop :=
  v 1 1 = 0 ∨ (v 1 1 = 1 ∧ 2 * around v ≤ d)

instance (d : Nat) (v : Field) : Decidable (test d v) := by unfold test; infer_instance

def legal (n : Nat) (f : Field) : Prop :=
  ∀ x y, x < n → y < n → f x y = 0 ∨
    (f x y = 1 ∧ 2 * around (window f n x y) ≤ span n x * span n y - 1)

def safe (cut : Bool) (n x y : Nat) : Prop :=
  test (degree cut n x y) (window (paint cut n) n x y)

instance (cut : Bool) (n x y : Nat) : Decidable (safe cut n x y) := by
  unfold safe; infer_instance

theorem test_transfer {u v : Field} {d d' : Nat} (deg : d = d')
    (eq : ∀ i j, i ≤ 2 → j ≤ 2 → u i j = v i j) (ok : test d' v) : test d u := by
  have h : around u = around v := by
    unfold around
    rw [eq 0 0 (by decide) (by decide), eq 1 0 (by decide) (by decide),
        eq 2 0 (by decide) (by decide), eq 0 1 (by decide) (by decide),
        eq 2 1 (by decide) (by decide), eq 0 2 (by decide) (by decide),
        eq 1 2 (by decide) (by decide), eq 2 2 (by decide) (by decide)]
  unfold test
  rw [eq 1 1 (by decide) (by decide), h, deg]
  exact ok

/-- Distances at least k only need to agree in parity. -/
def similar (k x y : Nat) : Prop :=
  (x < k ∨ y < k → x = y) ∧ x%2 = y%2

theorem shrink_rel {x y : Nat} (h : similar 11 x y) : similar 6 (x-5) (y-5) := by
  unfold similar at *
  omega

theorem arm_eq (cut : Bool) (e : Nat) {x y r x' y' r' : Nat}
    (hx : similar 6 x x') (hy : y = y') (hr : similar 6 r r') :
    arm cut e x y r = arm cut e x' y' r' := by
  subst y'
  unfold similar at *
  by_cases small : x < 6
  · have a : x = x' := by omega
    rw [a]
    have b : r = 5 ↔ r' = 5 := by omega
    simp only [arm, b]
  · have l : 6 ≤ x := by omega
    have r0 : 6 ≤ x' := by omega
    have b : r = 5 ↔ r' = 5 := by omega
    have c : (x+e)%2 = (x'+e)%2 := by omega
    simp [arm, show x ≠ 0 by omega, show x' ≠ 0 by omega, show ¬x < 5 by omega,
      show ¬x' < 5 by omega, show ¬x' < 6 by omega, small, b, c]

theorem ring_eq (cut : Bool) (e : Nat) {l t r b L T R B : Nat}
    (hl : similar 6 l L) (ht : similar 6 t T) (hr : similar 6 r R) (hb : similar 6 b B) :
    ring cut e l t r b = ring cut e L T R B := by
  have same {a a' : Nat} (p : similar 6 a a') : (a < 5 ↔ a' < 5) ∧ (5 ≤ a ↔ 5 ≤ a') ∧
      (a' < 5 → a = a') := by unfold similar at p; omega
  simp only [ring, (same hl).1, (same ht).1, (same hr).1, (same hb).1,
    (same hl).2.1, (same ht).2.1, (same hr).2.1, (same hb).2.1]
  split
  · next h => exact arm_eq cut e hl ((same ht).2.2 h.1) hr
  split
  · next h => exact arm_eq cut e ht ((same hr).2.2 h.1) hb
  split
  · next h => exact arm_eq cut e hr ((same hb).2.2 h.1) hl
  split
  · next h => exact arm_eq cut e hb ((same hl).2.2 h.1) ht
  · rfl

/-- Near a side at most two successive frames are visible. -/
def view (cut : Bool) (e l t r b : Nat) : Nat :=
  if 5 ≤ l ∧ 5 ≤ t ∧ 5 ≤ r ∧ 5 ≤ b then
    ring false e (l-5) (t-5) (r-5) (b-5)
  else ring cut e l t r b

theorem view_eq (cut : Bool) (e : Nat) {l t r b L T R B : Nat}
    (hl : similar 11 l L) (ht : similar 11 t T) (hr : similar 11 r R) (hb : similar 11 b B) :
    view cut e l t r b = view cut e L T R B := by
  have same {a a' : Nat} (p : similar 11 a a') : (5 ≤ a ↔ 5 ≤ a') ∧ similar 6 a a' := by
    unfold similar at *; omega
  simp only [view, (same hl).1, (same ht).1, (same hr).1, (same hb).1]
  split
  · exact ring_eq _ _ (shrink_rel hl) (shrink_rel ht) (shrink_rel hr) (shrink_rel hb)
  · exact ring_eq _ _ (same hl).2 (same ht).2 (same hr).2 (same hb).2

theorem paint_view (cut : Bool) {n x y : Nat} (hn : 32 ≤ n)
    (shallow : x ≤ 6 ∨ y ≤ 6 ∨ n-1-x ≤ 6 ∨ n-1-y ≤ 6) :
    paint cut n x y = view cut (n%2) x y (n-1-x) (n-1-y) := by
  have cond : inside n x y ↔ 5 ≤ x ∧ 5 ≤ y ∧ 5 ≤ n-1-x ∧ 5 ≤ n-1-y := by
    unfold inside; omega
  rw [paint, ite_eq_right (show ¬ n < 22 by omega)]
  unfold view
  simp only [← cond]
  split
  · rename_i inner
    unfold inside at inner
    have ne : ¬inside (n-10) (x-5) (y-5) := by unfold inside; omega
    rw [paint, ite_eq_right (show ¬ n-10 < 22 by omega), ite_eq_right ne,
      show (n-10)%2 = n%2 by omega, show n-10-1-(x-5) = n-1-x-5 by omega,
      show n-10-1-(y-5) = n-1-y-5 by omega]
  · rfl

end GuardStrips.Rings
