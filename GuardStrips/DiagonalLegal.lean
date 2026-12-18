import GuardStrips.DiagonalModel
import GuardStrips.RingLocal

/-!
Local verification for the width-ten diagonal frame. A window at distance
at least eleven from every edge lies inside the embedded square. Other
windows see at most two frames. In these frames an along-edge distance
at least fourteen is used only through parity, so the comparison threshold
relative to the outside edge is 10 + 14 = 24.
-/
namespace GuardStrips.Rings.Diagonal

def safe (cut : Bool) (n x y : Nat) : Prop :=
  test (degree cut n x y) (window (paint cut n) n x y)

instance (cut : Bool) (n x y : Nat) : Decidable (safe cut n x y) := by
  unfold safe
  infer_instance

theorem shrink_rel {x y : Nat} (h : similar 24 x y) : similar 14 (x-10) (y-10) := by
  unfold similar at *
  omega

theorem arm_eq (cut vertical : Bool) (e : Nat) {x y r x' y' r' : Nat}
    (hx : similar 14 x x') (hy : y = y') (hr : similar 14 r r') :
    arm cut vertical e x y r = arm cut vertical e x' y' r' := by
  subst y'
  unfold similar at *
  by_cases small : x < 14
  · rw [show x = x' by omega]
    simp [arm, show x' < 14 by omega]
  by_cases right : r < 14
  · rw [show r = r' by omega]
    simp [arm, small, show ¬ x' < 14 by omega, show r' < 14 by omega]
  have phase (q : Nat) : (1+(x+q))%2 = (1+(x'+q))%2 := by omega
  simp [arm, small, right, show ¬ x' < 14 by omega, show ¬ r' < 14 by omega,
    stripe, phase]

theorem ring_eq (cut : Bool) (e : Nat) {l t r b L T R B : Nat}
    (hl : similar 14 l L) (ht : similar 14 t T) (hr : similar 14 r R) (hb : similar 14 b B) :
    ring cut e l t r b = ring cut e L T R B := by
  have same {a a' : Nat} (p : similar 14 a a') : (a < 10 ↔ a' < 10) ∧ (10 ≤ a ↔ 10 ≤ a') ∧
      (a' < 10 → a = a') := by unfold similar at p; omega
  simp only [ring, (same hl).1, (same ht).1, (same hr).1, (same hb).1,
    (same hl).2.1, (same ht).2.1, (same hr).2.1, (same hb).2.1]
  split
  · next h => exact arm_eq cut _ e hl ((same ht).2.2 h.1) hr
  split
  · next h => exact arm_eq cut _ e ht ((same hr).2.2 h.1) hb
  split
  · next h => exact arm_eq cut _ e hr ((same hb).2.2 h.1) hl
  split
  · next h => exact arm_eq cut _ e hb ((same hl).2.2 h.1) ht
  · rfl

/-- Near a side at most two successive frames are visible. -/
def view (cut : Bool) (e l t r b : Nat) : Nat :=
  if 10 ≤ l ∧ 10 ≤ t ∧ 10 ≤ r ∧ 10 ≤ b then
    ring false e (l-10) (t-10) (r-10) (b-10)
  else ring cut e l t r b

theorem view_eq (cut : Bool) (e : Nat) {l t r b L T R B : Nat}
    (hl : similar 24 l L) (ht : similar 24 t T) (hr : similar 24 r R) (hb : similar 24 b B) :
    view cut e l t r b = view cut e L T R B := by
  have same {a a' : Nat} (p : similar 24 a a') : (10 ≤ a ↔ 10 ≤ a') ∧ similar 14 a a' := by
    unfold similar at *; omega
  simp only [view, (same hl).1, (same ht).1, (same hr).1, (same hb).1]
  split
  · exact ring_eq _ _ (shrink_rel hl) (shrink_rel ht) (shrink_rel hr) (shrink_rel hb)
  · exact ring_eq _ _ (same hl).2 (same ht).2 (same hr).2 (same hb).2

theorem paint_view (cut : Bool) {n x y : Nat} (hn : 60 ≤ n)
    (shallow : x ≤ 11 ∨ y ≤ 11 ∨ n-1-x ≤ 11 ∨ n-1-y ≤ 11) :
    paint cut n x y = view cut (n%2) x y (n-1-x) (n-1-y) := by
  have cond : inside n x y ↔ 10 ≤ x ∧ 10 ≤ y ∧ 10 ≤ n-1-x ∧ 10 ≤ n-1-y := by
    unfold inside; omega
  rw [paint, ite_eq_right (show ¬ n < 40 by omega)]
  unfold view
  simp only [← cond]
  split
  · rename_i inner
    unfold inside at inner
    have ne : ¬inside (n-20) (x-10) (y-10) := by unfold inside; omega
    rw [paint, ite_eq_right (show ¬ n-20 < 40 by omega), ite_eq_right ne,
      show (n-20)%2 = n%2 by omega, show n-20-1-(x-10) = n-1-x-10 by omega,
      show n-20-1-(y-10) = n-1-y-10 by omega]
  · rfl

/-- Coordinates near the left end are fixed; near the right end they
track that end. This map is only used at one window centre at a time. -/
def shrink (x : Nat) := if x < 27 then x else x-2

variable {n x y i j : Nat}

theorem shrink_lt (hn : 62 ≤ n) (hx : x < n) : shrink x < n-2 := by
  unfold shrink; split <;> omega

theorem span_shrink (hn : 62 ≤ n) (hx : x < n) :
    span n x = span (n-2) (shrink x) := by
  have a : x = 0 ↔ shrink x = 0 := by unfold shrink; split <;> omega
  have b : x+1 < n ↔ shrink x+1 < n-2 := by unfold shrink; split <;> omega
  simp only [span, a, b]

theorem relative (hn : 62 ≤ n) (hx : x < n) (hi : i ≤ 2) :
    (x+i = 0 ↔ shrink x+i = 0) ∧ (n < x+i ↔ n-2 < shrink x+i) ∧
    similar 24 (x+i-1) (shrink x+i-1) ∧ similar 24 (n-(x+i)) (n-2-(shrink x+i)) := by
  unfold shrink similar
  split <;> omega

def deep (n x y : Nat) : Prop := 11 ≤ x ∧ 11 ≤ y ∧ x+11 < n ∧ y+11 < n

private theorem keep {u v : Nat} (p : similar 24 u v) (low : u ≤ 11) : v ≤ 11 := by
  unfold similar at p; omega

private theorem sub_one {n x : Nat} (p : 0 < x) : n-1-(x-1) = n-x := by omega

private theorem not_deep (h : ¬deep n x y) (hi : i ≤ 2) (hj : j ≤ 2) :
    x+i-1 ≤ 11 ∨ y+j-1 ≤ 11 ∨ n-(x+i) ≤ 11 ∨ n-(y+j) ≤ 11 := by
  unfold deep at h; omega

theorem compress_window (cut : Bool) (hn : 62 ≤ n) (hx : x < n) (hy : y < n)
    (h : ¬deep n x y) (hi : i ≤ 2) (hj : j ≤ 2) :
    window (paint cut n) n x y i j =
    window (paint cut (n-2)) (n-2) (shrink x) (shrink y) i j := by
  obtain ⟨xl,xr,hl,hr⟩ := relative hn hx hi
  obtain ⟨yt,yb,ht,hb⟩ := relative hn hy hj
  simp only [window, pad, xl, xr, yt, yb]
  split
  · rfl
  · rename_i valid
    have xp : 0 < x+i := by omega
    have yp : 0 < y+j := by omega
    have xp' : 0 < shrink x+i := by omega
    have yp' : 0 < shrink y+j := by omega
    clear xl xr yt yb valid
    have r := sub_one (n := n) xp
    have b := sub_one (n := n) yp
    have r' := sub_one (n := n-2) xp'
    have b' := sub_one (n := n-2) yp'
    have short := not_deep h hi hj
    rw [paint_view cut hn_for_view (by rw [r,b]; exact short),
        paint_view cut (n := n-2) (by omega) (by
          rw [r',b']
          rcases short with l|t|rr|bb
          · exact .inl (keep hl l)
          · exact .inr (.inl (keep ht t))
          · exact .inr (.inr (.inl (keep hr rr)))
          · exact .inr (.inr (.inr (keep hb bb)))),
        r, b, r', b', show (n-2)%2 = n%2 by omega]
    exact view_eq _ _ hl ht hr hb
where
  hn_for_view : 60 ≤ n := by omega

theorem peel_window (cut : Bool) (hn : 62 ≤ n) (h : deep n x y)
    (hi : i ≤ 2) (hj : j ≤ 2) :
    window (paint cut n) n x y i j =
    window (paint false (n-20)) (n-20) (x-10) (y-10) i j := by
  unfold deep at h
  unfold window pad
  rw [ite_eq_right (by omega), ite_eq_right (by omega), paint,
    ite_eq_right (show ¬ n < 40 by omega), ite_eq_left (by unfold inside; omega),
    show x+i-1-10 = x-10+i-1 by omega, show y+j-1-10 = y-10+j-1 by omega]

theorem inner_degree (cut : Bool) (h : deep n x y) : degree cut n x y = 8 := by
  unfold deep at h
  simp [degree, span, show x ≠ 0 by omega, show y ≠ 0 by omega,
    show x+1 < n by omega, show y+1 < n by omega]

theorem reduce_safe (hn : 62 ≤ n) (cut : Bool) (hx : x < n) (hy : y < n)
    (ih : ∀ m, m < n → 20 ≤ m → ∀ f a b, a < m → b < m → safe f m a b) :
    safe cut n x y := by
  by_cases h : deep n x y
  · have h' := h
    unfold deep at h'
    exact test_transfer (inner_degree cut h)
      (fun _ _ hi hj => peel_window cut hn h hi hj)
      (ih (n-20) (by omega) (by omega) false (x-10) (y-10) (by omega) (by omega))
  · have d : degree cut n x y = degree cut (n-2) (shrink x) (shrink y) := by
      rw [degree, degree, span_shrink hn hx, span_shrink hn hy]
    exact test_transfer d (fun _ _ hi hj => compress_window cut hn hx hy h hi hj)
      (ih (n-2) (by omega) (by omega) cut (shrink x) (shrink y) (shrink_lt hn hx) (shrink_lt hn hy))

/-- One compiled finite check, covering 20..61 inclusive. Both the
stand-alone board and the embedded board are tested at every size. -/
def auditSquare (cut : Bool) (n : Nat) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y => decide (safe cut n x y)

theorem checked : (List.range 42).all (fun k =>
    auditSquare true (k+20) && auditSquare false (k+20)) = true := by
  native_decide

theorem safe_below (cut : Bool) (lo : 20 ≤ n) (hn : n < 62) (hx : x < n) (hy : y < n) :
    safe cut n x y := by
  have h := checked
  simp only [auditSquare, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  specialize h (n-20) (by omega)
  rw [Nat.sub_add_cancel lo] at h
  cases cut
  · exact h.2 x hx y hy
  · exact h.1 x hx y hy

theorem safe_all (n : Nat) (hn : 20 ≤ n) : ∀ cut x y, x < n → y < n → safe cut n x y := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cut x y hx hy
    by_cases small : n < 62
    · exact safe_below cut hn small hx hy
    · exact reduce_safe (by omega) cut hx hy ih

/-- The boundary-corrected construction is legal on every ordinary
square of side at least twenty. -/
theorem square_legal (n : Nat) (hn : 20 ≤ n) : legal n (paint true n) := by
  intro x y hx hy
  have centre : window (paint true n) n x y 1 1 = paint true n x y := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  have p := safe_all n hn true x y hx hy
  unfold safe test at p
  rw [centre] at p
  exact p

end GuardStrips.Rings.Diagonal
