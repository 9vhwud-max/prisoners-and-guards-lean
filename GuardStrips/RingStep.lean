import GuardStrips.RingLocal

/-! A local reduction: peel a whole frame, or remove two rows and
two columns far from the tested cell, preserving both phases. -/
namespace GuardStrips.Rings

/-- Coordinates near the left end are fixed; near the right end they
track that end. This map is only used at one window centre at a time. -/
def shrink (x : Nat) := if x < 14 then x else x-2

variable {n x y i j : Nat}

theorem shrink_lt (hn : 34 ≤ n) (hx : x < n) : shrink x < n-2 := by
  unfold shrink; split <;> omega

theorem span_shrink (hn : 34 ≤ n) (hx : x < n) :
    span n x = span (n-2) (shrink x) := by
  have a : x = 0 ↔ shrink x = 0 := by unfold shrink; split <;> omega
  have b : x+1 < n ↔ shrink x+1 < n-2 := by unfold shrink; split <;> omega
  simp only [span, a, b]

theorem relative (hn : 34 ≤ n) (hx : x < n) (hi : i ≤ 2) :
    (x+i = 0 ↔ shrink x+i = 0) ∧ (n < x+i ↔ n-2 < shrink x+i) ∧
    similar 11 (x+i-1) (shrink x+i-1) ∧ similar 11 (n-(x+i)) (n-2-(shrink x+i)) := by
  unfold shrink similar
  split <;> omega

def deep (n x y : Nat) : Prop := 6 ≤ x ∧ 6 ≤ y ∧ x+6 < n ∧ y+6 < n

private theorem keep {u v : Nat} (p : similar 11 u v) (low : u ≤ 6) : v ≤ 6 := by
  unfold similar at p; omega

private theorem sub_one {n x : Nat} (p : 0 < x) : n-1-(x-1) = n-x := by omega

private theorem not_deep (h : ¬deep n x y) (hi : i ≤ 2) (hj : j ≤ 2) :
    x+i-1 ≤ 6 ∨ y+j-1 ≤ 6 ∨ n-(x+i) ≤ 6 ∨ n-(y+j) ≤ 6 := by
  unfold deep at h; omega

theorem compress_window (cut : Bool) (hn : 34 ≤ n) (hx : x < n) (hy : y < n)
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
  hn_for_view : 32 ≤ n := by omega

theorem peel_window (cut : Bool) (hn : 34 ≤ n) (h : deep n x y)
    (hi : i ≤ 2) (hj : j ≤ 2) :
    window (paint cut n) n x y i j =
    window (paint false (n-10)) (n-10) (x-5) (y-5) i j := by
  unfold deep at h
  unfold window pad
  rw [ite_eq_right (by omega), ite_eq_right (by omega), paint,
    ite_eq_right (show ¬ n < 22 by omega), ite_eq_left (by unfold inside; omega),
    show x+i-1-5 = x-5+i-1 by omega, show y+j-1-5 = y-5+j-1 by omega]

theorem inner_degree (cut : Bool) (h : deep n x y) : degree cut n x y = 8 := by
  unfold deep at h
  simp [degree, span, show x ≠ 0 by omega, show y ≠ 0 by omega,
    show x+1 < n by omega, show y+1 < n by omega]

theorem reduce_safe (hn : 34 ≤ n) (cut : Bool) (hx : x < n) (hy : y < n)
    (ih : ∀ m, m < n → ∀ f a b, a < m → b < m → safe f m a b) :
    safe cut n x y := by
  by_cases h : deep n x y
  · have h' := h
    unfold deep at h'
    exact test_transfer (inner_degree cut h)
      (fun _ _ hi hj => peel_window cut hn h hi hj)
      (ih (n-10) (by omega) false (x-5) (y-5) (by omega) (by omega))
  · have d : degree cut n x y = degree cut (n-2) (shrink x) (shrink y) := by
      rw [degree, degree, span_shrink hn hx, span_shrink hn hy]
    exact test_transfer d (fun _ _ hi hj => compress_window cut hn hx hy h hi hj)
      (ih (n-2) (by omega) cut (shrink x) (shrink y) (shrink_lt hn hx) (shrink_lt hn hy))

end GuardStrips.Rings
