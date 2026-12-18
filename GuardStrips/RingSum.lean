import GuardStrips.RingModel

/-! Count a frame by padding one arm with zeroes and rotating it four ways.
Neither the padding nor the rotation lemmas use the particular arm pattern. -/
namespace GuardStrips.Rings

private def lineSum (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

private theorem line_ext (n : Nat) {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : lineSum n f = lineSum n g :=
  congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

private theorem line_succ (n : Nat) (f : Nat → Nat) :
    lineSum (n+1) f = lineSum n f + f n := by
  simp [lineSum, List.range_succ]

private theorem line_zero (n : Nat) : lineSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line_succ, ih]

private theorem line_add (n : Nat) (f g : Nat → Nat) :
    lineSum n (fun i => f i + g i) = lineSum n f + lineSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line_succ, ih, line_succ, line_succ]
    omega

private theorem line_split (n m : Nat) (f : Nat → Nat) :
    lineSum (n+m) f = lineSum n f + lineSum m (fun i => f (n+i)) := by
  simp [lineSum, List.range_add, Function.comp_def]

private theorem line_reverse (n : Nat) (f : Nat → Nat) :
    lineSum n (fun i => f (n-1-i)) = lineSum n f := by
  have rev : (List.range n).reverse = (List.range n).map (n-1-·) := by
    simpa only [← List.range_eq_range', Nat.zero_add] using
      (List.reverse_range' (s := 0) (n := n))
  have eq := congrArg (fun xs => (xs.map f).sum) rev
  simpa [lineSum, Function.comp_def] using eq.symm

private theorem line_swap (n m : Nat) (f : Nat → Nat → Nat) :
    lineSum n (fun y => lineSum m (fun x => f x y)) =
    lineSum m (fun x => lineSum n (f x)) := by
  induction n with
  | zero =>
    change 0 = lineSum m (fun _ => 0)
    exact (line_zero m).symm
  | succ n ih => simp only [line_succ, ih, line_add]

private theorem line_pad {a w n : Nat} (h : a + w ≤ n) (f : Nat → Nat) :
    lineSum n (fun i => if a ≤ i ∧ i < a+w then f (i-a) else 0) = lineSum w f := by
  let m := n - (a+w)
  let g := fun i => if a ≤ i ∧ i < a+w then f (i-a) else 0
  have left : lineSum a g = 0 := by
    refine Eq.trans (line_ext a (g := fun _ => 0) ?_) (line_zero a)
    intro i hi
    exact ite_eq_right (by omega)
  have mid : lineSum w (fun i => g (a+i)) = lineSum w f := by
    apply line_ext
    intro i hi
    simp [g, hi]
  have right : lineSum m (fun i => g (a+(w+i))) = 0 := by
    refine Eq.trans (line_ext m (g := fun _ => 0) ?_) (line_zero m)
    intro i _
    exact ite_eq_right (by omega)
  change lineSum n g = lineSum w f
  rw [show n = a + (w+m) by omega, line_split, line_split, left, mid, right,
    Nat.zero_add, Nat.add_zero]

private def place (a w b h : Nat) (f : Nat → Nat → Nat) (x y : Nat) : Nat :=
  if (a ≤ x ∧ x < a+w) ∧ (b ≤ y ∧ y < b+h) then f (x-a) (y-b) else 0

private theorem total_place {a w b h n : Nat} (hx : a+w ≤ n) (hy : b+h ≤ n)
    (f : Nat → Nat → Nat) :
    total n (place a w b h f) = lineSum h (fun y => lineSum w (fun x => f x y)) := by
  change lineSum n (fun y => lineSum n (fun x => place a w b h f x y)) = _
  rw [← line_pad hy]
  apply line_ext
  intro y _
  by_cases e : b ≤ y ∧ y < b+h
  · simp only [place, e, and_true, ↓reduceIte]
    exact line_pad hx (fun x => f x (y-b))
  · simp only [place, e, and_false, ↓reduceIte, line_zero]

private def turn (n : Nat) (f : Nat → Nat → Nat) (x y : Nat) := f y (n-1-x)

private theorem total_turn (n : Nat) (f : Nat → Nat → Nat) :
    total n (turn n f) = total n f := by
  change lineSum n (fun y => lineSum n (fun x => f y (n-1-x))) =
    lineSum n (fun y => lineSum n (fun x => f x y))
  simp only [line_reverse, line_swap n n f]

private theorem total_add (n : Nat) (f g : Nat → Nat → Nat) :
    total n (fun x y => f x y + g x y) = total n f + total n g := by
  change lineSum n (fun y => lineSum n (fun x => f x y + g x y)) = _
  simp only [line_add]
  rfl

private def top (cut : Bool) (n : Nat) :=
  place 0 (n-5) 0 5 (fun x y => arm cut (n%2) x y (n-1-x))

private def core (n : Nat) := place 5 (n-10) 5 (n-10) (paint false (n-10))

private theorem partition (cut : Bool) {n x y : Nat} (hn : 22 ≤ n) (hx : x < n) (hy : y < n) :
    paint cut n x y = core n x y + top cut n x y +
      turn n (top cut n) x y + turn n (turn n (top cut n)) x y +
      turn n (turn n (turn n (top cut n))) x y := by
  rw [paint, ite_eq_right (by omega)]
  simp only [core, top, turn, place, inside, ring, Nat.zero_le, true_and,
    Nat.zero_add, Nat.sub_zero, show n-1-(n-1-x) = x by omega,
    show n-1-(n-1-y) = y by omega]
  grind

theorem frame_decomp (cut : Bool) (n : Nat) (hn : 22 ≤ n) :
    total n (paint cut n) = total (n-10) (paint false (n-10)) +
      4 * ((List.range (n-5)).map fun x =>
        ((List.range 5).map fun y => arm cut (n%2) x y (n-1-x)).sum).sum := by
  have inner : total n (core n) = total (n-10) (paint false (n-10)) :=
    total_place (by omega) (by omega) _
  have outer : total n (top cut n) =
      lineSum (n-5) (fun x => lineSum 5 (fun y => arm cut (n%2) x y (n-1-x))) := by
    unfold top
    rw [total_place (by omega) (by omega), line_swap]
  have eq : total n (paint cut n) = total n (fun x y => core n x y + top cut n x y +
      turn n (top cut n) x y + turn n (turn n (top cut n)) x y +
      turn n (turn n (turn n (top cut n))) x y) := by
    apply line_ext
    intro y hy
    apply line_ext
    exact fun _ hx => partition cut hn hx hy
  rw [eq]
  simp only [total_add, total_turn, inner, outer, lineSum]
  omega

/-- Replacing the middle of a framed square changes the total by exactly
the change in its middle. No condition on the new field is needed. -/
theorem exchange_core (cut : Bool) {n : Nat} (hn : 22 ≤ n)
    (g : Nat → Nat → Nat) :
    total n (fun x y => if inside n x y then g (x-5) (y-5)
      else ring cut (n%2) x y (n-1-x) (n-1-y)) +
        total (n-10) (paint false (n-10)) = total n (paint cut n) + total (n-10) g := by
  have fill (f : Nat → Nat → Nat) :
      total n (place 5 (n-10) 5 (n-10) f) = total (n-10) f :=
    total_place (by omega) (by omega) _
  rw [← fill (paint false (n-10)), ← fill g, ← total_add, ← total_add]
  apply line_ext
  intro y _
  apply line_ext
  intro x _
  dsimp only
  rw [paint, ite_eq_right (show ¬ n < 22 by omega)]
  have h : inside n x y ↔
      (5 ≤ x ∧ x < 5+(n-10)) ∧ (5 ≤ y ∧ y < 5+(n-10)) := by unfold inside; omega
  simp only [place, h]
  split <;> omega

end GuardStrips.Rings
