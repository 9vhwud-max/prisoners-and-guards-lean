import GuardStrips.Capacity

/-!
# Two local corner exchanges on the ordinary diagonal construction

The outer NE and SW corners of an even square have phase 5. Replace
their first 4 × 2 cells with three new prisoners in place of two.
Only a 6 × 4 rectangle of the old board is needed to check each edit.
The inner board, shell recursion and earlier proofs are unchanged.
-/
namespace GuardStrips.Rings.Corner

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def before (x y : Nat) := Diagonal.corner true 5 x y

/-- Inward row masks, 0111 → 1010 and 1000 → 1011, leftmost bit first. -/
private def after (x y : Nat) :=
  if x < 4 ∧ y < 2 then
    ((if y = 0 then 5 else 13 : Nat).testBit x).toNat
  else before x y

/-- A board in the same coordinate model as `Rings.exact_square`. -/
def improved (n x y : Nat) : Nat :=
  if n%2 = 0 ∧ n-1-x < 4 ∧ y < 2 then after (n-1-x) y
  else if n%2 = 0 ∧ x < 4 ∧ n-1-y < 2 then after x (n-1-y)
  else Diagonal.paint true n x y

private theorem seed_view : (List.range 10).all (fun k =>
    (List.range 6).all fun x => (List.range 4).all fun y =>
      let n := 20 + 2*k
      decide (Diagonal.seed true n (n-1-x) y = before x y ∧
              Diagonal.seed true n x (n-1-y) = before x y)) = true := by
  decide +kernel

private theorem old {n x y : Nat} (hn : 20 ≤ n) (even : n%2 = 0)
    (hx : x < 6) (hy : y < 4) :
    Diagonal.paint true n (n-1-x) y = before x y ∧
    Diagonal.paint true n x (n-1-y) = before x y := by
  by_cases small : n < 40
  · have p := seed_view
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at p
    specialize p ((n-20)/2) (by omega) x hx y hy
    rw [show 20+2*((n-20)/2) = n by omega] at p
    rw [Diagonal.paint, ite_eq_left small, Diagonal.paint, ite_eq_left small]
    exact p
  · have h1 : ¬Diagonal.inside n (n-1-x) y := by unfold Diagonal.inside; omega
    have h2 : ¬Diagonal.inside n x (n-1-y) := by unfold Diagonal.inside; omega
    rw [Diagonal.paint, ite_eq_right small, ite_eq_right h1,
        Diagonal.paint, ite_eq_right small, ite_eq_right h2]
    simp [Diagonal.ring, Diagonal.arm, before, even, show n-1-(n-1-x) = x by omega,
      show n-1-(n-1-y) = y by omega, show x < 10 by omega, show y < 10 by omega,
      show ¬10 ≤ x by omega, show 10 ≤ n-1-x by omega, show 10 ≤ n-1-y by omega,
      show ¬n-1-y < 10 by omega, show ¬n-1-x < 10 by omega, show y < 14 by omega]

private theorem ne {n x y : Nat} (hn : 20 ≤ n) (even : n%2 = 0)
    (hx : x < n) (rx : n-1-x < 6) (hy : y < 4) :
    improved n x y = after (n-1-x) y := by
  have p := (old hn even rx hy).1
  rw [show n-1-(n-1-x) = x by omega] at p
  unfold improved
  split
  · rfl
  · rename_i h
    rw [ite_eq_right (by omega), p]
    exact (ite_eq_right (by omega)).symm

private theorem sw {n x y : Nat} (hn : 20 ≤ n) (even : n%2 = 0)
    (hy : y < n) (ry : n-1-y < 4) (hx : x < 6) :
    improved n x y = after x (n-1-y) := by
  have p := (old hn even hx ry).2
  rw [show n-1-(n-1-y) = y by omega] at p
  unfold improved
  rw [ite_eq_right (by omega)]
  split
  · rfl
  · rw [p]
    exact (ite_eq_right (by omega)).symm

private def refNE (x y : Nat) := after (19-x) y
private def refSW (x y : Nat) := after x (19-y)

/-- Only the 5 × 3 possible affected centres, in both orientations. -/
private theorem localOK : (List.range 5).all (fun x =>
    (List.range 3).all fun y =>
      decide (test (degree true 20 (19-x) y) (window refNE 20 (19-x) y) ∧
              test (degree true 20 x (19-y)) (window refSW 20 x (19-y)))) = true := by
  decide +kernel

private theorem low {n x : Nat} (hn : 20 ≤ n) (hx : x < 5) :
    span n x = span 20 x := by
  simp [span, show x+1 < n by omega, show x+1 < 20 by omega]

private theorem high {n x : Nat} (hn : 20 ≤ n) (hx : x < n) (rx : n-1-x < 5) :
    span n x = span 20 (19-(n-1-x)) := by
  unfold span
  simp only [show x+1 < n ↔ 19-(n-1-x)+1 < 20 by omega,
    show x ≠ 0 by omega, show 19-(n-1-x) ≠ 0 by omega, ite_false]

theorem improved_legal (n : Nat) (hn : 20 ≤ n) : legal n (improved n) := by
  intro x y hx hy
  have base := Diagonal.safe_all n hn true x y hx hy
  have centre : window (improved n) n x y 1 1 = improved n x y := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  suffices p : test (degree true n x y) (window (improved n) n x y) by
    unfold test at p
    rw [centre] at p
    exact p
  have near := localOK
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at near
  by_cases a : n%2 = 0 ∧ n-1-x < 5 ∧ y < 3
  · refine test_transfer ?_ ?_ (near (n-1-x) a.2.1 y a.2.2).1
    · rw [degree, degree, high hn hx a.2.1, low hn (show y < 5 by omega)]
    · intro i j hi hj
      unfold window pad
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega),
          ne hn a.1 (by omega) (by omega) (by omega), refNE,
          show n-1-(x+i-1) = 19-(19-(n-1-x)+i-1) by omega]
  by_cases b : n%2 = 0 ∧ x < 5 ∧ n-1-y < 3
  · refine test_transfer ?_ ?_ (near x b.2.1 (n-1-y) b.2.2).2
    · rw [degree, degree, low hn b.2.1, high hn hy (show n-1-y < 5 by omega)]
    · intro i j hi hj
      unfold window pad
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega),
          sw hn b.1 (by omega) (by omega) (by omega), refSW,
          show n-1-(y+j-1) = 19-(19-(n-1-y)+j-1) by omega]
  refine test_transfer rfl ?_ base
  intro i j hi hj
  unfold window pad
  split
  · rfl
  · rw [improved, ite_eq_right (by omega), ite_eq_right (by omega)]

/- The counting argument uses two reflected copies of a small rectangle.
   Move their old values to the other side before summing, so that no
   truncated subtraction is needed. -/

private def line (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

private theorem line_ext {n : Nat} {f g : Nat → Nat}
    (e : ∀ i, i < n → f i = g i) : line n f = line n g :=
  congrArg List.sum (List.map_congr_left fun i hi => e i (List.mem_range.mp hi))

private theorem line_add (n : Nat) (f g : Nat → Nat) :
    line n (fun i => f i + g i) = line n f + line n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have succ (f : Nat → Nat) : line (n+1) f = line n f + f n := by
      simp [line, List.range_succ]
    rw [succ, ih, succ, succ]
    omega

private theorem line_rev (n : Nat) (f : Nat → Nat) :
    line n (fun i => f (n-1-i)) = line n f := by
  have rev : (List.range n).reverse = (List.range n).map (n-1-·) := by
    simpa only [← List.range_eq_range', Nat.zero_add] using
      (List.reverse_range' (s := 0) (n := n))
  have eq := congrArg (fun xs => (xs.map f).sum) rev
  simpa [line, Function.comp_def] using eq.symm

private theorem line_trim {k n : Nat} (hk : k ≤ n) (f : Nat → Nat)
    (e : ∀ i, k ≤ i → f i = 0) : line n f = line k f := by
  induction n with
  | zero =>
    rw [show k = 0 by omega]
  | succ n ih =>
    by_cases h : n+1 = k
    · rw [h]
    · have h' : k ≤ n := by omega
      rw [show line (n+1) f = line n f + f n by simp [line, List.range_succ],
        e n h', ih h', Nat.add_zero]

private theorem line_zero (n : Nat) : line n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [line, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.add_zero]
    exact ih

private theorem add (n : Nat) (f g : Field) :
    total n (fun x y => f x y + g x y) = total n f + total n g := by
  change line n (fun y => line n (fun x => f x y + g x y)) = _
  simp only [line_add]
  rfl

private def patch (f : Field) (x y : Nat) := if x < 4 ∧ y < 2 then f x y else 0
private def two (f : Field) (n x y : Nat) :=
  patch f (n-1-x) y + patch f x (n-1-y)

private theorem patch_count (f : Field) (n : Nat) (hn : 20 ≤ n) :
    total n (two f n) = 2 * line 2 (fun y => line 4 (fun x => f x y)) := by
  have tiny : line n (fun y => line n (fun x => patch f x y)) =
      line 2 (fun y => line 4 (fun x => f x y)) := by
    rw [line_trim (show 2 ≤ n by omega) _ (by
      intro i hi
      simp [patch, show ¬i < 2 by omega, line_zero])]
    apply line_ext
    intro y hy
    rw [line_trim (show 4 ≤ n by omega) _ (by
      intro i hi
      exact ite_eq_right (by omega))]
    apply line_ext
    intro x hx
    exact ite_eq_left ⟨hx, hy⟩
  unfold two
  rw [add n (fun x y => patch f (n-1-x) y) (fun x y => patch f x (n-1-y))]
  change line n (fun y => line n (fun x => patch f (n-1-x) y)) +
    line n (fun y => line n (fun x => patch f x (n-1-y))) = _
  rw [line_rev n (fun y => line n (fun x => patch f x y))]
  have eq (y : Nat) := line_rev n (fun x => patch f x y)
  simp only [eq, tiny, Nat.two_mul]

private theorem point {n x y : Nat} (hn : 20 ≤ n) (even : n%2 = 0)
    (hx : x < n) (hy : y < n) :
    improved n x y + two before n x y = Diagonal.paint true n x y + two after n x y := by
  unfold two patch
  by_cases a : n-1-x < 4 ∧ y < 2
  · have p := (old hn even (x := n-1-x) (y := y) (by omega) (by omega)).1
    rw [show n-1-(n-1-x) = x by omega] at p
    simp only [improved, p, even, true_and, a, show ¬(x < 4 ∧ n-1-y < 2) by omega,
      ↓reduceIte]
    omega
  by_cases b : x < 4 ∧ n-1-y < 2
  · have p := (old hn even (x := x) (y := n-1-y) (by omega) (by omega)).2
    rw [show n-1-(n-1-y) = y by omega] at p
    simp only [improved, p, even, true_and, a, b, ↓reduceIte]
    omega
  simp [improved, even, a, b]

/-- Gain from replacing the two phase-five corners of an even board. -/
def gain (n : Nat) := if n%2 = 0 then 2 else 0

theorem improved_gain (n : Nat) (hn : 20 ≤ n) :
    total n (improved n) = total n (Diagonal.paint true n) + gain n := by
  by_cases even : n%2 = 0
  · have eq : total n (fun x y => improved n x y + two before n x y) =
        total n (fun x y => Diagonal.paint true n x y + two after n x y) := by
      apply line_ext
      intro y hy
      apply line_ext
      exact fun _ hx => point hn even hx hy
    rw [add n (improved n) (two before n), add n (Diagonal.paint true n) (two after n),
      patch_count _ n hn, patch_count _ n hn] at eq
    change total n (improved n) + 8 = total n (Diagonal.paint true n) + 10 at eq
    rw [gain, ite_eq_left even]
    omega
  · have e : improved n = Diagonal.paint true n := by
      funext x y
      simp [improved, even]
    simp [e, gain, even]

/-- The exact residue correction is for our construction, not the capacity. -/
def adjustment (r : Nat) : Nat :=
  (([25,34,34,20,27,20,24,34,25,27,25,29,34,30,27,25,24,34,25,32] :
      List Nat)[r]?).getD 0

theorem adjustment_le (n : Nat) : adjustment (n%20) ≤ 34 := by
  have h : (List.range 20).all (fun i => decide (adjustment i ≤ 34)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h _ (Nat.mod_lt n (by decide))

private def countOK (n : Nat) :=
  decide (3*n^2+n + 5*Diagonal.cuts n =
    5*total n (Diagonal.seed false n) + 5*gain n + adjustment (n%20)) &&
  decide (3*n^2+n =
    5*total n (Diagonal.seed true n) + 5*gain n + adjustment (n%20))

/- Split the reduction into five independent kernel checks to bound memory. -/
private def batch (m : Nat) := (List.range 4).all fun i => countOK (m+i)
private theorem batch20 : batch 20 = true := by decide +kernel
private theorem batch24 : batch 24 = true := by decide +kernel
private theorem batch28 : batch 28 = true := by decide +kernel
private theorem batch32 : batch 32 = true := by decide +kernel
private theorem batch36 : batch 36 = true := by decide +kernel

private theorem count_base {n : Nat} (lo : 20 ≤ n) (small : n < 40) :
    countOK n = true := by
  have use {m : Nat} (e : batch m = true) (window : m ≤ n ∧ n < m+4) :
      countOK n = true := by
    have h := List.all_eq_true.mp e (n-m) (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_of_le window.1] using h
  by_cases h : n < 24
  · exact use batch20 (by omega)
  by_cases h : n < 28
  · exact use batch24 (by omega)
  by_cases h : n < 32
  · exact use batch28 (by omega)
  by_cases h : n < 36
  · exact use batch32 (by omega)
  exact use batch36 (by omega)

private theorem diagonal_count (n : Nat) (hn : 20 ≤ n) :
    ∀ cut : Bool, 3*n^2+n + (if cut then 0 else 5*Diagonal.cuts n) =
      5*total n (Diagonal.paint cut n) + 5*gain n + adjustment (n%20) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cut
    by_cases small : n < 40
    · have p := count_base hn small
      simp only [countOK, Bool.and_eq_true, decide_eq_true_eq] at p
      have e : Diagonal.paint cut n = Diagonal.seed cut n := by
        funext x y
        rw [Diagonal.paint, ite_eq_left small]
      rw [e]
      cases cut
      · exact p.1
      · exact p.2
    · have lo : 40 ≤ n := by omega
      have old := ih (n-20) (by omega) (by omega) false
      have step := Diagonal.frame_count cut n lo
      have cost : Diagonal.cuts (n-20) = Diagonal.cuts n := by
        unfold Diagonal.cuts
        rw [show (n-20)%2 = n%2 by omega]
      have same : gain (n-20) = gain n := by
        unfold gain
        rw [show (n-20)%2 = n%2 by omega]
      have poly (u : Nat) : 3*u^2 + u + 5*(24*u+244) = 3*(u+20)^2 + (u+20) := by grind
      have area := poly (n-20)
      rw [Nat.sub_add_cancel hn] at area
      rw [cost, same, show (n-20)%20 = n%20 by omega] at old
      cases cut <;> simp only [Bool.false_eq_true, ite_false, ite_true] at old step ⊢ <;> omega

/-- The improved population, exactly, for every side from 20 on. -/
theorem improved_count (n : Nat) (hn : 20 ≤ n) :
    3*n^2+n = 5 * total n (improved n) + adjustment (n%20) := by
  have h := diagonal_count n hn true
  rw [improved_gain n hn, Nat.mul_add]
  exact h

theorem improved_lower (n : Nat) (hn : 20 ≤ n) :
    3*n^2+n ≤ 5 * total n (improved n) + 34 := by
  rw [improved_count n hn]
  exact Nat.add_le_add_left (adjustment_le n) _

/-- A residue-dependent lower bound for the actual square optimum. -/
theorem residue_surplus (n : Nat) (hn : 20 ≤ n) :
    3*n^2+n ≤ 5 * Digits.square n + adjustment (n%20) := by
  have count := improved_count n hn
  have upper := (exact_square n (by omega)).1 _ (improved_legal n hn)
  omega

/-- Uniform improvement of the old +44 bound. -/
theorem linear_surplus (n : Nat) (hn : 20 ≤ n) :
    3*n^2+n ≤ 5 * Digits.square n + 34 := by
  exact Nat.le_trans (residue_surplus n hn) (Nat.add_le_add_left (adjustment_le n) _)

end GuardStrips.Rings.Corner
