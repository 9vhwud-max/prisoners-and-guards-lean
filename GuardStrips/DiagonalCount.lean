import GuardStrips.DiagonalModel

/-! Count the two types of arms separately. The generic sum lemmas follow
RingSum.lean, without any reliance on quarter-turn symmetry of the pattern. -/
namespace GuardStrips.Rings.Diagonal

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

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


private def top (cut v : Bool) (n : Nat) :=
  place 0 (n-10) 0 10 (fun x y => arm cut v (n%2) x y (n-1-x))

private def core (n : Nat) := place 10 (n-20) 10 (n-20) (paint false (n-20))

private theorem partition (cut : Bool) {n x y : Nat} (hn : 40 ≤ n) (hx : x < n) (hy : y < n) :
    paint cut n x y = core n x y + top cut false n x y +
      turn n (top cut true n) x y + turn n (turn n (top cut false n)) x y +
      turn n (turn n (turn n (top cut true n))) x y := by
  rw [paint, ite_eq_right (by omega)]
  simp only [core, top, turn, place, inside, ring, Nat.zero_le, true_and,
    Nat.zero_add, Nat.sub_zero, show n-1-(n-1-x) = x by omega,
    show n-1-(n-1-y) = y by omega]
  grind

private def col (cut v : Bool) (n x : Nat) : Nat :=
  lineSum 10 (fun y => arm cut v (n%2) x y (n-1-x))

private def armSum (cut v : Bool) (n : Nat) : Nat :=
  lineSum (n-10) (col cut v n)

private theorem decomp (cut : Bool) (n : Nat) (hn : 40 ≤ n) :
    total n (paint cut n) = total (n-20) (paint false (n-20)) +
      2 * (armSum cut false n + armSum cut true n) := by
  have inner : total n (core n) = total (n-20) (paint false (n-20)) :=
    total_place (by omega) (by omega) _
  have outer (v : Bool) : total n (top cut v n) = armSum cut v n := by
    unfold top
    rw [total_place (by omega) (by omega), line_swap]
    rfl
  have eq : total n (paint cut n) = total n (fun x y => core n x y + top cut false n x y +
      turn n (top cut true n) x y + turn n (turn n (top cut false n)) x y +
      turn n (turn n (turn n (top cut true n))) x y) := by
    apply line_ext
    intro y hy
    apply line_ext
    exact fun _ hx => partition cut hn hx hy
  rw [eq]
  simp only [total_add, total_turn, inner, outer]
  omega

private theorem prefix_fixed (cut v : Bool) (n : Nat) :
    lineSum (n-14) (col cut v (n+2)) = lineSum (n-14) (col cut v n) := by
  apply line_ext
  intro x hx
  simp only [col, arm, show (n+2)%2 = n%2 by omega,
    show ¬(n+2-1-x < 14) by omega, show ¬(n-1-x < 14) by omega, ite_false]

private theorem suffix_moves (cut v : Bool) (n : Nat) (hn : 40 ≤ n) :
    lineSum 4 (fun i => col cut v (n+2) (n-14+2+i)) =
      lineSum 4 (fun i => col cut v n (n-14+i)) := by
  apply line_ext
  intro i hi
  simp only [col, arm, show (n+2)%2 = n%2 by omega,
    show ¬(n-14+2+i < 14) by omega, show ¬(n-14+i < 14) by omega,
    show n+2-1-(n-14+2+i) = n-1-(n-14+i) by omega, ite_false,
    show n-1-(n-14+i) < 14 by omega, ite_true]

private theorem middle (cut v : Bool) (n x : Nat)
    (hx : 14 ≤ x) (hr : x+14 < n) :
    col cut v n x = 4 + 4 * ((1+(x+if v then (if n%2 = 0 then 5 else 0) else 0))%2) := by
  simp [col, lineSum, show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by rfl, arm, stripe,
    show ¬ (x < 14) by omega, show ¬ (n-1-x < 14) by omega]
  omega

private theorem arm_grows (cut v : Bool) (n : Nat) (hn : 40 ≤ n) :
    armSum cut v (n+2) = armSum cut v n + 12 := by
  have both : col cut v (n+2) (n-14) + col cut v (n+2) (n-14+1) = 12 := by
    rw [middle _ _ _ _ (by omega) (by omega), middle _ _ _ _ (by omega) (by omega)]
    omega
  unfold armSum
  rw [show n+2-10 = n-14+2+4 by omega, show n-10 = n-14+4 by omega,
    line_split (n-14+2) 4, line_split (n-14) 4, suffix_moves cut v n hn]
  rw [show n-14+2 = (n-14+1)+1 by omega, line_succ (n-14+1), line_succ (n-14), prefix_fixed]
  omega

/-- Number of deletions on the true exterior. -/
def cuts (n : Nat) : Nat := if n%2 = 0 then 8 else 4

private theorem arm_pair (cut : Bool) (n : Nat) (hn : 40 ≤ n) :
    2 * (armSum cut false n + armSum cut true n) + (if cut then cuts n else 0) =
      24*n-236 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 42
    · have h : n = 40 ∨ n = 41 := by omega
      rcases h with rfl | rfl <;> cases cut <;> decide +kernel
    · have prev := ih (n-2) (by omega) (by omega)
      have grow (v : Bool) := arm_grows cut v (n-2) (by omega)
      rw [show n-2+2 = n by omega] at grow
      rw [grow, grow]
      have same : cuts (n-2) = cuts n := by unfold cuts; rw [show (n-2)%2 = n%2 by omega]
      rw [same] at prev
      omega

/-- Every width-ten shell contributes 3/5 of its area plus four kings;
the corner deletions are paid only on the outer shell. -/
theorem frame_count (cut : Bool) (n : Nat) (hn : 40 ≤ n) :
    total n (paint cut n) + (if cut then cuts n else 0) =
      total (n-20) (paint false (n-20)) + (24*n-236) := by
  rw [decomp cut n hn, Nat.add_assoc, arm_pair cut n hn]


/-- Accounting in fifths of a cell. On an embedded seed reserve the future
exterior cost; a true boundary has already paid for it. -/
private def seedOK (n : Nat) : Bool :=
  decide (3*n^2 + n + 5*cuts n ≤ 5*total n (seed false n) + 44) &&
  decide (3*n^2 + n ≤ 5*total n (seed true n) + 44)

private theorem seed_step (k : Nat)
    (old : (List.range k).all (fun i => seedOK (20+i)) = true)
    (ok : seedOK (20+k) = true) :
    (List.range (k+1)).all (fun i => seedOK (20+i)) = true := by
  rw [List.range_succ]
  simp [old, ok]

private theorem verified0 : (List.range 0).all (fun i => seedOK (20+i)) = true := rfl
private theorem verified1 : (List.range 1).all (fun i => seedOK (20+i)) = true :=
  seed_step 0 verified0 (by decide +kernel)
private theorem verified2 : (List.range 2).all (fun i => seedOK (20+i)) = true :=
  seed_step 1 verified1 (by decide +kernel)
private theorem verified3 : (List.range 3).all (fun i => seedOK (20+i)) = true :=
  seed_step 2 verified2 (by decide +kernel)
private theorem verified4 : (List.range 4).all (fun i => seedOK (20+i)) = true :=
  seed_step 3 verified3 (by decide +kernel)
private theorem verified5 : (List.range 5).all (fun i => seedOK (20+i)) = true :=
  seed_step 4 verified4 (by decide +kernel)
private theorem verified6 : (List.range 6).all (fun i => seedOK (20+i)) = true :=
  seed_step 5 verified5 (by decide +kernel)
private theorem verified7 : (List.range 7).all (fun i => seedOK (20+i)) = true :=
  seed_step 6 verified6 (by decide +kernel)
private theorem verified8 : (List.range 8).all (fun i => seedOK (20+i)) = true :=
  seed_step 7 verified7 (by decide +kernel)
private theorem verified9 : (List.range 9).all (fun i => seedOK (20+i)) = true :=
  seed_step 8 verified8 (by decide +kernel)
private theorem verified10 : (List.range 10).all (fun i => seedOK (20+i)) = true :=
  seed_step 9 verified9 (by decide +kernel)
private theorem verified11 : (List.range 11).all (fun i => seedOK (20+i)) = true :=
  seed_step 10 verified10 (by decide +kernel)
private theorem verified12 : (List.range 12).all (fun i => seedOK (20+i)) = true :=
  seed_step 11 verified11 (by decide +kernel)
private theorem verified13 : (List.range 13).all (fun i => seedOK (20+i)) = true :=
  seed_step 12 verified12 (by decide +kernel)
private theorem verified14 : (List.range 14).all (fun i => seedOK (20+i)) = true :=
  seed_step 13 verified13 (by decide +kernel)
private theorem verified15 : (List.range 15).all (fun i => seedOK (20+i)) = true :=
  seed_step 14 verified14 (by decide +kernel)
private theorem verified16 : (List.range 16).all (fun i => seedOK (20+i)) = true :=
  seed_step 15 verified15 (by decide +kernel)
private theorem verified17 : (List.range 17).all (fun i => seedOK (20+i)) = true :=
  seed_step 16 verified16 (by decide +kernel)
private theorem verified18 : (List.range 18).all (fun i => seedOK (20+i)) = true :=
  seed_step 17 verified17 (by decide +kernel)
private theorem verified19 : (List.range 19).all (fun i => seedOK (20+i)) = true :=
  seed_step 18 verified18 (by decide +kernel)
private theorem verified20 : (List.range 20).all (fun i => seedOK (20+i)) = true :=
  seed_step 19 verified19 (by decide +kernel)

private theorem seed_pass {n : Nat} (hn : 20 ≤ n) (hu : n < 40) :
    seedOK n = true := by
  have h := List.all_eq_true.mp verified20 (n-20) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hn] using h

private theorem estimate (n : Nat) (hn : 20 ≤ n) :
    ∀ cut : Bool, 3*n^2 + n + (if cut then 0 else 5*cuts n) ≤
      5*total n (paint cut n) + 44 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro cut
    by_cases small : n < 40
    · have p := seed_pass hn small
      simp only [seedOK, Bool.and_eq_true, decide_eq_true_eq] at p
      have e : paint cut n = seed cut n := by
        funext x y
        rw [paint, ite_eq_left small]
      rw [e]
      cases cut
      · exact p.1
      · exact p.2
    · have lo : 40 ≤ n := by omega
      have old := ih (n-20) (by omega) (by omega) false
      have step := frame_count cut n lo
      have cost : cuts (n-20) = cuts n := by
        unfold cuts
        rw [show (n-20)%2 = n%2 by omega]
      have poly (u : Nat) : 3*u^2 + u + 5*(24*u+244) = 3*(u+20)^2 + (u+20) := by grind
      have area := poly (n-20)
      rw [Nat.sub_add_cancel (show 20 ≤ n by omega)] at area
      rw [cost] at old
      cases cut <;> simp only [Bool.false_eq_true, ite_false, ite_true] at old step ⊢ <;> omega

/-- This is a construction, not an upper bound on the maximum. -/
theorem painted_lower {n : Nat} (hn : 20 ≤ n) :
    3*n^2 + n ≤ 5 * total n (paint true n) + 44 := by
  exact estimate n hn true

end GuardStrips.Rings.Diagonal
