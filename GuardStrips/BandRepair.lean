import GuardStrips.Corner

/-! Restoring the clipped full arms at no cost. In every phase-zero
corner, move the bit at (5,1) to (6,0), in inward coordinates. -/
namespace GuardStrips.Rings.BandRepair
open Corner
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def old (x y : Nat) := Diagonal.corner true 0 x y
private def changed (x y : Nat) :=
  if x = 6 ∧ y = 0 then 1 else if x = 5 ∧ y = 1 then 0 else old x y

private theorem seeds : (List.range 20).all (fun k =>
    (List.range 9).all fun x => (List.range 4).all fun y =>
      let n := 20 + k
      decide (Diagonal.seed true n x y = old x y ∧
              Diagonal.seed true n (n-1-x) (n-1-y) = old x y ∧
              (n%2 ≠ 0 → Diagonal.seed true n (n-1-x) y = old x y ∧
                           Diagonal.seed true n x (n-1-y) = old x y))) = true := by
  decide +kernel

private theorem original {n x y : Nat} (hn : 20 ≤ n) (hx : x < 9) (hy : y < 4) :
    improved n x y = old x y ∧ improved n (n-1-x) (n-1-y) = old x y ∧
    (n%2 ≠ 0 → improved n (n-1-x) y = old x y ∧ improved n x (n-1-y) = old x y) := by
  have h : Diagonal.paint true n x y = old x y ∧
      Diagonal.paint true n (n-1-x) (n-1-y) = old x y ∧
      (n%2 ≠ 0 → Diagonal.paint true n (n-1-x) y = old x y ∧
        Diagonal.paint true n x (n-1-y) = old x y) := by
    by_cases small : n < 40
    · have p := seeds
      simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at p
      specialize p (n-20) (by omega) x hx y hy
      rw [Nat.add_sub_of_le hn] at p
      rw [Diagonal.paint,ite_eq_left small,Diagonal.paint,ite_eq_left small,
          Diagonal.paint,ite_eq_left small,Diagonal.paint,ite_eq_left small]
      exact p
    have a : ¬Diagonal.inside n x y := by unfold Diagonal.inside; omega
    have b : ¬Diagonal.inside n (n-1-x) (n-1-y) := by unfold Diagonal.inside; omega
    have c : ¬Diagonal.inside n (n-1-x) y := by unfold Diagonal.inside; omega
    have d : ¬Diagonal.inside n x (n-1-y) := by unfold Diagonal.inside; omega
    rw [Diagonal.paint,ite_eq_right small,ite_eq_right a,
        Diagonal.paint,ite_eq_right small,ite_eq_right b,
        Diagonal.paint,ite_eq_right small,ite_eq_right c,
        Diagonal.paint,ite_eq_right small,ite_eq_right d]
    simp [Diagonal.ring, Diagonal.arm, old, show n-1-(n-1-x) = x by omega,
      show n-1-(n-1-y) = y by omega, show x < 10 by omega, show y < 10 by omega,
      show ¬10 ≤ x by omega, show ¬10 ≤ y by omega, show 10 ≤ n-1-x by omega,
      show 10 ≤ n-1-y by omega, show ¬n-1-y < 10 by omega, show ¬n-1-x < 10 by omega,
      show y < 14 by omega, show x < 14 by omega]
    intro odd
    simp [odd]
  refine ⟨?_,?_,fun odd => ?_⟩
  · rw [improved,ite_eq_right (by omega),ite_eq_right (by omega),h.1]
  · rw [improved,ite_eq_right (by omega),ite_eq_right (by omega),h.2.1]
  · simp [improved,odd,(h.2.2 odd).1,(h.2.2 odd).2]

/-- Use the new local template only on the phase-zero corners. -/
def repaired (n x y : Nat) :=
  if x < 9 ∧ y < 4 then changed x y
  else if n-1-x < 9 ∧ n-1-y < 4 then changed (n-1-x) (n-1-y)
  else if n%2 ≠ 0 ∧ n-1-x < 9 ∧ y < 4 then changed (n-1-x) y
  else if n%2 ≠ 0 ∧ x < 9 ∧ n-1-y < 4 then changed x (n-1-y)
  else improved n x y

private theorem localOK : (List.range 8).all (fun x =>
    (List.range 3).all fun y =>
      decide (test (degree true 20 x y) (window changed 20 x y) ∧
        test (degree true 20 (19-x) (19-y))
          (window (fun i j => changed (19-i) (19-j)) 20 (19-x) (19-y)) ∧
        test (degree true 20 (19-x) y)
          (window (fun i j => changed (19-i) j) 20 (19-x) y) ∧
        test (degree true 20 x (19-y))
          (window (fun i j => changed i (19-j)) 20 x (19-y)))) = true := by
  decide +kernel

private theorem low {n x : Nat} (hn : 20 ≤ n) (hx : x < 8) :
    span n x = span 20 x := by
  simp [span, show x+1 < n by omega, show x+1 < 20 by omega]

private theorem high {n x : Nat} (hn : 20 ≤ n) (hx : x < n) (rx : n-1-x < 8) :
    span n x = span 20 (19-(n-1-x)) := by
  unfold span
  simp only [show x+1 < n ↔ 19-(n-1-x)+1 < 20 by omega,
    show x ≠ 0 by omega, show 19-(n-1-x) ≠ 0 by omega, ite_false]


private def hit (u v x y : Nat) := if x = u ∧ y = v then 1 else 0

private def marks (n u v x y : Nat) :=
  hit u v x y + hit (n-1-u) (n-1-v) x y +
  (if n%2 = 0 then 0 else hit (n-1-u) v x y + hit u (n-1-v) x y)

private theorem point {n x y : Nat} (hn : 20 ≤ n) (hx : x<n) (hy : y<n) :
    repaired n x y + marks n 5 1 x y = improved n x y + marks n 6 0 x y := by
  have localEq (i j : Nat) :
      changed i j + hit 5 1 i j = old i j + hit 6 0 i j := by
    by_cases h : i = 6 ∧ j = 0
    · rcases h with ⟨rfl,rfl⟩; decide
    by_cases g : i = 5 ∧ j = 1
    · rcases g with ⟨rfl,rfl⟩; decide
    simp [changed, hit, h, g]
  unfold repaired
  split
  · rename_i h
    rw [(original hn h.1 h.2).1]
    have t := localEq x y
    unfold marks hit
    unfold hit at t
    grind
  split
  · rename_i h
    have eq := (original hn h.1 h.2).2.1
    rw [show n-1-(n-1-x)=x by omega, show n-1-(n-1-y)=y by omega] at eq
    rw [eq]
    have t := localEq (n-1-x) (n-1-y)
    unfold marks hit
    unfold hit at t
    grind
  split
  · rename_i h
    have eq := ((original hn h.2.1 h.2.2).2.2 h.1).1
    rw [show n-1-(n-1-x)=x by omega] at eq
    rw [eq]
    have t := localEq (n-1-x) y
    unfold marks hit
    unfold hit at t
    grind
  split
  · rename_i h
    have eq := ((original hn h.2.1 h.2.2).2.2 h.1).2
    rw [show n-1-(n-1-y)=y by omega] at eq
    rw [eq]
    have t := localEq x (n-1-y)
    unfold marks hit
    unfold hit at t
    grind
  unfold marks hit
  grind


theorem repaired_legal (n : Nat) (hn : 20 ≤ n) : legal n (repaired n) := by
  intro x y hx hy
  have centre (f : Field) : window f n x y 1 1 = f x y := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  have base : test (degree true n x y) (window (improved n) n x y) := by
    unfold test
    rw [centre]
    exact improved_legal n hn x y hx hy
  suffices p : test (degree true n x y) (window (repaired n) n x y) by
    unfold test at p
    rw [centre] at p
    exact p
  have near := localOK
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at near
  by_cases a0 : x < 8 ∧ y < 3
  · refine test_transfer ?_ ?_ (near x (by omega) y (by omega)).1
    · rw [degree, degree, low hn (show x < 8 by omega), low hn (show y < 8 by omega)]
    · intro i j hi hj
      unfold window pad
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), repaired, ite_eq_left (by omega)]
  by_cases a3 : (n-1-x) < 8 ∧ (n-1-y) < 3
  · refine test_transfer ?_ ?_ (near (n-1-x) (by omega) (n-1-y) (by omega)).2.1
    · rw [degree, degree, high hn hx (show (n-1-x) < 8 by omega), high hn hy (show (n-1-y) < 8 by omega)]
    · intro i j hi hj
      unfold window pad
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), repaired, ite_eq_right (by omega), ite_eq_left (by omega),
          show n-1-(x+i-1) = 19-(19-(n-1-x)+i-1) by omega,
          show n-1-(y+j-1) = 19-(19-(n-1-y)+j-1) by omega]
  by_cases a1 : n%2 ≠ 0 ∧ (n-1-x) < 8 ∧ y < 3
  · refine test_transfer ?_ ?_ (near (n-1-x) (by omega) y (by omega)).2.2.1
    · rw [degree, degree, high hn hx (show (n-1-x) < 8 by omega), low hn (show y < 8 by omega)]
    · intro i j hi hj
      unfold window pad
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), repaired, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          show n-1-(x+i-1) = 19-(19-(n-1-x)+i-1) by omega]
  by_cases a2 : n%2 ≠ 0 ∧ x < 8 ∧ (n-1-y) < 3
  · refine test_transfer ?_ ?_ (near x (by omega) (n-1-y) (by omega)).2.2.2
    · rw [degree, degree, low hn (show x < 8 by omega), high hn hy (show (n-1-y) < 8 by omega)]
    · intro i j hi hj
      unfold window pad
      split
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), repaired, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          show n-1-(y+j-1) = 19-(19-(n-1-y)+j-1) by omega]
  refine test_transfer rfl ?_ base
  intro i j hi hj
  unfold window pad
  split
  · rfl
  · have p := point hn (show x+i-1<n by omega) (show y+j-1<n by omega)
    unfold marks hit at p
    grind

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


private theorem indicator (n i : Nat) :
    line n (fun x => if x = i then 1 else 0) = if i < n then 1 else 0 := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    have succ (f : Nat → Nat) : line (n+1) f = line n f + f n := by
      simp [line,List.range_succ]
    rw [succ,ih]
    grind

private theorem hit_sum {n u v : Nat} (hu : u < n) (hv : v < n) :
    total n (hit u v) = 1 := by
  have eq (y : Nat) : line n (fun x => hit u v x y) = if y = v then 1 else 0 := by
    by_cases h : y=v
    · simp [hit,h,indicator,hu]
    · simp [hit,h,line_zero]
  change line n (fun y => line n (fun x => hit u v x y)) = _
  simp only [eq,indicator,hv,ite_true]

private theorem marks_sum {n u v : Nat} (hu : u < n) (hv : v < n) :
    total n (marks n u v) = if n%2=0 then 2 else 4 := by
  have a : n-1-u < n := by omega
  have b : n-1-v < n := by omega
  unfold marks
  by_cases e : n%2=0
  · simp only [e,ite_true,Nat.add_zero]
    rw [add n (hit u v) (hit (n-1-u) (n-1-v)), hit_sum hu hv, hit_sum a b]
  · simp only [e,ite_false]
    rw [add n (fun x y => hit u v x y + hit (n-1-u) (n-1-v) x y)
      (fun x y => hit (n-1-u) v x y + hit u (n-1-v) x y),
      add n (hit u v) (hit (n-1-u) (n-1-v)), add n (hit (n-1-u) v) (hit u (n-1-v)),
      hit_sum hu hv, hit_sum a b, hit_sum a hv, hit_sum hu b]

theorem count_preserved (n : Nat) (hn : 20 ≤ n) :
    total n (repaired n) = total n (improved n) := by
  have eq : total n (fun x y => repaired n x y + marks n 5 1 x y) =
      total n (fun x y => improved n x y + marks n 6 0 x y) := by
    apply line_ext
    intro y hy
    apply line_ext
    exact fun _ hx => point hn hx hy
  rw [add n (repaired n) (marks n 5 1),add n (improved n) (marks n 6 0),
      marks_sum (by omega) (by omega),marks_sum (by omega) (by omega)] at eq
  exact Nat.add_right_cancel eq

theorem repaired_count (n : Nat) (hn : 20 ≤ n) :
    3*n^2+n = 5 * total n (repaired n) + adjustment (n%20) := by
  rw [count_preserved n hn, improved_count n hn]

end GuardStrips.Rings.BandRepair
