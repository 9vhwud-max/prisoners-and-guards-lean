import GuardStrips.RigidTrim

/-! The periodic sum of the local residuals is an exact density deficit.
No real arithmetic is needed. All indices of a period are counted with
multiplicity, including when a period is smaller than a window. -/
namespace GuardStrips.Rigid

def sum (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

def total (d L : Nat) (f : Grid) := sum d fun i => sum L (f i)

private theorem step (n : Nat) (f : Nat → Nat) :
    sum (n+1) f = sum n f + f n := by
  simp [sum, List.range_succ]

private theorem add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, step n f, step n g, ih]; omega

private theorem mul (n c : Nat) (f : Nat → Nat) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [step, step n f, ih, Nat.mul_add]

private theorem const (n c : Nat) :
    sum n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [step, ih, Nat.succ_mul]

theorem point (f : Nat → Nat) {i n : Nat} (hi : i < n) : f i ≤ sum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases h : i = n
    · subst i; omega
    exact Nat.le_trans (ih (by omega)) (by omega)

private theorem move (n : Nat) (f : Nat → Nat) (h : f n = f 0) :
    sum n (fun i => f (i+1)) = sum n f := by
  suffices q : ∀ m, sum m (fun i => f (i+1)) + f 0 = sum m f + f m by
    have := q n
    omega
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [step, step m f]; omega

private theorem rotate {n : Nat} {f : Nat → Nat} (h : ∀ i, f (i+n) = f i)
    (k : Nat) : sum n (fun i => f (i+k)) = sum n f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have b := move n (fun i => f (i+k))
      (by show f (n+k) = f (0+k); rw [Nat.add_comm n, h, Nat.zero_add])
    simp only [Nat.add_assoc, Nat.add_comm 1 k] at b
    rw [← ih]
    exact b

variable {f : Grid} {d L : Nat}

private theorem mask_total (bin : Binary f) (px : PX f L) (i : Nat) :
    sum L (fun j => pc (mask f i j)) = 5 * sum L (f i) := by
  have p (j : Nat) := (mask_info bin i j).2.2
  simp only [p, add]
  have r := @rotate L (f i) (px i)
  rw [r 1, r 2, r 3, r 4]
  omega

theorem cells_total (bin : Binary f) (px : PX f L) (py : PY f d) :
    total d L (fun i j => cells (window f i j)) = 20 * total d L f := by
  have r : ∀ i, sum L (f (i+d)) = sum L (f i) := by
    intro i
    rw [show f (i+d) = f i from funext (py i)]
  have rot := @rotate d (fun i => sum L (f i)) r
  simp only [total, cells, window, add, mask_total bin px, mul]
  rw [rot 1, rot 2, rot 3]
  omega

private theorem across (bin : Binary f) (px : PX f L) (n : Nat) :
    total n L (fun i j => right (window f i j)) =
    total n L (fun i j => left (window f i j)) := by
  have q (i : Nat) := move L (fun j => left (window f i j))
    (by rw [show window f i L = window f i 0 by simpa using window_px px i 0])
  simp only [total, right_eq bin, q]

private theorem along (py : PY f d) (n : Nat) :
    total d n (fun i j => bottom (window f i j)) =
    total d n (fun i j => top (window f i j)) := by
  have e (j : Nat) : window f d j = window f 0 j := by simpa using window_py py 0 j
  exact move d (fun i => sum n fun j => top (window f i j)) (by simp only [e])

/-- Exact integer mass balance for a whole rectangular period. -/
theorem balance (bin : Binary f) (ok : Law f) (px : PX f L) (py : PY f d) :
    total d L (fun i j => slack (window f i j)) + 1040 * total d L f = 624 * (d*L) := by
  have eq (i j : Nat) : slack (window f i j) + lhs (window f i j) = rhs (window f i j) :=
    Nat.sub_add_cancel (local_bound _ (ok i j))
  have main : total d L (fun i j => slack (window f i j) + lhs (window f i j)) =
      total d L (fun i j => rhs (window f i j)) := by simp only [eq]
  have c := cells_total bin px py
  have a := across bin px d
  have b := along py L
  simp only [total, lhs, rhs, add, mul, const] at main
  simp only [total] at a b c ⊢
  rw [← Nat.mul_assoc L d 624, Nat.mul_comm L d, Nat.mul_comm (d*L) 624] at main
  omega

theorem density_upper (bin : Binary f) (ok : Law f) (px : PX f L) (py : PY f d) :
    5 * total d L f ≤ 3 * (d*L) := by
  have := balance bin ok px py
  omega

private theorem reduce_idx {g : Nat → Nat} {n : Nat} (hn : 0 < n)
    (p : ∀ i, g (i+n) = g i) (i : Nat) : ∃ k, k < n ∧ g i = g k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lo : i < n
    · exact ⟨i,lo,rfl⟩
    obtain ⟨k,hk,e⟩ := ih (i-n) (by omega)
    have b := p (i-n)
    rw [Nat.sub_add_cancel (by omega)] at b
    exact ⟨k,hk,b.trans e⟩

theorem tight_of_eq (bin : Binary f) (ok : Law f) (posL : 0 < L) (posD : 0 < d)
    (px : PX f L) (py : PY f d) (eq : 5 * total d L f = 3 * (d*L)) : Tight f := by
  have z := balance bin ok px py
  let g (i j : Nat) := slack (window f i j)
  have no : total d L g = 0 := by unfold g; omega
  intro i j
  obtain ⟨s,hs,a⟩ := reduce_idx (g := fun x => g x j) posD
    (by intro x; unfold g; rw [window_py py]) i
  obtain ⟨t,ht,b⟩ := reduce_idx (g := g s) posL
    (by intro x; unfold g; rw [window_px px]) j
  have p : g s t ≤ total d L g :=
    Nat.le_trans (point (g s) ht) (point (fun x => sum L (g x)) hs)
  have r : g i j = 0 := by rw [a, b]; omega
  unfold g slack at r
  have := local_bound _ (ok i j)
  omega

/-- Main rigidity statement for a saturated periodic lattice with an HH seam. -/
theorem equality_period (bin : Binary f) (ok : Law f) (posL : 0 < L) (posD : 0 < d)
    (px : PX f L) (py : PY f d) (seam : Seam f)
    (eq : 5 * total d L f = 3 * (d*L)) : d % 5 = 0 :=
  period_five bin posL ok px py seam (tight_of_eq bin ok posL posD px py eq)

/-- For a strip with two additional alternating rows in its period, the
periodic extension has population `s+L`. This gives the slope bound and
its necessary height congruence without division. -/
theorem seam_bound {s h : Nat} (bin : Binary f) (ok : Law f)
    (posL : 0 < L) (px : PX f L) (py : PY f (h+2)) (seam : Seam f)
    (count : total (h+2) L f = s+L) :
    5*s ≤ (3*h+1)*L ∧ (5*s = (3*h+1)*L → h%5 = 3) := by
  have e := density_upper bin ok px py
  constructor
  · simp only [count, Nat.add_mul, Nat.mul_assoc] at e ⊢
    omega
  intro eq
  have tie : 5 * total (h+2) L f = 3 * ((h+2)*L) := by
    simp only [count, Nat.add_mul, Nat.mul_assoc] at eq ⊢
    omega
  have := equality_period bin ok posL (by omega) px py seam tie
  omega

end GuardStrips.Rigid