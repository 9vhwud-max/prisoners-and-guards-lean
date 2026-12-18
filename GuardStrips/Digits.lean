import GuardStrips.Gap

/-!
An ordinary-integer formula, not a max-plus algorithm.
The middle operator has only nonnegative entries and is applied by ordinary
sums and products. At the chosen radix the location of the highest bit
of one scalar gives the exact answer. No matrix from a previous size occurs.
-/
namespace GuardStrips.Digits

variable {h : Nat}

def sigma (q : Nat) (f : Fin q → Nat) : Nat :=
  ((List.finRange q).map f).sum

abbrev Vec (h : Nat) := Grid h Nat

def left (h B : Nat) : Vec h := tab fun a b =>
  if good none a (some b) then B^(score [b,a]) else 0

def transfer (B : Nat) (v : Vec h) : Vec h := tab fun b c =>
  (sigma (2^h) fun a => if good (some a) b (some c) then read v a b else 0) * B^pop c

def power (h B : Nat) : Nat → Vec h
  | 0 => left h B
  | k+1 => transfer B (power h B k)

def right (v : Vec h) : Nat :=
  sigma (2^h) fun b => sigma (2^h) fun a =>
    if good (some a) b none then read v a b else 0

def Z (h k B : Nat) : Nat := right (power h B k)

/-- For height h and width k+2 use blocks of h*(k+2)+1 bits. -/
def value (h k : Nat) : Nat :=
  let t := h*(k+2)+1
  (Z h k (2^t)).log2 / t

def square (n : Nat) : Nat :=
  if n < 2 then n else value n (n-2)

/-- A scalar represents a top exponent, with at most K contributing terms. -/
def Enc (B K : Nat) : Best → Nat → Prop
  | none, z => z = 0
  | some (s,_), z => B^s ≤ z ∧ z ≤ K * B^s

variable {B K L x y : Nat} {r s : Best}

theorem Enc.masked (e : Enc B K r x) (b : Bool) :
    Enc B K (if b then r else none) (if b then x else 0) := by
  cases b
  · exact (rfl : (0:Nat) = 0)
  · exact e

theorem Enc.bump (e : Enc B K r x) (d : Nat) :
    Enc B K (shift d r) (x*B^d) := by
  cases r with
  | none => simp [Enc, shift] at e ⊢; simp [e]
  | some p =>
    rcases p with ⟨a,b⟩
    simp only [shift, Enc, Nat.pow_add, ← Nat.mul_assoc] at e ⊢
    exact ⟨Nat.mul_le_mul_right _ e.1, Nat.mul_le_mul_right _ e.2⟩

private theorem sum_right {i j : Nat} (pos : 0 < B)
    (p : B^i ≤ x ∧ x ≤ K * B^i) (q : B^j ≤ y ∧ y ≤ L * B^j)
    (h : i ≤ j) : B^j ≤ x+y ∧ x+y ≤ (K+L)*B^j := by
  rw [Nat.add_mul]
  exact ⟨by omega, Nat.add_le_add (Nat.le_trans p.2
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos h))) q.2⟩

theorem Enc.plus (pos : 0 < B) (u : Enc B K r x) (v : Enc B L s y) :
    Enc B (K+L) (combine r s) (x+y) := by
  rcases r with _ | ⟨i,a⟩ <;> rcases s with _ | ⟨j,b⟩
  · simp [Enc, combine] at *; omega
  · simp only [Enc, combine, Nat.add_mul] at *; omega
  · simp only [Enc, combine, Nat.add_mul] at *; omega
  · simp only [Enc] at u v
    simp only [combine]
    split
    · rw [Nat.add_comm K, Nat.add_comm x]
      exact sum_right pos v u (by omega)
    · split
      · exact sum_right pos u v (by omega)
      · have eq : i = j := by omega
        subst i
        exact sum_right pos u v (by omega)

theorem sum_valid (pos : 0 < B) {q : Nat} {f : Fin q → Best} {g : Fin q → Nat}
    (e : ∀ i, Enc B K (f i) (g i)) :
    Enc B (q*K) (choose q f) (sigma q g) := by
  suffices p : ∀ l : List (Fin q),
      Enc B (l.length*K) (collect l f) (l.map g).sum by
    simpa only [choose, sigma, List.length_finRange] using p (List.finRange q)
  intro l
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons, Nat.succ_mul, Nat.add_comm (is.length*K), List.map_cons,
      List.sum_cons]
    exact Enc.plus pos (e i) ih

theorem entry (h k : Nat) (pos : 0 < B) (a b : Col h) :
    Enc B ((2^h)^k) (read (layer h k) a b) (read (power h B k) a b) := by
  induction k generalizing a b with
  | zero =>
    change Enc _ _ (read (initial h) a b) (read (left h B) a b)
    rw [initial, left, read_tab, read_tab]
    split <;> simp [Enc]
  | succ k ih =>
    rw [layer_succ, step, read_tab, power, transfer, read_tab,
      Nat.pow_succ, Nat.mul_comm ((2^h)^k)]
    simp only [moves, read_tab, Vector.getElem_ofFn]
    exact (sum_valid pos (fun i => (ih i a).masked (good (some i) a (some b)))).bump _

theorem scalar (h k : Nat) (pos : 0 < B) :
    Enc B ((2^h)^(k+2)) (finish (layer h k)) (Z h k B) := by
  have p : (2^h)^(k+2) = 2^h * (2^h * (2^h)^k) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm ((2^h)^k), Nat.mul_comm (2^h * _)]
  rw [p]
  exact sum_valid pos (fun b => sum_valid pos (fun a =>
    (entry h k pos a b).masked (good (some a) b none)))

theorem decode {B t s z K : Nat} (big : K < B) (base : B = 2^t)
    (hz : B^s ≤ z ∧ z ≤ K * B^s) : z.log2 / t = s := by
  have pos : 0 < B := by omega
  have nz : z ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos pos) hz.1)
  apply Nat.div_eq_of_lt_le
  · rw [Nat.le_log2 nz, Nat.mul_comm, Nat.pow_mul, ← base]
    exact hz.1
  · rw [Nat.log2_lt nz, Nat.mul_comm, Nat.pow_mul, ← base,
      Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt hz.2 (Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos pos))

theorem formula (h k : Nat) : ∃ u, Result h (k+2) (value h k) u := by
  obtain ⟨s, u, e⟩ := terminal_exists h k
  let t := h*(k+2)+1
  have p := scalar h k (B := 2^t) (by exact Nat.pow_pos (by decide))
  have a := finish_spec h k
  rw [e] at p a
  have cap : (2^h)^(k+2) < 2^t := by
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have eq : value h k = s := decode cap rfl p
  rw [eq]
  exact ⟨u,a⟩

theorem square_formula (n : Nat) (hn : 2 ≤ n) :
    ∃ u, Result n n (square n) u := by
  have e := formula n (n-2)
  rw [Nat.sub_add_cancel hn] at e
  simpa [square, show ¬ n < 2 by omega] using e

end GuardStrips.Digits
