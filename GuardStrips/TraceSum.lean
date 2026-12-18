import GuardStrips.RigidSum

/-! # Integer summation and the two paths on a cycle

Uniform control of an entire flux profile from one anchored column.
Use *both* arcs to get the factor two, without an absolute-value API.
-/
namespace GuardStrips.Pressure.Trace
abbrev Scalar := Nat → Int
abbrev Surface := Nat → Nat → Int
def acc : Nat → Scalar → Int
  | 0, _ => 0
  | n+1, f => acc n f + f n

def col (m : Nat) (a : Surface) (j : Nat) := acc m fun i => a i j
def mass (m : Nat) (a : Surface) := acc m (col m a)
def flip (a : Surface) : Surface := fun i j => a j i

variable {a b : Scalar} {m : Nat}

@[simp] theorem zero (f : Scalar) : acc 0 f = 0 := rfl
theorem step (n : Nat) (f : Scalar) : acc (n+1) f = acc n f + f n := rfl

theorem mono (h : ∀ i, i < m → a i ≤ b i) : acc m a ≤ acc m b := by
  induction m with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [step,step]
    have := ih (fun i e => h i (by omega))
    have := h n (by omega)
    omega

theorem add (m : Nat) (f g : Scalar) :
    acc m (fun j => f j + g j) = acc m f + acc m g := by
  induction m with
  | zero => simp
  | succ n ih => rw [step,step n f,step n g,ih]; omega

theorem sub (m : Nat) (f g : Scalar) :
    acc m (fun j => f j - g j) = acc m f - acc m g := by
  induction m with
  | zero => simp
  | succ n ih => rw [step,step n f,step n g,ih]; omega

theorem const (m : Nat) (c : Int) : acc m (fun _ => c) = (m:Int)*c := by
  induction m with
  | zero => simp
  | succ n ih => rw [step,ih,Int.natCast_succ,Int.add_mul];omega

theorem mul (m : Nat) (c : Int) (f : Scalar) :
    acc m (fun i => c * f i) = c * acc m f := by
  induction m with
  | zero => simp
  | succ n ih => rw [step,step n f,ih,Int.mul_add]

theorem telescoping (m : Nat) (f : Scalar) :
    acc m (fun j => f (j+1) - f j) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ n ih => rw [step,ih];omega

theorem commute (n m : Nat) (f : Surface) :
    acc n (fun i => acc m (f i)) = acc m (fun j => acc n (fun i => f i j)) := by
  induction n with
  | zero => simp [const]
  | succ k ih =>
    rw [step,ih]
    simp only [step k,add]

theorem transpose (n : Nat) (f : Surface) : mass n (flip f) = mass n f :=
  commute n n f

theorem nat_sum (n : Nat) (f : Nat → Nat) :
    acc n (fun i => (f i : Int)) = (Rigid.sum n f : Int) := by
  induction n with
  | zero => simp [Rigid.sum]
  | succ k ih => rw [step,ih];simp [Rigid.sum,List.range_succ]

theorem nat_mass (n : Nat) (f : Rigid.Grid) :
    mass n (fun i j => (f i j : Int)) = (Rigid.total n n f : Int) := by
  unfold mass col
  rw [← commute n n (fun i j => (f i j : Int))]
  simp only [nat_sum,Rigid.total]

private theorem travel {F q : Scalar}
    (h : ∀ j, F (j+1) - F j ≤ q j) (x y : Nat) (u : x ≤ y) :
    F y - F x ≤ acc y q - acc x q := by
  induction y with
  | zero => have : x=0 := by omega
            subst x;omega
  | succ n ih =>
    by_cases e : x=n+1
    · rw [e];omega
    rw [step]
    have := ih (by omega)
    have := h n
    omega

/-- Any oscillation has to be paid for on both arcs of the period. -/
theorem oscillation {F q : Scalar} (u : F m = F 0)
    (h : ∀ j, -q j ≤ F (j+1) - F j ∧ F (j+1) - F j ≤ q j)
    (s j : Nat) (hs : s ≤ m) (hj : j ≤ m) :
    2 * (F s - F j) ≤ acc m q := by
  have a := travel (F:=F) (q:=q) (fun t => (h t).2)
  have b : ∀ x y, x≤y → (0-F y)-(0-F x) ≤ acc y q - acc x q :=
    travel (F:=fun i => 0-F i) (q:=q) (by intro k; have := h k; omega)
  have z := zero q
  by_cases d : s ≤ j
  · have := b s j d
    have := a 0 s (Nat.zero_le s)
    have := a j m hj
    omega
  have := a j s (by omega)
  have := b 0 j (Nat.zero_le j)
  have := b s m hs
  omega

/-- A complete seam apart from the two ends. -/
theorem anchored {n : Nat} {F : Scalar} {K M : Int} (hn : 5 ≤ n)
    (lo : ∀ i, -M ≤ F i) (on : ∀ i, 1 ≤ i → i+4 ≤ n → K ≤ F i) :
    ((n:Int)-4)*K - 6*M ≤ acc (n+2) F := by
  have aux (k : Nat) (h : k+4≤n) :
      (k:Int)*K - M ≤ acc (k+1) F := by
    induction k with
    | zero => simpa [step] using lo 0
    | succ k ih =>
      rw [step,Int.natCast_succ,Int.add_mul]
      have := ih (by omega)
      have := on (k+1) (by omega) h
      omega
  let k := n-4
  have e : n = k+4 := by unfold k;omega
  have t := aux k (by omega)
  have : (n:Int)-4 = (k:Int) := by omega
  rw [this,e]
  rw [step,step,step,step,step]
  have := lo (k+1)
  have := lo (k+2)
  have := lo (k+3)
  have := lo (k+4)
  have := lo (k+5)
  omega

end GuardStrips.Pressure.Trace
