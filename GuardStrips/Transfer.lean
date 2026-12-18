import GuardStrips.Board

/-!
The dynamic program. A vector indexed by two columns is materialized at
every step; otherwise evaluating one entry could recompute the previous
layer recursively. The Boolean transition tensor is shared across steps.
-/
namespace GuardStrips

abbrev Grid (h : Nat) (α : Type) := Vector (Vector α (2^h)) (2^h)
abbrev Layer (h : Nat) := Grid h Best
abbrev Moves (h : Nat) := Grid h (Vector Bool (2^h))

variable {h : Nat} {α : Type}

def tab (f : Col h → Col h → α) : Grid h α :=
  Vector.ofFn fun a => Vector.ofFn (f a)

def read (v : Grid h α) (a b : Col h) : α := v[a.val][b.val]

@[simp] theorem read_tab (f : Col h → Col h → α) (a b : Col h) :
    read (tab f) a b = f a b := by simp [read, tab]

theorem grid_ext {v t : Grid h α} (hp : ∀ a b, read v a b = read t a b) : v = t :=
  Vector.ext fun i hi => Vector.ext fun j hj => hp ⟨i,hi⟩ ⟨j,hj⟩

def moves (h : Nat) : Moves h :=
  tab fun b c => Vector.ofFn fun a => good (some a) b (some c)

def initial (h : Nat) : Layer h :=
  tab fun a b =>
    if good none a (some b) then some (score [b,a], true) else none

def step (t : Moves h) (v : Layer h) : Layer h :=
  tab fun b c =>
    let allowed := read t b c
    shift (pop c) (choose (2^h) fun a =>
      if allowed[a.val] then read v a b else none)

def finish (v : Layer h) : Best :=
  choose (2^h) fun b => choose (2^h) fun a =>
    if good (some a) b none then read v a b else none

def run (t : Moves h) : Nat → Layer h
  | 0 => initial h
  | k + 1 => step t (run t k)

/-- Index k corresponds to width k+2. -/
def layer (h k : Nat) : Layer h := run (moves h) k

theorem layer_succ (h k : Nat) : layer h (k+1) = step (moves h) (layer h k) := by
  simp only [layer, run]

theorem layer_spec (k : Nat) (a b : Col h) :
    Describes score (Pending k a b) (read (layer h k) a b) := by
  induction k generalizing a b with
  | zero =>
    change Describes _ _ (read (initial h) a b)
    rw [initial, read_tab]
    have single : Describes score (fun x => x = [b,a]) (some (score [b,a], true)) := by
      simp [Describes]
    refine (single.restrict (good none a (some b))).congr ?_
    intro x
    constructor
    · rintro ⟨ok, rfl⟩
      exact ⟨[], rfl, rfl, ok, trivial⟩
    · rintro ⟨ys, rfl, len, ok⟩
      have e := List.length_eq_zero_iff.mp len
      subst ys
      exact ⟨ok.1, rfl⟩
  | succ k ih =>
    rw [layer_succ, step, read_tab]
    let P := fun (i : Col h) (x : Board h) =>
      good (some i) a (some b) = true ∧ Pending k i a x
    have disj : ∀ i j x, P i x → P j x → i = j :=
      fun _ _ _ u v => (heads u.2 v.2).1
    have hh := choose_spec (A := P)
      (fun i => (ih i a).restrict (good (some i) a (some b))) disj
    simp only [moves, read_tab, Vector.getElem_ofFn]
    exact (prepend hh b).congr fun x => (pending_step k a b x).symm

theorem finish_spec (h k : Nat) :
    Describes (score (h := h)) (Valid (k+2)) (finish (layer h k)) := by
  let P := fun (b a : Col h) (x : Board h) => good (some a) b none = true ∧ Pending k a b x
  have left (b : Col h) :=
    choose_spec (A := P b) (fun a => (layer_spec k a b).restrict (good (some a) b none))
      (fun _ _ _ u v => (heads u.2 v.2).1)
  have disj : ∀ b c x, (∃ a, P b a x) → (∃ a, P c a x) → b = c := by
    rintro b c x ⟨a, _, u⟩ ⟨d, _, v⟩
    exact (heads u v).2
  exact (choose_spec left disj).congr fun x => (valid_iff k x).symm

def raiseAll (d : Nat) (v : Layer h) : Layer h :=
  tab fun a b => shift d (read v a b)

theorem shift_gate (d : Nat) (b : Bool) (r : Best) :
    (if b then shift d r else none) = shift d (if b then r else none) := by
  cases b <;> rfl

theorem step_shift (t : Moves h) (d : Nat) (v : Layer h) :
    step t (raiseAll d v) = raiseAll d (step t v) := by
  apply grid_ext
  intro b c
  simp only [step, raiseAll, read_tab, shift_gate, choose_shift]
  exact shift_comm _ _ _

theorem finish_shift (d : Nat) (v : Layer h) :
    finish (raiseAll d v) = shift d (finish v) := by
  simp only [finish, raiseAll, read_tab, shift_gate, choose_shift]

/-- A single full-vector equality implies the whole infinite tail. -/
theorem propagate {a p d : Nat}
    (eq : layer h (a+p) = raiseAll d (layer h a)) {k : Nat} (hk : a ≤ k) :
    layer h (k+p) = raiseAll d (layer h k) := by
  induction hk with
  | refl => exact eq
  | @step k _ ih =>
    rw [Nat.succ_add, layer_succ, layer_succ h k, ih, step_shift]

end GuardStrips
