import GuardStrips.PatchRow

/-!
# From packed row maxima to exact period-boundary score tables

The two editable masks are recorded in chronological order, so the
matrix entry for state (a,b) is indexed by row b, column a. At a step
ending at (b,c), maximize over a first, then add the gain of c. Frozen
bits, including the middle row, are supplied by the periodic frames.
-/

namespace GuardStrips.PatchTransfer

abbrev State (w : Nat) := Fin (2^w) × Fin (2^w)
abbrev Scores (w : Nat) := State w → Int

/-- Each function is read only at phase i modulo the period. -/
structure Strip (w : Nat) where
  first : Nat → Nat
  middle : Nat → Nat
  last : Nat → Nat
  reward : Nat → Fin (2^w) → Int
  first_clear : ∀ i, Clear w (first i)
  last_clear : ∀ i, Clear w (last i)

variable {w d n k : Nat} {S : Strip w} {x y : State w} {p : Scores w}

def Strip.edge (s : Strip w) : Edges (State w) := fun i u v q =>
  u.2 = v.1 ∧ Allowed w (s.first i) (pack (s.middle i) v.1.val)
    (s.last i) u.1.val v.2.val ∧ q = s.reward i v.2

def lookup (p : Scores w) (b : Fin (2^w)) (a : Nat) : Int :=
  if h : a < 2^w then p (⟨a,h⟩,b) else -128

def Strip.raw (s : Strip w) (i : Nat) (p : Scores w) (y : State w) : Int :=
  best w (s.first i) (pack (s.middle i) y.1.val) (s.last i) (lookup p y.1) y.2.val

def Strip.step (s : Strip w) (i : Nat) (p : Scores w) (y : State w) : Int :=
  if -128 < s.raw i p y then s.raw i p y + s.reward i y.2 else -128

def Strip.safe (s : Strip w) (i : Nat) (p : Scores w) : Prop :=
  ∀ y, -128 < s.raw i p y →
    -128 < s.raw i p y + s.reward i y.2 ∧ s.raw i p y + s.reward i y.2 ≤ 127

private theorem raw_correct (S : Strip w) (i : Nat) (hp : ∀ t, p t ≤ 127) (y : State w) :
    (∀ x q, S.edge i x y q → p x ≤ S.raw i p y) ∧
    (-128 < S.raw i p y → ∃ x, S.edge i x y (S.reward i y.2) ∧ p x = S.raw i p y) := by
  have l (a : Nat) (ha : a < 2^w) : lookup p y.1 a ≤ 127 := by
    rw [lookup,dite_eq_left ha]
    exact hp _
  obtain ⟨upper,attain⟩ := row_exact (S.first_clear i) (S.last_clear i)
    (pack (S.middle i) y.1.val) l y.2.isLt
  constructor
  · rintro ⟨a,b⟩ q ⟨e,t,_⟩
    change b = y.1 at e
    subst b
    have h := upper a.val a.isLt t
    rw [lookup,dite_eq_left a.isLt] at h
    exact h
  · intro h
    obtain ⟨a,ha,ok,score⟩ := attain h
    rw [lookup,dite_eq_left ha] at score
    exact ⟨(⟨a,ha⟩,y.1),⟨rfl,ok,rfl⟩,score⟩

/-- The operational assumptions checked by the transfer: a single
initial state, exact updates, and no finite score outside [-127,127]. -/
structure Run (d : Nat) (s : Strip w) (x : State w) (T : Nat → Scores w) (len : Nat) : Prop where
  start : ∀ y, T 0 y = if x=y then 0 else -128
  next : ∀ i, i < len → T (i+1) = s.step (i%d) (T i)
  safe : ∀ i, i < len → s.safe (i%d) (T i)

variable {T : Nat → Scores w} {len : Nat}

private theorem one_edge {a : Int} (p : Walk d S.edge (0+n) 1 x y a) :
    S.edge (n%d) x y a := by
  cases p with
  | cons e q =>
    cases q
    simpa using e

private theorem invariant (run : Run d S x T len) (hn : n ≤ len) :
    ∀ y, (-128 ≤ T n y ∧ T n y ≤ 127) ∧
      (∀ a, Walk d S.edge 0 n x y a → -128 < T n y ∧ a ≤ T n y) ∧
      (-128 < T n y → Walk d S.edge 0 n x y (T n y)) := by
  induction n with
  | zero =>
    intro y
    rw [run.start]
    constructor
    · split <;> omega
    constructor
    · intro a walk
      cases walk
      simp
    · split
      · rename_i e
        subst y
        exact fun _ => Walk.nil _ _
      · intro e
        omega
  | succ n ih =>
    intro y
    have prev := ih (by omega)
    have safe := run.safe n hn y
    obtain ⟨upper,realized⟩ := raw_correct S (n%d) (p:=T n) (fun z => (prev z).1.2) y
    rw [run.next n hn,Strip.step]
    constructor
    · split <;> first | exact ⟨Int.le_of_lt (safe (by assumption)).1,(safe (by assumption)).2⟩ | omega
    constructor
    · intro a walk
      obtain ⟨z,b,q,h,e,rfl⟩ := walk.split
      have step := one_edge e
      obtain ⟨valid,le⟩ := (prev z).2.1 b h
      have bound := upper z q step
      have live : -128 < S.raw (n%d) (T n) y := by omega
      rw [ite_eq_left live,step.2.2]
      exact ⟨(safe live).1,by omega⟩
    · split
      · rename_i live
        intro _
        obtain ⟨z,step,eq⟩ := realized live
        have prior := (prev z).2.2 (by omega)
        rw [eq] at prior
        have tail : Walk d S.edge (0+n) 1 z y (S.reward (n%d) y.2) := by
          have w' := Walk.cons (d:=d) (E:=S.edge) (i:=0+n) (by simpa using step :
            S.edge ((0+n)%d) z y (S.reward (n%d) y.2)) (Walk.nil (0+n+1) y)
          simpa using w'
        exact prior.append tail
      · intro e
        omega

theorem score_exact (run : Run d S x T len) (enough : k*d ≤ len) :
    Exact d S.edge x k (T (k*d)) := by
  have h := invariant run enough
  refine ⟨fun y => (h y).1.1,fun y a p => ((h y).2.1 a p).1,
    fun y a p => ((h y).2.1 a p).2,?_,?_⟩
  · rintro y ⟨a,p⟩
    exact (h y).2.2 ((h y).2.1 a p).1
  · intro y empty
    have := (h y).1.1
    have off : ¬ -128 < T (k*d) y := fun live => empty ⟨_,(h y).2.2 live⟩
    omega

/-- A proof-producing numerical checker would still need to establish
the concrete run, equality of the two totals and the origin score. -/
theorem score_no_gain (hd : 0 < d) {r : Nat → State w} (base : Baseline d S.edge r)
    (run : Run d S (r 0) T len) (enough : (k+1)*d ≤ len)
    (xs : List (State w)) (covers : ∀ y, y ∈ xs)
    (same : (xs.map (fun y => T (k*d) y+128)).sum =
      (xs.map (fun y => T ((k+1)*d) y+128)).sum)
    (origin : T (k*d) (r 0) ≤ 0)
    {i n : Nat} {a : Int} (p : Walk d S.edge i n (r (i%d)) (r ((i+n)%d)) a) :
    a ≤ 0 := by
  have small : k*d ≤ len := by rw [Nat.succ_mul] at enough; omega
  have A := score_exact run small
  have B := score_exact run enough
  exact no_gain hd base A B (table_eq base A B xs covers same) origin p

end GuardStrips.PatchTransfer
