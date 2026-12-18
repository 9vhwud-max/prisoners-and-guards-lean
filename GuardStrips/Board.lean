import GuardStrips.Best

/-! Columns are bit masks; a list stores the rightmost column first. -/
namespace GuardStrips

abbrev Col (h : Nat) := Fin (2 ^ h)
abbrev Board (h : Nat) := List (Col h)

variable {h : Nat}

def pop (b : Col h) : Nat := (List.range h).countP b.val.testBit

def score : Board h → Nat
  | [] => 0
  | b :: xs => pop b + score xs

/-- The rows of the closed neighbourhood at row i, clipped to the board. -/
def rows (h i : Nat) : List Nat :=
  (if i = 0 then [] else [i-1]) ++ [i] ++ (if i+1 < h then [i+1] else [])

/-- `none` denotes an absent column, not an all-guard column.
In a window of area A containing q prisoners including the centre,
the centre sees q-1 prisoners and A-q guards. -/
def good (a : Option (Col h)) (b : Col h) (c : Option (Col h)) : Bool :=
  let cols := a.toList ++ [b] ++ c.toList
  (List.range h).all fun i =>
    !b.val.testBit i || (
      let rs := rows h i
      let q := (cols.map fun x => rs.countP x.val.testBit).sum
      let area := rs.length * cols.length
      decide (q - 1 ≤ area - q))

/-- Check each column in the list, with a possible neighbour on the right. -/
def checkFrom : Option (Col h) → Board h → Prop
  | _, [] => True
  | c, b :: xs => good xs.head? b c = true ∧ checkFrom (some b) xs

def Valid (n : Nat) (xs : Board h) : Prop := xs.length = n ∧ checkFrom none xs

/-- Exactly s prisoners are achievable and optimal. The bit is true
iff there is just one maximizer, without identifying symmetries. -/
def Result (h n s : Nat) (u : Bool) : Prop :=
  (∀ x : Board h, Valid n x → score x ≤ s) ∧
  ∃ x : Board h, Valid n x ∧ score x = s ∧
    (u = true ↔ ∀ y : Board h, Valid n y → score y = s → y = x)

/-- k columns before the last pair (a,b); all except b have been checked. -/
def Pending (k : Nat) (a b : Col h) (x : Board h) : Prop :=
  ∃ ys, x = b :: a :: ys ∧ ys.length = k ∧ checkFrom (some b) (a :: ys)

theorem heads {a b c d : Col h} {x : Board h} {k : Nat}
    (p : Pending k a b x) (q : Pending k c d x) : a = c ∧ b = d := by
  obtain ⟨ys, rfl, _⟩ := p
  obtain ⟨zs, eq, _⟩ := q
  simp at eq
  exact ⟨eq.2.1, eq.1⟩

theorem pending_step (k : Nat) (b c : Col h) (x : Board h) :
    Pending (k + 1) b c x ↔
      ∃ y, (∃ a, good (some a) b (some c) = true ∧ Pending k a b y) ∧ x = c :: y := by
  constructor
  · rintro ⟨ys, rfl, len, ok⟩
    cases ys with
    | nil => simp at len
    | cons a zs =>
      exact ⟨b :: a :: zs, ⟨a, ok.1, zs, rfl, Nat.succ.inj len, ok.2⟩, rfl⟩
  · rintro ⟨_, ⟨a, good', zs, rfl, len, ok⟩, rfl⟩
    exact ⟨a :: zs, rfl, by simp [len], good', ok⟩

theorem valid_iff (k : Nat) (x : Board h) :
    Valid (k + 2) x ↔ ∃ b a, good (some a) b none = true ∧ Pending k a b x := by
  constructor
  · rintro ⟨len, ok⟩
    match x with
    | [] | [_] => simp at len
    | b :: a :: xs =>
      exact ⟨b, a, ok.1, xs, rfl, Nat.succ.inj (Nat.succ.inj len), ok.2⟩
  · rintro ⟨b, a, ok, ys, rfl, len, rest⟩
    exact ⟨by simp [len], ok, rest⟩

theorem prepend {P : Board h → Prop} {r : Best} (hr : Describes score P r) (c : Col h) :
    Describes score (fun x => ∃ y, P y ∧ x = c :: y) (shift (pop c) r) := by
  match r with
  | none =>
    rintro _ ⟨y, hy, _⟩
    exact hr y hy
  | some (s, u) =>
    obtain ⟨ub, y, py, wy, uy⟩ := hr
    refine ⟨?_, c :: y, ⟨y, py, rfl⟩, by simp [score, wy, Nat.add_comm], uy.trans ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [score, Nat.add_comm]
      exact Nat.add_le_add_right (ub z hz) _
    · constructor
      · rintro uniq _ ⟨z, hz, rfl⟩ eq
        rw [score, Nat.add_comm] at eq
        rw [uniq z hz (Nat.add_right_cancel eq)]
      · intro uniq z pz wz
        have e := uniq (c :: z) ⟨z, pz, rfl⟩ (by simp [score, wz, Nat.add_comm])
        exact (List.cons.inj e).2

end GuardStrips
