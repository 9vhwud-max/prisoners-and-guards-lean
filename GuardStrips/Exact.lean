import GuardStrips.Transfer

/-! A second version of the same transfer, this time retaining exact counts. -/
namespace GuardStrips.Exact

abbrev Entry := Option (Nat × Nat)
abbrev Table (h : Nat) := Grid h Entry

def merge : Entry → Entry → Entry
  | none, y => y
  | x, none => x
  | some (n,u), some (m,v) =>
    if n > m then some (n,u) else if m > n then some (m,v) else some (n,u+v)

def addScore (d : Nat) : Entry → Entry
  | none => none
  | some (s,u) => some (s+d,u)

def sumOver {ι : Type} (is : List ι) (f : ι → Entry) : Entry :=
  is.foldr (fun i v => merge (f i) v) none

def pick (n : Nat) (f : Fin n → Entry) : Entry := sumOver (List.finRange n) f

variable {h : Nat}

def start (h : Nat) : Table h :=
  tab fun a b =>
    if good none a (some b) then some (score [b,a], 1) else none

def advance (t : Moves h) (v : Table h) : Table h :=
  tab fun b c =>
    let allowed := read t b c
    addScore (pop c) (pick (2^h) fun a =>
      if allowed[a.val] then read v a b else none)

def close (v : Table h) : Entry :=
  pick (2^h) fun b => pick (2^h) fun a =>
    if good (some a) b none then read v a b else none

def iterate (t : Moves h) : Nat → Table h
  | 0 => start h
  | k + 1 => advance t (iterate t k)

def table (h k : Nat) : Table h := iterate (moves h) k

theorem table_succ (h k : Nat) : table h (k+1) = advance (moves h) (table h k) := by
  simp only [table, iterate]

/-- An exhaustive, duplicate-free list of exactly the optimal placements. -/
def Census (h n s c : Nat) : Prop :=
  (∀ x : Board h, Valid n x → score x ≤ s) ∧
  ∃ xs : List (Board h), xs.Nodup ∧ xs.length = c ∧ xs ≠ [] ∧
    ∀ x, x ∈ xs ↔ Valid n x ∧ score x = s

def count (n : Nat) : Nat :=
  let k := n / 3
  if n % 3 = 0 then 2^k
  else if n % 3 = 1 then 2^(k-2) * (9*k^2 + 31*k + 32)
  else 2^k * (3*k + 4)

end GuardStrips.Exact
