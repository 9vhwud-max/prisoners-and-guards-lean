import GuardStrips.WiderStep

/-! Nine freely variable bits on each diagonal corner. Coordinates are
t = min(x,y), d = x-y. A centre index i : Fin 13 has d=i-6. In the
low-level cell routine z=d+8 so no subtraction truncates in a stencil.
Two bits p allow independent choices of the two alternating arm phases. -/
namespace GuardStrips.Band
open Wider

abbrev M := Col 9
abbrev Phase := Fin 4

def cell (p : Phase) (t z : Nat) (a : M) : Nat :=
  if 4 ≤ z ∧ z ≤ 12 then (a.val.testBit (z-4)).toNat
  else if t%5 = 1 then 0
  else if t%5 = 0 ∨ t%5 = 2 then 1
  else (t%5 + (z-8 + (8-z)) + 1 + (p.val.testBit (if z < 8 then 1 else 0)).toNat)%2

/-- Closed window at offset i-6, sliced by layer 0,1,2 relative to t-1. -/
def slice (p : Phase) (t s : Nat) (i : Fin 13) (a : M) : Nat :=
  ((List.range 9).map fun j =>
    let x := i.val-6 + j/3
    let y := 6-i.val + j%3
    if min x y = s then cell p (t-1+s) (i.val+2+j/3-j%3) a else 0).sum

def allowed (p : Phase) (t : Nat) (a b c : M) : Bool :=
  (List.finRange 13).all fun i =>
    if cell p t (i.val+2) b = 0 then true
    else decide (slice p t 0 i a + (slice p t 1 i b + slice p t 2 i c) ≤ 5)

structure Cache where
  full : Nat
  masks : Vector (Vector Nat 7) 13
  used : Vector (Vector Nat 512) 13
  next : Vector (Vector Nat 512) 13

def cache (p : Phase) (t : Nat) : Cache :=
  { full := permit fun _ : M => true
    masks := Vector.ofFn fun i => Vector.ofFn fun d => permit fun a : M =>
      decide (slice p t 0 i a + d.val ≤ 5)
    used := Vector.ofFn fun i => Vector.ofFn fun b =>
      if cell p t (i.val+2) b = 0 then 10 else slice p t 1 i b
    next := Vector.ofFn fun i => Vector.ofFn (slice p t 2 i) }

def row (e : Cache) (b c : M) (i : Fin 13) : Nat :=
  let x := e.used[i.val][b.val]
  if x = 10 then e.full
  else
    let d := min (x + e.next[i.val][c.val]) 6
    e.masks[i.val][d]'(by unfold d; omega)

def mask (e : Cache) (b c : M) (l : List (Fin 13)) : Nat :=
  l.foldr (fun i m => row e b c i &&& m) e.full

/-- Keep a separate sentinel for an empty centre. -/
def clipped (p : Phase) (t : Nat) (i : Fin 13) (b : M) :=
  if cell p t (i.val+2) b = 0 then 10 else min 6 (slice p t 1 i b)

def make (p : Phase) (t : Nat) : Cache :=
  { cache p t with used := Vector.ofFn fun i => Vector.ofFn (clipped p t i) }

def test (p : Phase) (t : Nat) (a b c : M) (i : Fin 13) : Bool :=
  if cell p t (i.val+2) b = 0 then true
  else decide (slice p t 0 i a + (slice p t 1 i b + slice p t 2 i c) ≤ 5)

theorem row_ok (p t b c i) :
    row (make p t) b c i = permit (fun a => test p t a b c i) := by
  have aux (x : Nat) : min 6 x ≠ 10 := by omega
  by_cases h : cell p t (i.val+2) b = 0
  · simp [row,make,cache,clipped,h,test]
  simp only [row,make,cache,Vector.getElem_ofFn,clipped,ite_eq_right h,ite_eq_right (aux _)]
  apply congrArg permit
  funext a
  simp only [test,ite_eq_right h]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (show slice p t 0 i a + min (min 6 (slice p t 1 i b) + slice p t 2 i c) 6 ≤ 5 ↔
    slice p t 0 i a + (slice p t 1 i b + slice p t 2 i c) ≤ 5 from by omega)

theorem mask_ok (p t b c) (l : List (Fin 13)) :
    mask (make p t) b c l = permit (fun a => l.all (test p t a b c)) := by
  induction l with
  | nil => simp only [mask, List.foldr_nil, List.all_nil, make, cache]
  | cons i is ih =>
    change row _ _ _ _ &&& mask _ _ _ is = _
    rw [ih, row_ok, permit_and]
    simp only [List.all_cons]

def run (v : Layer 9) (p : Phase) (t : Nat) : Layer 9 :=
  let e := make p t
  let l := List.finRange 13
  let r : Vector Bins 512 := Vector.ofFn fun b : M =>
    bins fun a : M => shift (2 * pop a) (read v a b)
  tab (fun b c => pick r[b.val] (mask e b c l))

theorem spec (v : Layer 9) (p : Phase) (t : Nat) (b c : M) :
    read (run v p t) b c =
      choose (2^9) (fun a : M => if allowed p t a b c then shift (2 * pop a) (read v a b) else none) := by
  simp only [run,read_tab,Vector.getElem_ofFn]
  exact pick_eq (mask_ok p t b c _)

def Reaches (s : Nat) (v : Best) : Prop :=
  ∃ j u, v = some (j,u) ∧ s ≤ j

theorem reach_combine {s : Nat} {v u : Best} (h : Reaches s v ∨ Reaches s u) :
    Reaches s (combine v u) := by
  match v,u with
  | none, y => simpa [combine,Reaches] using h
  | some x, none => simpa [combine,Reaches] using h
  | some (n,x), some (m,y) =>
    simp only [combine]
    simp [Reaches] at h
    split
    · exact ⟨_,_,rfl,by omega⟩
    · split <;> exact ⟨_,_,rfl,by omega⟩

theorem reach_choose {s : Nat} {f : M → Best} {a : M} (ha : Reaches s (f a)) :
    Reaches s (choose 512 f) := by
  suffices aux : ∀ l : List M, a ∈ l → Reaches s (collect l f) from
    aux _ (List.mem_finRange a)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h
    apply reach_combine
    rcases List.mem_cons.mp h with rfl | tail
    · exact Or.inl ha
    · exact Or.inr (ih tail)

theorem extend {v : Layer 9} {s : Nat} {p : Phase} {t : Nat} {a b c : M}
    (h : Reaches s (read v a b)) (ok : allowed p t a b c = true) :
    Reaches (s + 2*pop a) (read (run v p t) b c) := by
  rw [spec]
  apply reach_choose (a := a)
  obtain ⟨j,u,e,le⟩ := h
  simp only [ok,ite_true,e,shift]
  exact ⟨_,_,rfl,Nat.add_le_add_right le _⟩

end GuardStrips.Band
