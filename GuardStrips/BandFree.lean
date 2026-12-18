import GuardStrips.BandOver

/-!
# Free diagonal words

This separate relaxation has no arm pattern: every site outside the
nine-bit band is vacant. The predecessor masks therefore depend on
neither the phase nor the layer. We reuse the certified bitset transfer,
including the reachability relation of BandLocal.
-/
namespace GuardStrips.Band.Free
open Wider

def cell (z : Nat) (a : M) : Nat :=
  if 4 ≤ z ∧ z ≤ 12 then (a.val.testBit (z-4)).toNat else 0

/-- Closed window at offset i-6, sliced by layer 0,1,2 relative to t-1. -/
def slice (s : Nat) (i : Fin 13) (a : M) : Nat :=
  ((List.range 9).map fun j =>
    let x := i.val-6 + j/3
    let y := 6-i.val + j%3
    if min x y = s then cell (i.val+2+j/3-j%3) a else 0).sum

def allowed (a b c : M) : Bool :=
  (List.finRange 13).all fun i =>
    if cell (i.val+2) b = 0 then true
    else decide (slice 0 i a + (slice 1 i b + slice 2 i c) ≤ 5)

def cache : Cache :=
  { full := permit fun _ : M => true
    masks := Vector.ofFn fun i => Vector.ofFn fun d => permit fun a : M =>
      decide (slice 0 i a + d.val ≤ 5)
    used := Vector.ofFn fun i => Vector.ofFn fun b =>
      if cell (i.val+2) b = 0 then 10 else slice 1 i b
    next := Vector.ofFn fun i => Vector.ofFn (slice 2 i) }

/-- Keep a separate sentinel for an empty centre. -/
def clipped (i : Fin 13) (b : M) :=
  if cell (i.val+2) b = 0 then 10 else min 6 (slice 1 i b)

def make : Cache :=
  { cache with used := Vector.ofFn fun i => Vector.ofFn (clipped i) }

def test (a b c : M) (i : Fin 13) : Bool :=
  if cell (i.val+2) b = 0 then true
  else decide (slice 0 i a + (slice 1 i b + slice 2 i c) ≤ 5)

theorem row_ok (b c i) :
    row make b c i = permit (fun a => test a b c i) := by
  have aux (x : Nat) : min 6 x ≠ 10 := by omega
  by_cases h : cell (i.val+2) b = 0
  · simp [row,make,cache,clipped,h,test]
  simp only [row,make,cache,Vector.getElem_ofFn,clipped,ite_eq_right h,ite_eq_right (aux _)]
  apply congrArg permit
  funext a
  simp only [test,ite_eq_right h]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (show slice 0 i a + min (min 6 (slice 1 i b) + slice 2 i c) 6 ≤ 5 ↔
    slice 0 i a + (slice 1 i b + slice 2 i c) ≤ 5 from by omega)

theorem mask_ok (b c) (l : List (Fin 13)) :
    mask make b c l = permit (fun a => l.all (test a b c)) := by
  induction l with
  | nil => simp only [mask, List.foldr_nil, List.all_nil, make, cache]
  | cons i is ih =>
    change row _ _ _ _ &&& mask _ _ _ is = _
    rw [ih, row_ok, permit_and]
    simp only [List.all_cons]

def run (v : Layer 9) : Layer 9 :=
  let e := make
  let l := List.finRange 13
  let r : Vector Bins 512 := Vector.ofFn fun b : M =>
    bins fun a : M => shift (2 * pop a) (read v a b)
  tab (fun b c => pick r[b.val] (mask e b c l))

theorem spec (v : Layer 9) (b c : M) :
    read (run v) b c =
      choose (2^9) (fun a : M => if allowed a b c then shift (2 * pop a) (read v a b) else none) := by
  simp only [run,read_tab,Vector.getElem_ofFn]
  exact pick_eq (mask_ok b c _)

theorem extend {v : Layer 9} {s : Nat} {a b c : M}
    (h : Reaches s (read v a b)) (ok : allowed a b c = true) :
    Reaches (s + 2*pop a) (read (run v) b c) := by
  rw [spec]
  apply reach_choose (a := a)
  obtain ⟨j,u,e,le⟩ := h
  simp only [ok,ite_true,e,shift]
  exact ⟨_,_,rfl,Nat.add_le_add_right le _⟩

end GuardStrips.Band.Free
