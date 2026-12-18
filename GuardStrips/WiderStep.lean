import GuardStrips.WiderMasks
import GuardStrips.Transfer

/-!
The local test for three columns is an intersection of row predicates.
For a fixed row and fixed total in the last two columns of its window
there is only one admissibility mask for the predecessor column.
There are just seven possible totals (from zero to six).
-/
namespace GuardStrips.Wider
variable {n h : Nat}

theorem permit_and (f g : Fin n → Bool) :
    permit f &&& permit g = permit (fun i => f i && g i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and,Bool.and_eq_true,permit_iff]
  constructor
  · rintro ⟨⟨i,p,s⟩,⟨k,q,t⟩⟩
    have e := same s t
    subst k
    exact ⟨i,⟨p,q⟩,s⟩
  · rintro ⟨i,⟨p,q⟩,s⟩
    exact ⟨⟨i,p,s⟩,⟨i,q,s⟩⟩

def hits (i : Fin h) (a : Col h) : Nat := (rows h i.val).countP a.val.testBit

theorem small (i : Fin h) (a : Col h) : hits i a ≤ 3 := by
  unfold hits
  apply Nat.le_trans List.countP_le_length
  unfold rows
  split <;> split <;> simp

def threshold (i : Fin h) (t : Nat) (a : Col h) : Bool :=
  let q := hits i a + t
  decide (q-1 ≤ (rows h i.val).length * 3 - q)

def test (a b c : Col h) (i : Fin h) : Bool :=
  if b.val.testBit i.val then threshold i (hits i b + hits i c) a else true

theorem tests_good (a b c : Col h) :
    ((List.finRange h).all (test a b c)) = good (some a) b (some c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [good,List.all_eq_true,List.mem_finRange,List.mem_range,forall_const]
  constructor
  · intro all i hi
    have e := all ⟨i,hi⟩
    cases bit : b.val.testBit i
    · simp
    · simpa [test,bit,threshold,hits] using e
  · intro all i
    have e := all i.val i.isLt
    cases bit : b.val.testBit i.val
    · simp [test,bit]
    · simpa [test,bit,threshold,hits] using e

structure Index (h : Nat) where
  allMasks : Nat
  counts : Vector (Vector Nat (2^h)) h
  predicate : Vector (Vector Nat 7) h

def index (h : Nat) : Index h :=
  { allMasks := permit fun _ : Col h => true
    counts := Vector.ofFn fun i => Vector.ofFn (hits i)
    predicate := Vector.ofFn fun i => Vector.ofFn fun t => permit (threshold i t.val) }

def filterRow (d : Index h) (b c : Col h) (i : Fin h) : Nat :=
  if b.val.testBit i.val then
    let r := d.counts[i.val]
    let t := min (r[b.val]+r[c.val]) 6
    d.predicate[i.val][t]'(by unfold t; omega)
  else d.allMasks

theorem filterRow_eq (b c : Col h) (i : Fin h) :
    filterRow (index h) b c i = permit fun a => test a b c i := by
  have e : min (hits i b + hits i c) 6 = hits i b + hits i c := Nat.min_eq_left (Nat.add_le_add (small i b) (small i c))
  cases bit : b.val.testBit i.val <;> simp [filterRow,index,e,bit,test]

def filters (d : Index h) (b c : Col h) (l : List (Fin h)) : Nat :=
  l.foldr (fun i t => filterRow d b c i &&& t) d.allMasks

theorem filters_eq (b c : Col h) (l : List (Fin h)) :
    filters (index h) b c l = permit (fun a => l.all (test a b c)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change filterRow _ _ _ _ &&& filters _ _ _ l = _
    rw [ih,filterRow_eq,permit_and]
    simp only [List.all_cons]

def gates (h : Nat) : Grid h Nat :=
  let d := index h
  let l := List.finRange h
  tab fun b c => filters d b c l

theorem gates_eq (b c : Col h) :
    read (gates h) b c = permit (fun a => good (some a) b (some c)) := by
  simp only [gates,read_tab,filters_eq,tests_good]

def rowsOf (v : Layer h) : Vector Bins (2^h) :=
  Vector.ofFn fun b => bins fun a => read v a b

def weights (h : Nat) := Vector.ofFn (pop (h := h))

def advance (g : Grid h Nat) (p : Vector Nat (2^h)) (r : Vector Bins (2^h)) : Layer h :=
  tab fun b c => shift (p[c.val]) (pick r[b.val] (read g b c))

theorem advance_eq (v : Layer h) :
    advance (gates h) (weights h) (rowsOf v) = step (moves h) v := by
  apply grid_ext
  intro b c
  simp only [advance,read_tab,rowsOf,weights,Vector.getElem_ofFn,step,moves]
  rw [pick_eq (gates_eq b c)]

def edges (h : Nat) : Vector Nat (2^h) :=
  Vector.ofFn fun b => permit (fun a => good (some a) b none)

def close (e : Vector Nat (2^h)) (r : Vector Bins (2^h)) : Best :=
  choose (2^h) fun b => pick r[b.val] e[b.val]

theorem close_eq (v : Layer h) :
    close (h := h) (edges h) (rowsOf v) = finish v := by
  simp only [close,edges,rowsOf,Vector.getElem_ofFn,finish]
  congr 1
  funext b
  exact pick_eq rfl

end GuardStrips.Wider
