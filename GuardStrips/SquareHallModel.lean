import GuardStrips.RingLocal

/-! The disagreement graph of two ordinary (nonperiodic) square boards.
All points are in zero-based (column, row) order, including boundary points. -/
namespace GuardStrips.SquareHall
open Rings

abbrev Point := Nat × Nat

def cells (n : Nat) : List Point :=
  (List.range n).flatMap fun y => (List.range n).map fun x => (x,y)

def extras (n : Nat) (f g : Field) : List Point :=
  (cells n).filter fun p => decide (f p.1 p.2 = 1 ∧ g p.1 p.2 = 0)

abbrev holes (n : Nat) (f g : Field) := extras n g f

def close (p q : Point) : Prop :=
  p.1 ≤ q.1+2 ∧ q.1 ≤ p.1+2 ∧ p.2 ≤ q.2+2 ∧ q.2 ≤ p.2+2

theorem close_comm {p q : Point} : close p q ↔ close q p := by unfold close; omega

theorem cells_mem {n : Nat} {p : Point} : p ∈ cells n ↔ p.1 < n ∧ p.2 < n := by
  rcases p with ⟨x,y⟩
  simp [cells]
  <;> grind

theorem cells_nodup (n : Nat) : (cells n).Nodup := by
  unfold cells List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (by intro x y ne eq; exact ne (congrArg Prod.fst eq)) List.nodup_range
  · refine List.Pairwise.imp ?_ List.nodup_range
    intro a b ne x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.snd eq)

theorem extras_mem {n : Nat} {f g : Field} {p : Point} :
    p ∈ extras n f g ↔ p.1 < n ∧ p.2 < n ∧ f p.1 p.2 = 1 ∧ g p.1 p.2 = 0 := by
  simp only [extras, List.mem_filter, cells_mem, decide_eq_true_eq, and_assoc]

theorem holes_mem {n : Nat} {f g : Field} {p : Point} :
    p ∈ holes n f g ↔ p.1 < n ∧ p.2 < n ∧ g p.1 p.2 = 1 ∧ f p.1 p.2 = 0 :=
  extras_mem

theorem extras_nodup (n : Nat) (f g : Field) : (extras n f g).Nodup :=
  List.Nodup.sublist List.filter_sublist (cells_nodup n)

theorem holes_nodup (n : Nat) (f g : Field) : (holes n f g).Nodup :=
  extras_nodup n g f

theorem total_cells (n : Nat) (f : Field) :
    total n f = ((cells n).map fun p => f p.1 p.2).sum := by
  unfold total cells
  generalize List.range n = l
  suffices ∀ ys : List Nat,
      (ys.map fun y => (l.map fun x => f x y).sum).sum =
      ((ys.flatMap fun y => l.map fun x => (x,y)).map fun p => f p.1 p.2).sum from this l
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,ih]

end GuardStrips.SquareHall
