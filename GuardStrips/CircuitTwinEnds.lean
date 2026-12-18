import GuardStrips.CircuitCostFront

/-! # Both extremities of the earliest antidiagonal

Choosing which endpoint to inspect gives one of two inequalities on
the signed diagonal offset, without assuming any symmetry of the
template. The two selected endpoints are allowed to coincide. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall

def before (left : Bool) (a b : Point) :=
  a.1+a.2 < b.1+b.2 ∨ (a.1+a.2=b.1+b.2 ∧ if left then a.1<b.1 else b.1<a.1)

instance (left : Bool) (a b : Point) : Decidable (before left a b) := by
  unfold before
  infer_instance

def First (left : Bool) (n : Nat) (g : Field) (q : Point) :=
  q ∈ minus n g ∧ ∀ p ∈ minus n g, ¬before left p q

variable {n : Nat} {g : Field} {p q : Point}

private theorem least (left : Bool) (xs : List Point) (pos : 0 < xs.length) :
    ∃ q ∈ xs, ∀ p ∈ xs, ¬before left p q := by
  induction xs with
  | nil => simp at pos
  | cons a xs ih =>
    by_cases b : 0 < xs.length
    · obtain ⟨y,my,minimal⟩ := ih b
      by_cases e : before left a y
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro r u
        rcases List.mem_cons.mp u with rfl|v
        · cases left <;> simp [before]
        have := minimal r v
        cases left <;> simp only [before,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
      refine ⟨y,List.mem_cons_of_mem _ my,?_⟩
      intro r u
      rcases List.mem_cons.mp u with rfl|v
      · exact e
      exact minimal r v
    have eq : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact ⟨a,by simp,by cases left <;> simp [before]⟩

theorem ends (a : First true n g p) (b : First false n g q) :
    p.1 + p.2 = q.1 + q.2 ∧ (p.1:Int)-p.2 ≤ (q.1:Int)-q.2 := by
  have l := a.2 q b.1
  have r := b.2 p a.1
  simp only [before,Bool.false_eq_true,ite_false,ite_true] at l r
  omega

theorem extreme (pos : 0 < (minus n g).length) :
    ∃ left q, First left n g q ∧ (if left then q.1 ≤ q.2+4 else q.2+4 ≤ q.1) := by
  obtain ⟨x,mx,hx⟩ := least true (minus n g) pos
  obtain ⟨y,my,hy⟩ := least false (minus n g) pos
  have := ends (n:=n) (g:=g) (p:=x) (q:=y) ⟨mx,hx⟩ ⟨my,hy⟩
  by_cases v : x.1 ≤ x.2+4
  · exact ⟨true,x,⟨mx,hx⟩,v⟩
  exact ⟨false,y,⟨my,hy⟩,show y.2+4 ≤ y.1 by omega⟩

end GuardStrips.SquareHall.RigidCut.Cost.Twin
