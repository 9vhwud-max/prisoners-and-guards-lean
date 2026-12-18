import GuardStrips.Exact

/-!
Simultaneous propagation of an affine score shift and a linear relation
on the four multiplicities. This avoids constructing the optimal-edge
subgraph explicitly: all four comparisons in a merge have the same sign.
-/
namespace GuardStrips.Exact

inductive Quad : Entry → Entry → Entry → Entry → Prop
  | empty : Quad none none none none
  | full (s a b c d : Nat) (eq : d + 12*b = 6*c + 8*a) :
    Quad (some (s,a)) (some (s+11,b)) (some (s+22,c)) (some (s+33,d))

variable {x y z t x' y' z' t' : Entry}

theorem Quad.combine (p : Quad x y z t) (q : Quad x' y' z' t') :
    Quad (merge x x') (merge y y') (merge z z') (merge t t') := by
  cases p with
  | empty => exact q
  | full s a b c d e =>
    cases q with
    | empty => exact .full s a b c d e
    | full u j k l m f =>
      simp only [merge, gt_iff_lt, Nat.add_lt_add_iff_right]
      split
      · exact .full s a b c d e
      · split
        · exact .full u j k l m f
        · exact .full s (a+j) (b+k) (c+l) (d+m) (by omega)

theorem Quad.inc (p : Quad x y z t) (v : Nat) :
    Quad (addScore v x) (addScore v y) (addScore v z) (addScore v t) := by
  cases p with
  | empty => exact .empty
  | full s a b c d e =>
    simp only [addScore, Nat.add_right_comm s 11 v, Nat.add_right_comm s 22 v,
      Nat.add_right_comm s 33 v]
    exact .full (s+v) a b c d e

theorem Quad.gate (p : Quad x y z t) (v : Bool) :
    Quad (if v then x else none) (if v then y else none)
      (if v then z else none) (if v then t else none) := by
  cases v
  · exact .empty
  · exact p

theorem quad_sum {ι : Type} {f g j l : ι → Entry} (is : List ι)
    (p : ∀ i, Quad (f i) (g i) (j i) (l i)) :
    Quad (sumOver is f) (sumOver is g) (sumOver is j) (sumOver is l) := by
  induction is with
  | nil => exact .empty
  | cons i _ ih => exact (p i).combine ih

theorem quad_pick {n : Nat} {f g j l : Fin n → Entry}
    (p : ∀ i, Quad (f i) (g i) (j i) (l i)) :
    Quad (pick n f) (pick n g) (pick n j) (pick n l) := quad_sum _ p

variable {h : Nat} {A B C D : Table h}

def Together (A B C D : Table h) : Prop :=
  ∀ a b, Quad (read A a b) (read B a b) (read C a b) (read D a b)

theorem Together.next (p : Together A B C D) (u : Moves h) :
    Together (advance u A) (advance u B) (advance u C) (advance u D) := by
  intro b c
  simp only [advance, read_tab]
  apply Quad.inc
  apply quad_pick
  intro a
  exact (p a b).gate _

theorem Together.terminal (p : Together A B C D) :
    Quad (close A) (close B) (close C) (close D) := by
  unfold close
  apply quad_pick
  intro b
  apply quad_pick
  intro a
  exact (p a b).gate _

/-- Width n, n+3, n+6 and n+9 form one quadruple, at every state. -/
def Relation (k : Nat) : Prop :=
  Together (table 6 k) (table 6 (k+3)) (table 6 (k+6)) (table 6 (k+9))

theorem Relation.succ {k : Nat} (p : Relation k) : Relation (k+1) := by
  unfold Relation
  rw [Nat.succ_add k 3, Nat.succ_add k 6, Nat.succ_add k 9]
  simp only [table_succ]
  exact Together.next p (moves 6)

/-- Boolean reflection of the four-entry relation for the seed layer. -/
def fits : Entry → Entry → Entry → Entry → Bool
  | none, none, none, none => true
  | some (s,a), some (u,b), some (v,c), some (w,d) =>
    decide (u = s+11 ∧ v = s+22 ∧ w = s+33 ∧ d + 12*b = 6*c + 8*a)
  | _, _, _, _ => false

theorem fits_sound (p : fits x y z t = true) : Quad x y z t := by
  unfold fits at p
  split at p
  · exact .empty
  · rw [decide_eq_true_eq] at p
    obtain ⟨rfl,rfl,rfl,eq⟩ := p
    exact .full _ _ _ _ _ eq
  · contradiction

def checkAll (A B C D : Table h) : Bool :=
  (List.finRange (2^h)).all fun a => (List.finRange (2^h)).all fun b =>
    fits (read A a b) (read B a b) (read C a b) (read D a b)

theorem checkAll_sound (p : checkAll A B C D = true) : Together A B C D := by
  intro a b
  simp only [checkAll, List.all_eq_true, List.mem_finRange, forall_const] at p
  exact fits_sound (p a b)

end GuardStrips.Exact
