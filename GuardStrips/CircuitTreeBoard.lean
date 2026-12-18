import GuardStrips.CircuitTreeSparse
import GuardStrips.Frost
import GuardStrips.LayerPace

/-! # Canonical square edits and the signed loss of every BFS prefix

All holes of a canonical edit belong to its active neighbourhood.
The same holds for any other relation certifying safe reversals.
An alternating BFS prefix uses precisely one fewer hole than the
number of requests in the next prefix. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing Layer.Wall
set_option maxHeartbeats 1400000
variable {n t : Nat} {f : Field} {p q : Point} {R : Point → Point → Prop}

theorem Frost.Safe.tree (h : Frost.Safe n f R) (c : Canonical n f) (mp : p ∈ plus n f) :
    Nonempty (CircuitTree (plus n f) (minus n f) R p) := by
  have v := h.circuit c
  have cover (y : Point) (m : y ∈ minus n f) := h.cover c m
  rw [c.regular_all] at v cover
  exact v.tree (holes_nodup _ _ _) cover mp

theorem Canonical.active_tree (c : Canonical n f) (mp : p ∈ plus n f) :
    Nonempty (CircuitTree (plus n f) (minus n f) (Active n f) p) :=
  (Frost.active_safe c.large c.ok).tree c mp

namespace TreeBoard

noncomputable def prefixEdit (n : Nat) (f : Field) (R : Point → Point → Prop)
    (B : Point → Prop) :=
  undo n f (fun x => ¬B x) (fun y => ¬near (plus n f) R B y)

variable {B : Point → Prop} {z : Point}

theorem prefix_plus :
    z ∈ plus n (prefixEdit n f R B) ↔ z ∈ plus n f ∧ B z := by
  rw [prefixEdit,undo_plus,Classical.not_not]

theorem prefix_minus :
    z ∈ minus n (prefixEdit n f R B) ↔ z ∈ minus n f ∧ near (plus n f) R B z := by
  rw [prefixEdit,undo_minus,Classical.not_not]

theorem prefix_legal (h : Frost.Safe n f R) (B : Point → Prop) :
    legal n (prefixEdit n f R B) := by
  apply h
  intro x mx _ _ nx out e
  exact out ⟨x,mx,Classical.not_not.mp nx,e⟩

private theorem tally {xs ys : List Point} {P : Point → Prop}
    (hx : xs.Nodup) (hy : ys.Nodup) (m : ∀ x, x ∈ xs ↔ x ∈ ys ∧ P x) :
    xs.length = count ys P :=
  Nat.le_antisymm (hx.length_le_of_subset (fun _ u => mem_select.mpr ((m _).mp u)))
    ((select_nodup hy _).length_le_of_subset (fun _ u => (m _).mpr (mem_select.mp u)))

theorem prefix_loss (h : Frost.Safe n f R) (hn : 20 ≤ n)
    (T : CircuitTree (plus n f) (minus n f) R p) (d : Nat) :
    total n (prefixEdit n f R (T.ball d)) + count (plus n f) (fun x => T.depth x = d+1) =
      total n (reference n) + 1 := by
  let g := prefixEdit n f R (T.ball d)
  have a : (plus n g).length = count (plus n f) (T.ball d) :=
    tally (extras_nodup _ _ _) T.left (fun _ => prefix_plus)
  have b : (minus n g).length = count (minus n f) (near (plus n f) R (T.ball d)) :=
    tally (holes_nodup _ _ _) T.right (fun _ => prefix_minus)
  have eq : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance (prefix_legal h _) (BandRepair.repaired_legal n hn)
  have := T.frontier d
  change total n g + _ = _
  omega

variable (T : CircuitTree (plus n f) (minus n f) (Active n f) p)

theorem root_walk (mq : q ∈ plus n f) : Walk n f p q (2*T.depth q) := by
  generalize h : T.depth q = k
  induction k generalizing q with
  | zero =>
    obtain rfl := (T.depth_zero mq).mp h
    exact .here
  | succ k ih =>
    have u : q ≠ p := fun e => by rw [e,T.start] at h; omega
    obtain ⟨a,b,c⟩ := T.branch q mq u
    obtain ⟨v,e⟩ := T.route.pay q mq u
    rw [Nat.mul_succ]
    exact .add (.del (ih a (by omega)) a v b) v mq e

/-- A clash across t periods forces at least 3t distinct generations
in every tree rooted at the earlier request. -/
theorem clash_depth (supp : ∀ x ∈ changeSet n f (reference n), NW n x)
    (mq : q ∈ plus n f) (clash : close q (p.1+10*t,p.2+10*t)) :
    3*t ≤ T.depth q ∧ T.depth q ≤ (minus n f).length := by
  have := (root_walk T mq).six_per_period supp T.root mq clash
  exact ⟨by omega,T.depth_bound mq⟩

end TreeBoard
end GuardStrips.SquareHall.RigidCut
