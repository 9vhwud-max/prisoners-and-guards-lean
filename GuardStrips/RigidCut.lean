import GuardStrips.BridgePrice

/-! # A canonical positive edit

Minimize the entire symmetric difference, not just a Hall witness on
an otherwise arbitrary board. Any nontrivial legal reversal must cost
at least the full gain in population. This applies even when the
discarded additions do not cover every conflict of the restored holes. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing
set_option maxHeartbeats 1200000

def Win (n : Nat) (f : Field) : Prop :=
  legal n f ∧ (∀ p ∈ changeSet n f (reference n), NW n p) ∧
    total n (reference n) < total n f

structure Canonical (n : Nat) (f : Field) : Prop where
  large : 20 ≤ n
  residue : n%20=0
  ok : legal n f
  support : ∀ p ∈ changeSet n f (reference n), NW n p
  gain : total n (reference n) < total n f
  least : ∀ g, Win n g → (changeSet n f (reference n)).length ≤ (changeSet n g (reference n)).length

variable {n : Nat} {f : Field}

private theorem minimize (hn : 20 ≤ n) (r : n%20=0) (win : Win n f) :
    ∃ g, Canonical n g := by
  generalize h : (changeSet n f (reference n)).length = k
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    by_cases least : ∀ g, Win n g → k ≤ (changeSet n g (reference n)).length
    · exact ⟨f,hn,r,win.1,win.2.1,win.2.2,h.symm ▸ least⟩
    simp only [Classical.not_forall,Nat.not_le] at least
    obtain ⟨g,w,l⟩ := least
    exact ih _ l w rfl

theorem canonical_iff : ¬RegularHall ↔ ∃ n f, Canonical n f := by
  rw [regular_iff_nw]
  constructor
  · unfold NWStable
    simp only [Classical.not_forall,Nat.not_le]
    rintro ⟨n,hn,r,f,o,s,w⟩
    exact ⟨n,minimize hn r (f:=f) ⟨o,s,w⟩⟩
  rintro ⟨n,f,c⟩ h
  exact Nat.not_le.mpr c.gain (h n c.large c.residue f c.ok c.support)

open Classical in
/-- Reverse exactly the nominated additions and deletions. -/
noncomputable def undo (n : Nat) (f : Field) (D F : Point → Prop) : Field :=
  fun x y => if (x,y) ∈ plus n f ∧ D (x,y) then 0
    else if (x,y) ∈ minus n f ∧ F (x,y) then 1 else f x y

variable {D F : Point → Prop} {p : Point}

theorem undo_plus :
    p ∈ plus n (undo n f D F) ↔ p ∈ plus n f ∧ ¬D p := by
  rcases p with ⟨x,y⟩
  simp only [plus,minus,holes,extras_mem,undo]
  split <;> (try split) <;> grind [extras_mem]

theorem undo_minus :
    p ∈ minus n (undo n f D F) ↔ p ∈ minus n f ∧ ¬F p := by
  rcases p with ⟨x,y⟩
  simp only [plus,minus,holes,extras_mem,undo]
  split <;> (try split) <;> grind [extras_mem]

private theorem tally {xs ys : List Point} (U : Point → Prop)
    (hx : xs.Nodup) (hy : ys.Nodup) (m : ∀ p, p ∈ xs ↔ p ∈ ys ∧ ¬U p) :
    xs.length + count ys U = ys.length := by
  have a : xs.length ≤ count ys (fun x => ¬U x) :=
    hx.length_le_of_subset (fun _ h => mem_select.mpr ((m _).mp h))
  have b : count ys (fun x => ¬U x) ≤ xs.length :=
    (select_nodup hy _).length_le_of_subset (fun _ h => (m _).mpr (mem_select.mp h))
  have := count_complement ys U
  omega

namespace Canonical
variable (c : Canonical n f)
include c

/-- Complete strict exchange, without requiring a cover by edges. -/
theorem exchange (ok : legal n (undo n f D F))
    (some : 0 < count (plus n f) D + count (minus n f) F) :
    count (minus n f) F + (total n f - total n (reference n)) ≤ count (plus n f) D := by
  let g := undo n f D F
  have a : (plus n g).length + count (plus n f) D = (plus n f).length :=
    tally _ (extras_nodup _ _ _) (extras_nodup _ _ _) (fun _ => undo_plus)
  have b : (minus n g).length + count (minus n f) F = (minus n f).length :=
    tally _ (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => undo_minus)
  have h : total n g ≤ total n (reference n) := by
    apply Nat.le_of_not_gt
    intro win
    have s : ∀ p ∈ changeSet n g (reference n), NW n p := by
      intro p hp
      apply c.support p
      rcases List.mem_append.mp hp with i|i
      · exact List.mem_append.mpr (.inl (undo_plus.mp i).1)
      · exact List.mem_append.mpr (.inr (undo_minus.mp i).1)
    have v := c.least g ⟨ok,s,win⟩
    rw [changeSet,changeSet,List.length_append,List.length_append] at v
    change (plus n f).length + (minus n f).length ≤ (plus n g).length + (minus n g).length at v
    omega
  have i : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance c.ok (BandRepair.repaired_legal n c.large)
  have j : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance ok (BandRepair.repaired_legal n c.large)
  have := c.gain
  omega

theorem strict (ok : legal n (undo n f D F))
    (some : 0 < count (minus n f) F) :
    count (minus n f) F < count (plus n f) D := by
  have := c.exchange ok (by omega)
  have := c.gain
  omega

theorem regular_all : requests n f = plus n f := by
  classical
  unfold requests select
  apply List.filter_eq_self.mpr
  intro p hp
  exact decide_eq_true ((Normal.NW_interior c.ok c.support).add p hp)

end Canonical
end GuardStrips.SquareHall.RigidCut
