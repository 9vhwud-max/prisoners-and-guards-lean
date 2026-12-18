import GuardStrips.FoldRate
import GuardStrips.TraceCut

/-! # Repeated-deletion credits on active Hall cuts

First prune to an arbitrary cut and its active neighbourhood. Packing
the resulting board gives one NW edit even if the cut meets several
quadrants. The fold is taken on this specific edit: neither retentions
nor credits are transported from a larger cut.
-/
namespace GuardStrips.SquareHall.RigidCut.FoldHall
open Rings Hall Wing Normal
set_option maxHeartbeats 1400000
variable {n d : Nat} {f : Field} {Q s : Point → Prop}

noncomputable abbrev edit (n : Nat) (f : Field) (Q : Point → Prop) :=
  packed n (prune n f Q)

def Covered (n : Nat) (f : Field) (Q : Point → Prop) (d : Nat) : Prop :=
  ∃ s, Fold.Unique (side n) (edit n f Q) s ∧ Fold.Admissible (side n) (edit n f Q) s ∧
    Fold.loss (side n) (edit n f Q) s ≤ Fold.savings (side n) (edit n f Q) + d

/-- The signed inequality, including the full credit and not its positive part. -/
theorem signed (hn : 20≤n) (ok : legal n f)
    (uniq : Fold.Unique (side n) (edit n f Q) s)
    (adm : Fold.Admissible (side n) (edit n f Q) s) :
    count (requests n f) Q + Fold.savings (side n) (edit n f Q) ≤
      count (minus n f) (near (requests n f) (Active n f) Q) +
        Fold.loss (side n) (edit n f Q) s := by
  let g := prune n f Q
  have i : Interior n g := pruned_interior hn ok Q
  have v := Fold.price (by unfold side; omega)
    (packed_legal hn i) (packed_support hn i) uniq adm
  have eq := packed_count hn i
  have add : (plus n g).length = count (requests n f) Q :=
    TraceCut.tally (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _) (fun _ => prune_plus)
  have del : (minus n g).length = count (minus n f) (near (requests n f) (Active n f) Q) :=
    TraceCut.tally (holes_nodup _ _ _) (holes_nodup _ _ _) (fun _ => prune_minus)
  have bal : total n g + (minus n g).length = total n (reference n) + (plus n g).length :=
    balance i.ok (BandRepair.repaired_legal n hn)
  change count (requests n f) Q + Fold.savings (side n) (packed n g) ≤
    count (minus n f) (near (requests n f) (Active n f) Q) +
      Fold.loss (side n) (packed n g) s
  omega

theorem cut (hn : 20≤n) (ok : legal n f) (h : Covered n f Q d) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) + d := by
  obtain ⟨s,u,a,p⟩ := h
  have := signed hn ok u a
  omega

theorem active_defect (hn : 20≤n) (ok : legal n f) (h : ∀ Q, Covered n f Q d) :
    defect (requests n f) (minus n f) (Active n f) ≤ d :=
  defect_le_iff.mpr (fun Q => cut hn ok (h Q))

theorem debt (hn : 20≤n) (ok : legal n f) (h : ∀ Q, Covered n f Q d) :
    Bridge.debt n f ≤ d :=
  Nat.le_trans (TraceCut.debt_le_active n f) (active_defect hn ok h)

theorem matching (hn : 20≤n) (ok : legal n f) (h : ∀ Q, Covered n f Q d) :
    Nonempty (Matching (requests n f) (minus n f) (Active n f) d) :=
  hall (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _) (fun Q => cut hn ok (h Q))

/-- Only subcuts of the part being matched require a certificate. -/
theorem subset_matching (hn : 20≤n) (ok : legal n f) (Q : Point → Prop)
    (h : ∀ A : Point → Prop, Covered n f (fun p => Q p ∧ A p) d) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) d) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _) (holes_nodup _ _ _)
  intro A
  rw [count_select]
  refine Nat.le_trans (cut hn ok (h A)) (Nat.add_le_add_right (count_mono ?_) _)
  rintro q _ ⟨p,m,⟨t,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,t⟩,b,e⟩

theorem failure (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) + d <
      count (requests n f) Q)
    (uniq : Fold.Unique (side n) (edit n f Q) s)
    (adm : Fold.Admissible (side n) (edit n f Q) s) :
    Fold.savings (side n) (edit n f Q) + d + 1 ≤ Fold.loss (side n) (edit n f Q) s := by
  have := signed hn ok uniq adm
  omega

theorem violation (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) <
      count (requests n f) Q)
    (uniq : Fold.Unique (side n) (edit n f Q) s)
    (adm : Fold.Admissible (side n) (edit n f Q) s) :
    Fold.savings (side n) (edit n f Q) + 1 ≤ Fold.loss (side n) (edit n f Q) s :=
  failure (d:=0) hn ok bad uniq adm

/-- At zero budget the certificates need only be found on active circuits. -/
theorem on_circuits (hn : 20≤n) (ok : legal n f)
    (h : ∀ Q, Circuit (requests n f) (minus n f) (Active n f) Q → Covered n f Q 0) :
    Condition (requests n f) (minus n f) (Active n f) 0 := by
  intro Q
  rw [Nat.add_zero]
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨A,_,c⟩ := circuit_inside (xs:=requests n f)
    (select_nodup (extras_nodup _ _ _) _) bad
  have := cut hn ok (h A c)
  have := c.balance
  omega

theorem regular
    (h : ∀ n, 20≤n → ∀ f, legal n f → ∀ Q,
      Circuit (requests n f) (minus n f) (Active n f) Q → Covered n f Q 0) :
    RegularHall :=
  active_iff.mp (fun n hn f ok => on_circuits hn ok (h n hn f ok))

/-- The forward direction is vacuous: if regular Hall holds universally,
there are no active circuits. It does not certify every individual cut. -/
theorem regular_iff : RegularHall ↔
    ∀ n, 20≤n → ∀ f, legal n f → ∀ Q,
      Circuit (requests n f) (minus n f) (Active n f) Q → Covered n f Q 0 := by
  refine ⟨?_,regular⟩
  intro h n hn f ok Q c
  have := active_iff.mpr h n hn f ok Q
  have := c.balance
  omega

end GuardStrips.SquareHall.RigidCut.FoldHall
