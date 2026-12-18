import GuardStrips.ThawWindow

/-! # Cross-sector exclusion of coincident obstruction centres

Add one untouched hole on each shore. In the window of a proposed
common centre occupied on the original board, the combined occupancy
is bounded by that of the original and the reference, except for a
possible single extra unit at the same restored hole. Two overfull
windows require at least two extra units.
-/
namespace GuardStrips.SquareHall.Thaw
open Rings Hall Wing Bridge RigidCut
set_option maxHeartbeats 1600000
variable {n : Nat} {f : Field} {Q U V : Point → Prop} {q r z : Point}

private def spike (z q : Point) (i j : Nat) :=
  if z.1+i=q.1+1 ∧ z.2+j=q.2+1 then 1 else 0

private theorem unit (z q : Point) : around (spike z q) ≤ 1 := by
  have row (j : Nat) : spike z q 0 j + spike z q 1 j + spike z q 2 j ≤
      if z.2+j=q.2+1 then 1 else 0 := by
    unfold spike
    split <;> split <;> split <;> split <;> omega
  have a := row 0
  have b := row 1
  have c := row 2
  unfold around
  split at a <;> split at b <;> split at c <;> omega

private theorem budget {a b c d : Field}
    (h : ∀ w : Point, w ∈ cells n → sees z w →
      a w.1 w.2 + b w.1 w.2 ≤ c w.1 w.2 + d w.1 w.2 + (if w=q then 1 else 0)) :
    around (window a n z.1 z.2) + around (window b n z.1 z.2) ≤
      around (window c n z.1 z.2) + around (window d n z.1 z.2) + 1 := by
  have m (i j : Nat) (x : i ≤ 2) (y : j ≤ 2) :
      window a n z.1 z.2 i j + window b n z.1 z.2 i j ≤
      window c n z.1 z.2 i j + window d n z.1 z.2 i j + spike z q i j := by
    simp only [window,pad]
    split
    · omega
    have t := h (z.1+i-1,z.2+j-1) (cells_mem.mpr (by simp only; omega))
      (by simp only [sees];omega)
    rcases q with ⟨u,v⟩
    simp only [Prod.mk.injEq] at t
    unfold spike
    split at t <;> split <;> omega
  have m00 := m 0 0 (by decide) (by decide)
  have m10 := m 1 0 (by decide) (by decide)
  have m20 := m 2 0 (by decide) (by decide)
  have m01 := m 0 1 (by decide) (by decide)
  have m21 := m 2 1 (by decide) (by decide)
  have m02 := m 0 2 (by decide) (by decide)
  have m12 := m 1 2 (by decide) (by decide)
  have m22 := m 2 2 (by decide) (by decide)
  have t := unit z q
  unfold around at t ⊢
  omega

private theorem reference_on (hn : 20≤n)
    (a : BankHit n f Q U q z) (b : BeltHit n f Q V r z)
    {w : Point} (m : w ∈ cells n) (l : banksOnly n f Q (add U q) w.1 w.2 = 1)
    (k : beltOnly n f Q (add V r) w.1 w.2 = 1) :
    reference n w.1 w.2 = 1 := by
  have := bit (BandRepair.repaired_legal n hn) (cells_mem.mp m).1 (cells_mem.mp m).2
  change reference n w.1 w.2 ≤ 1 at this
  by_cases e : reference n w.1 w.2 = 0
  · have s := (Trigger.retained a m e l).1
    have t := (Trigger.retained b m e k).1
    unfold banks at s
    unfold belt at t
    omega
  omega

private theorem collision (hn : 20≤n) (ok : legal n f) (h : Pair n f Q U V)
    (aq : left n f Q U V q) (br : left n f Q U V r)
    (a : BankHit n f Q U q z) (b : BeltHit n f Q V r z)
    {w : Point} (s : sees z w) (compat : f z.1 z.2 = 1 ∨ z=w) (e : f w.1 w.2 = 0)
    (l : banksOnly n f Q (add U q) w.1 w.2 = 1)
    (k : beltOnly n f Q (add V r) w.1 w.2 = 1) : w=q ∧ w=r := by
  have x := Trigger.assigned hn ok a s compat e l
  have y := Trigger.assigned hn ok b s compat e k
  rcases x with u|u <;> rcases y with v|v
  · exact False.elim (h.disjoint _ u v)
  · exact False.elim (br.2.1 (v ▸ u))
  · exact False.elim (aq.2.2 (u ▸ v))
  exact ⟨u,v⟩

theorem separation (hn : 20≤n) (ok : legal n f) (h : Pair n f Q U V)
    (aq : left n f Q U V q) (br : left n f Q U V r)
    (a : BankHit n f Q U q z) (b : BeltHit n f Q V r z) :
    z=q ∧ z=r := by
  have m := a.1
  obtain ⟨x,y⟩ := cells_mem.mp m
  rcases ok _ _ x y with e|⟨e,l⟩
  · exact collision hn ok h aq br a b (by unfold sees;omega) (.inr rfl) e a.2.1 b.2.1
  have step (w : Point) (m : w ∈ cells n) (s : sees z w) :
      banksOnly n f Q (add U q) w.1 w.2 + beltOnly n f Q (add V r) w.1 w.2 ≤
        f w.1 w.2 + reference n w.1 w.2 + (if w=q then 1 else 0) := by
    have u := undo_bits (D:=fun p => ¬(regular n p ∧ banks n p ∧ Q p))
      (F:=fun t => ¬activeBank n f Q t ∨ add U q t) ok w m
    change banksOnly n f Q (add U q) w.1 w.2 ≤ 1 at u
    have v : beltOnly n f Q (add V r) w.1 w.2 ≤ 1 := undo_bits ok w m
    have lower : banksOnly n f Q (add U q) w.1 w.2 ≤ f w.1 w.2 + reference n w.1 w.2 ∧
        beltOnly n f Q (add V r) w.1 w.2 ≤ f w.1 w.2 + reference n w.1 w.2 := by
      constructor <;> simp only [banksOnly,beltOnly,shore,undo] <;> split
      · omega
      · split
        · rename_i d
          have j : reference n w.1 w.2 = 1 := (holes_mem.mp d.1).2.2.1
          omega
        omega
      · omega
      split
      · rename_i d
        have j : reference n w.1 w.2 = 1 := (holes_mem.mp d.1).2.2.1
        omega
      omega
    by_cases both : banksOnly n f Q (add U q) w.1 w.2 = 1 ∧
        beltOnly n f Q (add V r) w.1 w.2 = 1
    · have c := reference_on hn a b m both.1 both.2
      by_cases i : f w.1 w.2 = 0
      · have j := collision hn ok h aq br a b s (.inl e) i both.1 both.2
        rw [ite_eq_left j.1]
        omega
      omega
    omega
  have d := budget step
  have t := reference_on hn a b m a.2.1 b.2.1
  have k := BandRepair.repaired_legal n hn _ _ x y
  change reference n z.1 z.2 = 0 ∨ reference n z.1 z.2 = 1 ∧
    2 * around (window (reference n) n z.1 z.2) ≤ span n z.1 * span n z.2 - 1 at k
  have la := a.2.2
  have lb := b.2.2
  unfold banksOnly beltOnly at d
  omega

end GuardStrips.SquareHall.Thaw
