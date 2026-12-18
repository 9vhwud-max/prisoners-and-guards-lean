import GuardStrips.CornerNormalLaw

/-! One NW test for the four-quadrant Hall condition. Only orders
divisible by twenty are needed. Every tested edit, of either sign,
is confined to the ordinary NW region. -/
namespace GuardStrips.SquareHall
open Rings

def NWStable : Prop :=
  ∀ n, 20 ≤ n → n%20=0 → ∀ f, legal n f →
    (∀ p ∈ changeSet n f (reference n), NW n p) → total n f ≤ total n (reference n)

namespace Normal
variable {n : Nat} {f : Field}

theorem packed_support (hn : 20 ≤ n) (g : Interior n f) :
    ∀ p ∈ changeSet (side n) (packed n f) (reference (side n)), NW (side n) p := by
  intro p hp
  have neq := ((changeSet_mem (packed_legal hn g)
    (BandRepair.repaired_legal _ (by unfold side;omega))).mp hp).2
  apply Classical.byContradiction
  intro bad
  apply neq
  apply plant_outside
  intro q hq eq
  exact bad (eq ▸ pack_NW (change_mem hq))

theorem packed_count (hn : 20 ≤ n) (g : Interior n f) :
    total (side n) (packed n f) + total n (reference n) =
      total (side n) (reference (side n)) + total n f := by
  apply plant_count g.ok (BandRepair.repaired_legal n hn)
    (BandRepair.repaired_legal _ (by unfold side;omega)) (pack_inj hn)
  intro p hp
  exact ⟨pack_mem (change_mem hp),pack_agrees (change_mem hp) (g.support _ hp)⟩

theorem NW_interior (ok : legal n f)
    (support : ∀ p ∈ changeSet n f (reference n), NW n p) : Interior n f := by
  have reg (p : Point) (hp : p ∈ changeSet n f (reference n)) : regular n p := by
    have h := support p hp
    unfold NW at h
    unfold regular level
    omega
  refine ⟨ok,fun p hp => reg p (List.mem_append.mpr (.inl hp)),?_⟩
  intro p hp
  exact safe_of_near (reg p hp) (by unfold close; omega)

end Normal

open Normal

theorem nw_iff_stable : NWStable ↔ Stable := by
  constructor
  · rintro h n f ⟨hn,g,win⟩
    have := h (side n) (by unfold side;omega) (by unfold side;omega)
      (packed n f) (packed_legal hn g) (packed_support hn g)
    have := packed_count hn g
    omega
  · intro s n hn _ f ok support
    exact Nat.le_of_not_gt fun win => s n f ⟨hn,NW_interior ok support,win⟩

theorem regular_iff_nw : RegularHall ↔ NWStable := regular_iff.trans nw_iff_stable.symm

end GuardStrips.SquareHall
