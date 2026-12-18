import GuardStrips.BridgeCore
import GuardStrips.LedgeCheck

/-! An entirely local upper certificate for the regular Hall defect.
The two bounds need not be attained by the same subset. -/
namespace GuardStrips.Ledge

theorem checked (v : Bool) : test v = true := by
  cases v
  · exact right
  · exact left

open SquareHall Hall Rings

theorem interface_hall {n : Nat} {f : Field} (hn : 20≤n) (ok : legal n f) :
    Condition (asks n f) (pays n f) close 0 :=
  reduction checked hn ok

theorem interface_matching {n : Nat} {f : Field} (hn : 20≤n) (ok : legal n f) :
    Nonempty (Matching (asks n f) (pays n f) close 0) :=
  hall (select_nodup (extras_nodup _ _ _) _) (select_nodup (holes_nodup _ _ _) _)
    (interface_hall hn ok)

end GuardStrips.Ledge

namespace GuardStrips.SquareHall.Bridge
open Rings Wing Hall
variable {n : Nat} {f : Field}

noncomputable def price (n : Nat) (f : Field) :=
  min (count (requests n f) (marked n))
    (count (requests n f) (core n) + count (minus n f) (Bridge.joint n f (fun _ => True)))

noncomputable def debt (n : Nat) (f : Field) :=
  defect (requests n f) (minus n f) close

theorem overlap_bound (hn : 20≤n) (ok : legal n f) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) + count (minus n f) (Bridge.joint n f Q) :=
  bound (outer_condition hn ok) (Ledge.interface_hall hn ok) Q

theorem debt_le (hn : 20≤n) (ok : legal n f) : debt n f ≤ price n f := by
  unfold price debt
  refine Nat.le_min.mpr ⟨joint_defect hn ok,defect_le_iff.mpr ?_⟩
  intro Q
  have b := overlap_bound hn ok Q
  have u : count (requests n f) (fun p => core n p ∧ Q p) ≤ count (requests n f) (core n) :=
    count_mono (fun _ _ t => t.1)
  have v : count (minus n f) (Bridge.joint n f Q) ≤
      count (minus n f) (Bridge.joint n f (fun _ => True)) := by
    apply count_mono
    rintro q _ ⟨a,b,⟨p,m,⟨t,_⟩,e⟩,s,k,⟨l,_⟩,d⟩
    exact ⟨a,b,⟨p,m,⟨t,trivial⟩,e⟩,s,k,⟨l,trivial⟩,d⟩
  omega

theorem sparse_condition (hn : 20≤n) (ok : legal n f)
    (a : ∀ p ∈ requests n f, ¬core n p)
    (b : ∀ q ∈ minus n f, ¬Bridge.joint n f (fun _ => True) q) :
    Condition (requests n f) (minus n f) close 0 := by
  have u : count (requests n f) (core n) = 0 :=
    Nat.eq_zero_of_not_pos (fun h => by obtain ⟨p,m,d⟩ := count_pos.mp h;exact a p m d)
  have v : count (minus n f) (Bridge.joint n f (fun _ => True)) = 0 :=
    Nat.eq_zero_of_not_pos (fun h => by obtain ⟨p,m,d⟩ := count_pos.mp h;exact b p m d)
  apply defect_le_iff.mp
  have e := debt_le hn ok
  unfold price debt at e
  omega

/-- No restriction on the number of additions in the entire interface
or the wings outside the two specified gaps. -/
theorem two_gaps (hn : 20≤n) (ok : legal n f)
    (keep : ∀ p ∈ requests n f, delta n p ≤ -3 ∨ belt n p ∨ 15 ≤ delta n p) :
    Condition (requests n f) (minus n f) close 0 := by
  apply sparse_condition hn ok
  · intro p h
    have e := keep p h
    unfold belt at e
    unfold core
    omega
  intro q _ b
  obtain ⟨p,m,_,a,u,_⟩ := joint_span b
  have e := keep p m
  unfold belt at e
  omega

theorem obstruction_iff :
    ¬RegularHall ↔ ∃ n f Q, Obstruction n f Q := extract Ledge.checked

end GuardStrips.SquareHall.Bridge
