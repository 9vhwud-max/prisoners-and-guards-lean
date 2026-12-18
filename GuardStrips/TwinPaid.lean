import GuardStrips.TwinCount
import GuardStrips.TwinGeom
import GuardStrips.TwinCheck
import GuardStrips.BankFinish

/-! The two phases that can pin a bridge on the right bank cost
nothing to the interface. Thus *any number* of rare bridges can be
ignored, in addition to one freely chosen ordinary bridge. -/
namespace GuardStrips.Twin
open Rings SquareHall SquareHall.Normal SquareHall.Wing Hall
variable {n : Nat} {f : Field}

theorem certificate (hn : 20≤n) : Certificate n := by
  intro g interior h
  have e (w : Field) :
      count (Ledge.scan false (10*Ledge.laps n)) (fun p => Ledge.onSite w p ∧ ¬Rare p) =
        Ledge.cost (Ledge.sample false (wipe w)) 0 (10*Ledge.laps n) := by
    rw [← Ledge.count_eq]
    apply count_congr
    rintro ⟨x,y⟩ _
    unfold Ledge.onSite Ledge.get wipe Rare
    split <;> grind
  rw [e,e]
  exact price checked hn interior h

theorem paid (hn : 20≤n) (ok : legal n f) : Bank.Fee n f :=
  belt_bound (certificate hn) hn ok

theorem one_ordinary (hn : 20≤n) (ok : legal n f)
    (empty : ∀ p ∈ requests n f, ¬Bridge.core n p)
    (one : count (minus n f) (Bank.ordinary n f (fun _ => True)) ≤ 1) :
    Condition (requests n f) (minus n f) close 0 :=
  Bank.one_bridge hn ok (paid hn ok) empty one

theorem need_two (hn : 20≤n) (ok : legal n f) (Q : Point → Prop)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q)
    (empty : ∀ p ∈ requests n f, Q p → ¬Bridge.core n p) :
    2 ≤ count (minus n f) (Bank.ordinary n f Q) :=
  Bank.two_ordinary hn ok (paid hn ok) bad empty

end GuardStrips.Twin
