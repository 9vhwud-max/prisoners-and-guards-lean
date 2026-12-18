import GuardStrips.TwinPlan
import GuardStrips.TwinPaid
import GuardStrips.BankPath
import GuardStrips.BankExample

/-! # Simultaneous reservations with no certificate assumptions -/
namespace GuardStrips.Twin
open Rings SquareHall SquareHall.Wing SquareHall.PathCharge SquareHall.Bridge Hall
variable {n : Nat} {f : Field} {Q : Point → Prop} {c : Point → Nat} {qs : List Point}

theorem resolve (hn : 20≤n) (ok : legal n f) (q : Point) :
    ∃ G, Plan n f G ∧
      (∀ p ∈ requests n f, sector n p=2 → ¬Bank.rare n (G p)) ∧
      (∀ p ∈ requests n f, sector n p=0 → ∀ z ∈ requests n f, sector n z=2 →
        G p=G z → G p≠q) :=
  one_bridge (certificate hn) hn ok q

theorem component (hn : 20≤n) (ok : legal n f) (color : Bank.Coloring n f Q c)
    (choice : Bank.Reps n f Q c qs) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
        (count (minus n f) (Bank.ordinary n f Q) - qs.length) :=
  Bank.component_bound hn ok (paid hn ok) color choice

theorem no_core (hn : 20≤n) (ok : legal n f)
    (color : Bank.Coloring n f (fun _ => True) c)
    (empty : ∀ p ∈ requests n f, ¬core n p)
    (sep : ∀ q ∈ minus n f, ∀ z ∈ minus n f,
      Bank.ordinary n f (fun _ => True) q → Bank.ordinary n f (fun _ => True) z → c q=c z → q=z) :
    Condition (requests n f) (minus n f) close 0 :=
  Bank.separated hn ok (paid hn ok) color empty sep

theorem linked (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q)
    (empty : ∀ p ∈ requests n f, Q p → ¬core n p) :
    ∃ q ∈ minus n f, ∃ z ∈ minus n f,
      Bank.ordinary n f Q q ∧ Bank.ordinary n f Q z ∧ Bank.Link n f Q q z ∧ q≠z :=
  Bank.linked hn ok (paid hn ok) bad empty

end GuardStrips.Twin
