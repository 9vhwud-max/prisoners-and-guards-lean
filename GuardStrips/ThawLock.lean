import GuardStrips.ThawSeparation

/-! # The residual two-hole obstruction

Every maximal pair leaves an active bank connection between distinct
untouched holes. Each is individually blocked in both comparison
boards. A common centre can only be the very same restored hole, with
adjacent additions from opposite sectors.
-/
namespace GuardStrips.SquareHall.Thaw
open Rings Hall Wing Bridge RigidCut
set_option maxHeartbeats 1400000
variable {n : Nat} {f : Field} {Q U V : Point → Prop} {q r z : Point}

theorem self_contact (hn : 20≤n) (ok : legal n f) (h : Pair n f Q U V)
    (aq : left n f Q U V q) (br : left n f Q U V r)
    (a : BankHit n f Q U q z) (b : BeltHit n f Q V r z) :
    z=q ∧ z=r ∧ 7≤delta n z ∧ delta n z≤10 ∧
    ∃ p ∈ requests n f, ∃ w ∈ requests n f,
      Q p ∧ Q w ∧ 9≤delta n p ∧ belt n w ∧ sees z p ∧ sees z w := by
  obtain ⟨x,y⟩ := separation hn ok h aq br a b
  obtain ⟨p,m,⟨d,v⟩,s,_⟩ := Trigger.source hn ok a
  obtain ⟨w,k,⟨e,t⟩,u,_⟩ := Trigger.source hn ok b
  have g := joint_sub aq.1.2.1
  have l := g.1
  have j := g.2.1
  have step : delta n p ≤ delta n z + 2 ∧ delta n z ≤ delta n p + 2 := by
    unfold sees at s
    unfold delta level
    omega
  unfold banks at d
  rw [←x] at l j
  exact ⟨x,y,by omega,j,p,m,w,k,v,t,by omega,e,s,u⟩

def Locked (n : Nat) (f : Field) (Q U V : Point → Prop) (q : Point) :=
  left n f Q U V q ∧ (∃ z, BankHit n f Q U q z) ∧ (∃ z, BeltHit n f Q V q z)

theorem obstruction (hn : 20≤n) (ok : legal n f) (cert : Twin.Certificate n)
    (h : Maximal n f Q U V)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) +
      count (requests n f) (fun p => core n p ∧ Q p) < count (requests n f) Q) :
    ∃ q r, Locked n f Q U V q ∧ Locked n f Q U V r ∧ q≠r ∧
      Reach n (banksOnly n f Q U) q r ∧
      (∀ z, BankHit n f Q U q z → ¬BeltHit n f Q V r z) ∧
      (∀ z, BankHit n f Q U r z → ¬BeltHit n f Q V q z) := by
  obtain ⟨q,r,a,b,ne,c⟩ := linked hn cert h.toPair bad
  refine ⟨q,r,⟨a,h.blocked ok a⟩,⟨b,h.blocked ok b⟩,ne,c,?_,?_⟩
  · intro z s t
    obtain ⟨x,y⟩ := separation hn ok h.toPair a b s t
    exact ne (x.symm.trans y)
  intro z s t
  obtain ⟨x,y⟩ := separation hn ok h.toPair b a s t
  exact ne (y.symm.trans x)

end GuardStrips.SquareHall.Thaw
