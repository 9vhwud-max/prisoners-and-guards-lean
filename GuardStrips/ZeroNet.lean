import GuardStrips.SeamSwitchCore
import GuardStrips.SeamSwitchNet
import GuardStrips.EdgeSwitchFamily
import GuardStrips.Signed

/-! No final-block exception is needed for the repaired witness.
This turns bounded net charges into exact zero positive-part budgets. -/
namespace GuardStrips.Arms
open Rings Band
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def angle (n j : Nat) (e s : Bool) : Phase :=
  if (j + (if e then n-1 else 0) + (if s then n-1 else 0))%2 = 0 then 0 else 3

private theorem phase_bit (n j : Nat) (e s : Bool) (z : Nat) :
    ((angle n j e s).val.testBit (if z < 8 then 1 else 0)).toNat =
      (j + (if e then n-1 else 0) + (if s then n-1 else 0))%2 := by
  unfold angle
  by_cases parity : (j + (if e then n-1 else 0) + (if s then n-1 else 0))%2 = 0
  · rw [ite_eq_left parity,parity]
    split <;> rfl
  · rw [ite_eq_right parity,show (j + (if e then n-1 else 0) + (if s then n-1 else 0))%2 = 1 by omega]
    split <;> rfl

private theorem agrees {n j t d : Nat} (v h a : Bool) (room : 2*j+30≤n) (hj : j%5=0)
    (lo : j≤t) (hi : t≤j+5) (hd : d≤8) :
    (if t%5=1 then 0 else if t%5=0 ∨ t%5=2 then 1 else
      (t%5+d+1+(j+(if a then n-1 else 0)+(if h then n-1 else 0))%2)%2) =
    target (Witness.plan n) v h t (axis n a (t+d)) := by
  unfold target Witness.plan Diagonal.stripe
  by_cases full : t%5=0 ∨ t%5=2
  · simp [full,show t%5≠1 by omega]
  rw [ite_eq_right full,ite_eq_right full]
  split
  · rfl
  have pos : t%5=t-j := by omega
  rw [pos]
  unfold Witness.shift axis
  cases a <;> cases h <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    first | omega | split <;> omega

private theorem reach_end {n j t d : Nat} (v h a : Bool)
    (ht : t≤5*blocks n) (room : 2*j+30≤n) (hj : j%5=0)
    (lo : j≤t) (hi : t≤j+5) (small : 5≤d) (hd : d≤8) :
    target (Witness.plan n) v h t (axis n a (t+d)) =
      actual n (BandRepair.repaired n) v h t (axis n a (t+d)) := by
  have e : t+5 ≤ axis n a (t+d) ∧ axis n a (t+d)+t+5<n := by
    unfold axis
    split <;> omega
  by_cases mid : t=5*blocks n
  · rw [repaired_core_edge (by omega) mid e.1 e.2]
    simp [target,Diagonal.stripe,show t%5=0 by omega]
  exact (Witness.matches_plan n (by omega) v h t _ (by omega) e.1 e.2).symm

private theorem complete_block {n j : Nat} (e s : Bool) (hn : 20≤n)
    (hj : j%5=0) (limit : j+5≤5*blocks n) :
    blockOK (trace n (BandRepair.repaired n) e s) j = true := by
  have room : 2*j+30≤n := by unfold blocks at limit; omega
  apply arm_subset (p:=angle n j e s) (BandRepair.repaired_legal n hn) room hj
  intro t z lo hi hz outer
  rw [cell,ite_eq_right (by omega)]
  by_cases beyond : t=j+6
  · rw [ite_eq_left (by omega)]
    exact Nat.zero_le _
  have end' : t≤5*blocks n := by omega
  have top : t≤j+5 := by omega
  rw [phase_bit]
  rcases outer with col|row
  · rw [show z-8+(8-z)=8-z by omega,
      show j+(if e then n-1 else 0)+(if s then n-1 else 0) =
        j+(if s then n-1 else 0)+(if e then n-1 else 0) by omega,
      agrees true e s room hj lo top (by omega),
      reach_end true e s end' room hj lo top (by omega) (by omega)]
    change _ ≤ (BandRepair.repaired n) (axis n e (t+(z-8))) (axis n s (t+(8-z)))
    rw [show t+(z-8)=t by omega]
    exact Nat.le_refl _
  · rw [show z-8+(8-z)=z-8 by omega,
      agrees false s e room hj lo top (by omega),
      reach_end false s e end' room hj lo top (by omega) (by omega)]
    change _ ≤ (BandRepair.repaired n) (axis n e (t+(z-8))) (axis n s (t+(8-z)))
    rw [show t+(8-z)=t by omega]
    exact Nat.le_refl _

theorem repaired_no_breaks (n : Nat) (hn : 20≤n) : breaks n (BandRepair.repaired n) = 0 := by
  have aux (e s : Bool) (j k : Nat) (hj : j%5=0) (hi : j+5*k ≤ 5*blocks n) :
      faults (trace n (BandRepair.repaired n) e s) j k = 0 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [faults, complete_block e s hn hj (by omega),ite_eq_left rfl]
      exact ih (j+5) (by omega) (by omega)
  have A (e s : Bool) := aux e s 0 (blocks n) rfl (by omega)
  simp only [breaks,four,A,Nat.add_zero]

theorem repaired_no_over (n : Nat) (hn : 20≤n) : over n (BandRepair.repaired n) = 0 := by
  have a := Band.over_le n (BandRepair.repaired n)
  rw [repaired_no_breaks n hn] at a
  omega

theorem EdgeSwitch.zero_unpaid (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    unpaid n (EdgeSwitch.board n m) p = 0 := by
  have e : over n (EdgeSwitch.board n m) = 0 := by
    have a := repaired_no_over n (by omega)
    simp only [over,four,EdgeSwitch.same_trace n m hn] at a ⊢
    exact a
  have := EdgeSwitch.credit_covers n m hn p
  unfold unpaid
  omega

theorem SeamSwitch.zero_net (n m : Nat) (hn : 20*m+40 ≤ n) :
    over n (SeamSwitch.board n m) ≤ under n (SeamSwitch.board n m) := by
  have a := SeamSwitch.net_identity n m hn
  rw [repaired_no_over n (by omega)] at a
  omega

theorem SeamSwitch.zero_debt (n m : Nat) (hn : 20*m+40 ≤ n) (p : Plan) :
    debt n (SeamSwitch.board n m) p = 0 := by
  have := SeamSwitch.zero_net n m hn
  unfold debt
  rw [SeamSwitch.credit_exact n m hn]
  omega

end GuardStrips.Arms
