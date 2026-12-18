import GuardStrips.EdgeSwitchCount
import GuardStrips.CreditIdentity

/-! Strict separation of the rim distance criterion and the compensated
one. All plans have linearly many excess and missing rim occupants.
The compensating cylinder shortfall also grows at least linearly. -/
namespace GuardStrips.Arms.EdgeSwitch
open Rings Band
set_option maxHeartbeats 2000000

private theorem collect (n m : Nat) (hn : 20*m+20 ≤ n) (g : Values) (d : Nat) (hd : d≤4)
    (one : ∀ a, a<m → g false false (10*a+5+d) (10*a+5+d+7) = 1) :
    m ≤ amount n g := by
  have step (a : Nat) (ha : a<m) : 1 ≤ block n g (10*a+5) := by
    let t := 10*a+5+d
    have b : 2 < n-2*t-10 := by unfold t; omega
    have q : 1 ≤ line n g false false t := by
      have w := Rigid.point (fun i => g false false t (t+5+i)) b
      change g false false (10*a+5+d) (10*a+5+d+7) ≤ line n g false false t at w
      rwa [one a ha] at w
    have l : 1 ≤ layer n g (10*a+5+d) := by
      change 1 ≤ layer n g t
      unfold layer
      omega
    unfold block
    rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with e|e|e|e|e <;>
      rw [e] at l <;> first | omega | simp only [Nat.add_zero] at l; omega
  have aux (a q k : Nat) (ha : a+q ≤ m) (hk : 2*q ≤ k) :
      q ≤ fold n g (10*a) k := by
    induction q generalizing a k with
    | zero => omega
    | succ q ih =>
      have rem := ih (a+1) (k-2) (by omega) (by omega)
      rw [show 10*(a+1)=10*a+5+5 by omega] at rem
      have := step a (by omega)
      conv => rhs; rw [show k=k-2+1+1 by omega,fold,fold]
      omega
  exact aux 0 m (blocks n) (by omega) (by unfold blocks; omega)

theorem extra_lower (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    m ≤ amount n (extra n (board n m) p) := by
  apply collect n m hn _ 1 (by decide)
  intro a ha
  let t := 10*a+5+1
  have h : Switch.flip (cx a) (cy a) (t+7) t := by unfold t Switch.flip cx cy; omega
  change extra n (board n m) p false false t (t+7) = 1
  have r : rim n t (t+7) := .inl (by omega)
  simp only [extra,r,ite_true,actual,Bool.false_eq_true,ite_false,target,flipped hn ha h]
  have e : t%5=1 := by unfold t; omega
  simp [Diagonal.stripe,e]

theorem missing_lower (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    m ≤ amount n (missing n (board n m) p) := by
  apply collect n m hn _ 2 (by decide)
  intro a ha
  let t := 10*a+5+2
  have h : Switch.flip (cx a) (cy a) (t+7) t := by unfold t Switch.flip cx cy; omega
  change missing n (board n m) p false false t (t+7) = 1
  have r : rim n t (t+7) := .inl (by omega)
  simp only [missing,r,ite_true,actual,Bool.false_eq_true,ite_false,target,flipped hn ha h]
  have e : t%5=2 := by unfold t; omega
  simp [Diagonal.stripe,e]

theorem credit_covers (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    amount n (extra n (board n m) p) + clearing n (board n m) p ≤
      credits n (board n m) p := by
  have B := amount_actual_le n (by omega) _ (BandRepair.repaired_legal n (by omega)) (Witness.plan n)
  rw [repaired_distance n (by omega)] at B
  have e := credit_identity n (by omega) _ (board_legal n m hn) p
  rw [same_arms n m hn] at e
  omega

theorem over_le (n m : Nat) (hn : 20*m+20 ≤ n) : over n (board n m) ≤ 52 := by
  have b := breaks_le n (by omega) _ (BandRepair.repaired_legal n (by omega)) (Witness.plan n)
  rw [repaired_distance n (by omega)] at b
  have h := over_legal n (by omega) _ (board_legal n m hn)
  simp only [breaks,four,same_trace n m hn] at h b
  omega

theorem paid (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan) :
    unpaid n (board n m) p ≤ 52 := by
  have := over_le n m hn
  have := credit_covers n m hn p
  unfold unpaid
  omega

def size (n : Nat) := (n-20)/20
def layout (n : Nat) := board n (size n)

theorem separation (n : Nat) (hn : 20 ≤ n) :
    legal n (layout n) ∧
    5*total n (layout n) + Corner.adjustment (n%20) = 3*n^2+n ∧
    ∀ p, 2*size n ≤ edgeDistance n (layout n) p ∧
         size n ≤ amount n (extra n (layout n) p) ∧
         amount n (extra n (layout n) p) ≤ credits n (layout n) p ∧
         unpaidBudget n (layout n) p = 0 := by
  have hs : 20*size n+20 ≤ n := by unfold size; omega
  unfold layout
  refine ⟨board_legal n _ hs,?_,?_⟩
  · rw [board_count n _ hs]
    exact (BandRepair.repaired_count n hn).symm
  intro p
  have := extra_lower n _ hs p
  have := missing_lower n _ hs p
  have := credit_covers n _ hs p
  have := paid n _ hs p
  unfold edgeDistance unpaidBudget
  omega

theorem edge_not_small (p : Nat → Plan) :
    ¬ Small (fun n => edgeDistance n (layout n) (p n)) := by
  intro h
  obtain ⟨N,H⟩ := h 11
  let n := N+500
  have a : 11 * edgeDistance n (layout n) (p n) ≤ n := H n (by unfold n; omega)
  have b := ((separation n (by unfold n; omega)).2.2 (p n)).1
  unfold size n at *
  omega

theorem layout_fifth : Fifth (fun n => total n (layout n)) := by
  apply fifth_squeeze _ _ small_zero 0 0
  intro n hn
  have := (separation n hn).2.1
  have := Corner.adjustment_le n
  omega

end GuardStrips.Arms.EdgeSwitch
