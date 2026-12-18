import GuardStrips.EdgeSwitchFamily
import GuardStrips.ExchangeCollar

/-! One mark per switch on a specified row and diagonal offset.
The four changed sites lie at (row mod 10, offset)
(5,9), (6,7), (6,9), (7,7), in the low end of the top arm. -/
namespace GuardStrips.Arms.EdgeSwitch
open Rings Band
open Rigid (sum sum_add sum_congr)
set_option maxHeartbeats 2000000

def mark (m r d : Nat) : Values := fun v h t x =>
  if v=false ∧ h=false ∧ t<10*m ∧ t%10=r ∧ x=t+d then 1 else 0

private theorem mark_row {n d t : Nat} (m r : Nat) (lo : 5≤d) (hi : d≤9)
    (v h : Bool) (ht : t<5*blocks n) :
    line n (mark m r d) v h t =
      if v=false ∧ h=false ∧ t<10*m ∧ t%10=r then 1 else 0 := by
  let P := v=false ∧ h=false ∧ t<10*m ∧ t%10=r
  have e : (fun i => mark m r d v h t (t+5+i)) = fun i => if i=d-5 ∧ P then 1 else 0 := by
    funext i
    unfold mark P
    split <;> split <;> first | rfl | grind
  unfold line
  rw [e]
  have l : d-5<n-2*t-10 := by unfold blocks at ht; omega
  simpa [sum,l,P] using SeamSwitch.indicator (n-2*t-10) (d-5) P

private theorem rows (n m r d : Nat) (hn : 20*m+20≤n) (hr : r<10)
    (lo : 5≤d) (hi : d≤9) (v h : Bool) :
    sum (5*blocks n) (line n (mark m r d) v h) = if v=false ∧ h=false then m else 0 := by
  induction m with
  | zero =>
    have z : sum (5*blocks n) (line n (mark 0 r d) v h) = sum (5*blocks n) (fun _ => 0) := by
      apply sum_congr
      intro t ht
      rw [mark_row _ _ lo hi _ _ ht,ite_eq_right (by omega)]
    have all (k : Nat) : sum k (fun _ => 0) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Rigid.sum_step,ih]
    simp [z,all]
  | succ m ih =>
    have prev := ih (by omega)
    have plus : sum (5*blocks n) (line n (mark (m+1) r d) v h) =
        sum (5*blocks n) (fun t => line n (mark m r d) v h t +
          if t=10*m+r ∧ (v=false ∧ h=false) then 1 else 0) := by
      apply sum_congr
      intro t ht
      rw [mark_row _ _ lo hi _ _ ht,mark_row _ _ lo hi _ _ ht]
      cases v <;> cases h <;> simp <;> repeat' first | omega | split
    rw [plus,sum_add,prev,SeamSwitch.indicator]
    simp only [show 10*m+r < 5*blocks n by unfold blocks;omega,true_and]
    split <;> simp

theorem amount_mark (n m r d : Nat) (hn : 20*m+20≤n) (hr : r<10)
    (lo : 5≤d) (hi : d≤9) : amount n (mark m r d) = m := by
  rw [amount_sides]
  simp [rows n m r d hn hr lo hi]

def edited (m : Nat) (v h : Bool) (t x : Nat) : Prop :=
  v=false ∧ h=false ∧ t<10*m ∧
  ((t%10=5 ∧ x=t+9) ∨ (t%10=6 ∧ (x=t+7 ∨ x=t+9)) ∨ (t%10=7 ∧ x=t+7))

variable {n m t x : Nat} {v h : Bool}

theorem outside (hn : 20*m+20≤n) (z : zone n t x) (absent : ¬edited m v h t x) :
    actual n (board n m) v h t x = target (Witness.plan n) v h t x := by
  rw [← Witness.matches_plan n (by omega) v h t x z.1 z.2.1 z.2.2]
  obtain ⟨ht,hx,hr⟩ := z
  unfold edited at absent
  cases v <;> cases h <;> simp only [actual,ite_true,Bool.false_eq_true,ite_false] at *
  all_goals
    apply unchanged
    intro b hb
    unfold Switch.flip cx cy
    try simp at absent
    omega

theorem deep_unchanged (n m : Nat) (hn : 20*m+20 ≤ n) (v h : Bool) (t x : Nat)
    (z : zone n t x) (lo : t+10 ≤ x) (_hi : x+t+10 < n) :
    actual n (board n m) v h t x = target (Witness.plan n) v h t x :=
  outside hn z (by unfold edited; omega)

theorem inside (hn : 20*m+20≤n) (e : edited m v h t x) (p : Plan) :
    actual n (board n m) v h t x = (if t%10=6 then 1 else 0) ∧
    target p v h t x = (if t%10=6 then 0 else 1) := by
  rcases e with ⟨rfl,rfl,ht,s⟩
  have sw : Switch.flip (cx (t/10)) (cy (t/10)) x t := by unfold Switch.flip cx cy; omega
  have b := flipped hn (by omega) sw
  simp only [actual,Bool.false_eq_true,ite_false,b,target,Diagonal.stripe]
  repeat' first | omega | split

end GuardStrips.Arms.EdgeSwitch
