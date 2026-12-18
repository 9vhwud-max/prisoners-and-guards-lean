import GuardStrips.SeamSwitchCount
import GuardStrips.WedgeEdge

/-! On all four arms combined, exactly one removed site and one inserted
site per switch. They are in the low-coordinate rim of the left arm, at
offset six. The other two switched sites belong to the diagonal words. -/
namespace GuardStrips.Arms.SeamSwitch
open Rings Band
open Rigid (sum sum_add sum_congr)
set_option maxHeartbeats 2000000

/-- r=0: a deletion in a full column; r=1: an insertion in an empty column. -/
def edits (m r : Nat) : Values := fun v h t x =>
  if v=true ∧ h=false ∧ 10≤t ∧ t≤10*m+1 ∧ t%10=r ∧ x=t+6 then 1 else 0

private theorem row (n m r : Nat) (v h : Bool) (t : Nat) (ht : t<5*blocks n) :
    line n (edits m r) v h t =
      if v=true ∧ h=false ∧ 10≤t ∧ t≤10*m+1 ∧ t%10=r then 1 else 0 := by
  let P := v=true ∧ h=false ∧ 10≤t ∧ t≤10*m+1 ∧ t%10=r
  have e : (fun i => edits m r v h t (t+5+i)) = fun i => if i=1 ∧ P then 1 else 0 := by
    funext i
    unfold edits P
    split <;> split <;> first | rfl | grind
  unfold line
  rw [e]
  have l : 1<n-2*t-10 := by unfold blocks at ht; omega
  simpa [sum,l,P] using indicator (n-2*t-10) 1 P

private theorem rows (n m r : Nat) (hn : 20*m+40≤n) (hr : r≤1) (v h : Bool) :
    sum (5*blocks n) (line n (edits m r) v h) = if v=true ∧ h=false then m else 0 := by
  induction m with
  | zero =>
    have z : sum (5*blocks n) (line n (edits 0 r) v h) = sum (5*blocks n) (fun _ => 0) := by
      apply sum_congr
      intro t ht
      rw [row n _ _ _ _ _ ht,ite_eq_right (by omega)]
    rw [z]
    have all (k : Nat) : sum k (fun _ => 0) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Rigid.sum_step,ih]
    simp [all]
  | succ m ih =>
    have prev := ih (by omega)
    have plus : sum (5*blocks n) (line n (edits (m+1) r) v h) =
        sum (5*blocks n) (fun t => line n (edits m r) v h t +
          if t=10*m+10+r ∧ (v=true ∧ h=false) then 1 else 0) := by
      apply sum_congr
      intro t ht
      rw [row n _ _ _ _ _ ht,row n _ _ _ _ _ ht]
      cases v <;> cases h <;> simp <;> repeat' first | omega | split
    rw [plus,sum_add,prev,indicator]
    simp only [show 10*m+10+r < 5*blocks n by unfold blocks;omega,true_and]
    split <;> simp

theorem amount_edits (n m r : Nat) (hn : 20*m+40≤n) (hr : r≤1) :
    amount n (edits m r) = m := by
  rw [amount_sides]
  simp [rows n m r hn hr]

variable {n m t x : Nat} {v h : Bool}

/-- A binary value outside the changed sites is unchanged; all changes
on a straight arm have the specified sign. -/
theorem arm_value (hn : 20*m+40≤n) (z : zone n t x) (v h : Bool) :
    actual n (board n m) v h t x + edits m 0 v h t x =
    target (Witness.plan n) v h t x + edits m 1 v h t x := by
  have old := Witness.matches_plan n (by omega) v h t x z.1 z.2.1 z.2.2
  obtain ⟨ht,hx,hr⟩ := z
  by_cases sw : v=true ∧ h=false ∧ 10≤t ∧ t≤10*m+1 ∧ t%10≤1 ∧ x=t+6
  · rcases sw with ⟨rfl,rfl,lo,up,res,ex⟩
    have hit : Switch.flip (cx ((t-10)/10)) (cy ((t-10)/10)) t x := by
      unfold Switch.flip cx cy
      omega
    have changed := flipped (n:=n) (m:=m) (by omega) hit
    simp only [actual,ite_true,Bool.false_eq_true,ite_false] at old ⊢
    rw [changed,old]
    unfold edits target Diagonal.stripe
    simp only [lo,up,ex,true_and,and_true]
    repeat' first | omega | split
  · rw [← old]
    have ez (r : Nat) (r1 : r≤1) : edits m r v h t x = 0 := by
      unfold edits
      split
      · grind
      · rfl
    rw [ez 0 (by omega),ez 1 (by omega)]
    cases v <;> cases h <;>
      simp only [actual,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at sw ⊢
    all_goals
      apply unchanged
      intro a ha
      unfold Switch.flip cx cy
      try simp at sw
      omega

theorem bulk_unchanged (n m : Nat) (hn : 20*m+40 ≤ n) (v h : Bool) (t x : Nat)
    (z : zone n t x) (outside : ¬rim n t x) :
    actual n (board n m) v h t x = target (Witness.plan n) v h t x := by
  have eq := arm_value hn z v h
  unfold rim at outside
  unfold edits at eq
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at eq
  exact Nat.add_right_cancel eq

theorem arm_population (n m : Nat) (hn : 20*m+40 ≤ n) :
    amount n (actual n (board n m)) = arms (coreSide n) (blocks n) := by
  let g : Values := fun v h t x => actual n (board n m) v h t x + edits m 0 v h t x
  have A : amount n (actual n (board n m)) + amount n (edits m 0) = amount n g := by
    apply Nat.le_antisymm
    · exact amount_pair (fun _ _ _ _ _ => Nat.le_refl _)
    · exact amount_le_add (fun _ _ _ _ _ _ _ => Nat.le_refl _)
  have B : amount n (target (Witness.plan n)) + amount n (edits m 1) = amount n g := by
    apply Nat.le_antisymm
    · exact amount_pair (fun v h _ _ z => Nat.le_of_eq (arm_value hn z v h).symm)
    · exact amount_le_add (fun v h _ _ ht hx hr => Nat.le_of_eq (arm_value hn ⟨ht,hx,hr⟩ v h))
  rw [amount_edits n _ _ hn (by omega)] at A
  rw [amount_edits n _ _ hn (by omega),amount_target n (by omega)] at B
  exact Nat.add_right_cancel (A.trans B.symm)

end GuardStrips.Arms.SeamSwitch
