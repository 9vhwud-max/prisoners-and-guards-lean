import GuardStrips.EdgeHallMatching

/-!
# Exact short-radius profile of the canonical edge switches

At radius eight the switches contribute no unmatched sites: all local
holes other than the artificial terminal ones can be paired. Increasing
the radius by just one reveals at least one further deficit per switch.
-/

namespace GuardStrips.Arms.EdgeSwitch
open Rings Band Exchange
open Rigid (sum sum_congr sum_step)
set_option maxHeartbeats 800000

private def terminal (n : Nat) : Values := fun v h t x =>
  if t+1 = 5*blocks n ∧ rim n t x then target (Witness.plan n) v h t x else 0

private theorem zeros (k : Nat) (f : Nat → Nat) (h : ∀ i, i < k → f i = 0) :
    sum k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_step,ih (fun i hi => h i (by omega)),h k (by omega)]

private theorem last_row (n t : Nat) (last : t+1 = 5*blocks n) (v h : Bool) :
    line n (terminal n) v h t = 4 := by
  have size : 2*t+18 ≤ n := by unfold blocks at last; omega
  let a := fun x => terminal n v h t x
  have endcap (x : Nat) (endpt : ∀ i, i < 4 → rim n t (x+i)) :
      sum 4 (fun i => a (x+i)) = 2 := by
    have e : sum 4 (fun i => a (x+i)) =
        sum 4 (fun i => target (Witness.plan n) v h t (x+i)) := by
      apply sum_congr
      intro i hi
      simp only [a,terminal,last,endpt i hi,and_self,ite_true]
    rw [e]
    simp [sum,show List.range 4=[0,1,2,3] by rfl,target,Diagonal.stripe,show t%5=4 by omega]
    omega
  have l := endcap (t+5) (by intro i hi; unfold rim; omega)
  have r := endcap (n-t-9) (by intro i hi; unfold rim; omega)
  have mid : sum (n-2*t-18) (fun i => a (t+9+i)) = 0 := by
    apply zeros
    intro i hi
    simp [a,terminal,show ¬rim n t (t+9+i) by unfold rim; omega]
  have b (i : Nat) : t+5+(4+i) = t+9+i := by omega
  have c (i : Nat) : t+5+(4+(n-2*t-18)+i) = n-t-9+i := by omega
  change sum (n-2*t-10) (fun i => a (t+5+i)) = 4
  rw [show n-2*t-10=4+(n-2*t-18)+4 by omega]
  simp only [sum,List.range_add,List.map_append,List.map_map,Function.comp_def,
    List.sum_append,b,c] at l r mid ⊢
  omega

private theorem terminal_amount (n : Nat) :
    amount n (terminal n) = if 30 ≤ n then 16 else 0 := by
  rw [amount_sides]
  by_cases hn : 30 ≤ n
  · let t := 5*blocks n-1
    have last : t+1 = 5*blocks n := by unfold t blocks; omega
    have arm (v h : Bool) : sum (5*blocks n) (line n (terminal n) v h) = 4 := by
      rw [← last,sum_step,last_row n t last]
      rw [zeros]
      intro i hi
      change sum (n-2*i-10) (fun j => terminal n v h i (i+5+j)) = 0
      apply zeros
      intro j _
      simp [terminal,show i+1 ≠ 5*blocks n by omega]
    simp [arm,hn]
  · simp [hn,show blocks n = 0 by unfold blocks; omega,sum]

private theorem gain_split (n m : Nat) (hn : 20*m+20 ≤ n) (v h : Bool) (t x : Nat)
    (z : zone n t x) :
    missing n (board n m) (Witness.plan n) v h t x + terminal n v h t x =
      gain n (board n m) (Witness.plan n) (face n) v h t x := by
  by_cases r : rim n t x
  · by_cases e : t+1 = 5*blocks n
    · have absent : ¬edited m v h t x := by unfold edited; omega
      have eq := outside hn z absent
      simp [missing,terminal,gain,face,graft,r,z,e,eq]
    · simp [missing,terminal,gain,face,graft,r,z,e]
      omega
  · simp [missing,terminal,gain,face,r]

theorem defect_eight (n m : Nat) (hn : 20*m+20 ≤ n) :
    localDefect n (board n m) (Witness.plan n) 8 = if 30 ≤ n then 16 else 0 := by
  have eq := local_pairs_exact n m hn 8 (by decide)
  rw [radius_count] at eq
  change m + localDefect n (board n m) (Witness.plan n) 8 =
    amount n (gain n (board n m) (Witness.plan n) (face n)) at eq
  have count : amount n (missing n (board n m) (Witness.plan n)) + amount n (terminal n) =
      amount n (gain n (board n m) (Witness.plan n) (face n)) :=
    Nat.le_antisymm
      (amount_pair (fun v h t x z => Nat.le_of_eq (gain_split n m hn v h t x z)))
      (amount_le_add (fun v h t x a b c => Nat.le_of_eq (gain_split n m hn v h t x ⟨a,b,c⟩).symm))
  rw [(rim_exact n m hn).2,terminal_amount] at count
  exact Nat.add_left_cancel (eq.trans count.symm)

private theorem outer_hole (n m : Nat) (hn : 20*m+20 ≤ n) (p : Plan)
    (v h : Bool) (t x : Nat) (z : zone n t x) :
    gain n (board n m) p (face n) v h t x + mark m 5 9 v h t x ≤
      gain n (board n m) p (nine n) v h t x := by
  by_cases hit : v=false ∧ h=false ∧ t<10*m ∧ t%10=5 ∧ x=t+9
  · have e : edited m v h t x := ⟨hit.1,hit.2.1,hit.2.2.1,.inl hit.2.2.2⟩
    obtain ⟨a,b⟩ := inside hn e p
    have last : t+1 ≠ 5*blocks n := by unfold blocks; omega
    have r : ¬rim n t x := by unfold rim; omega
    rw [mark,ite_eq_left hit]
    simp [gain,face,nine,graft,z,r,a,b,last,show t%10≠6 by omega,show x ≤ t+9 by omega]
  · simp only [mark,hit,ite_false,Nat.add_zero,gain,face,nine,decide_eq_true_eq,rim]
    split <;> split <;> omega

theorem defect_jump (n m : Nat) (hn : 20*m+20 ≤ n) :
    m + localDefect n (board n m) (Witness.plan n) 8 ≤
      localDefect n (board n m) (Witness.plan n) 9 := by
  have l := local_pairs_exact n m hn 8 (by decide)
  have r := local_pairs_exact n m hn 9 (by decide)
  rw [radius_count] at l r
  change m + localDefect n (board n m) (Witness.plan n) 8 =
    amount n (gain n (board n m) (Witness.plan n) (face n)) at l
  change m + localDefect n (board n m) (Witness.plan n) 9 =
    amount n (gain n (board n m) (Witness.plan n) (nine n)) at r
  have h := amount_pair (n:=n)
    (a:=gain n (board n m) (Witness.plan n) (face n)) (b:=mark m 5 9)
    (c:=gain n (board n m) (Witness.plan n) (nine n))
    (outer_hole n m hn (Witness.plan n))
  rw [amount_mark n m _ _ hn (by decide) (by decide) (by decide)] at h
  omega

end GuardStrips.Arms.EdgeSwitch
