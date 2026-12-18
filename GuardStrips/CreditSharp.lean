import GuardStrips.CreditPlan
import GuardStrips.ArmWitness

/-! Sharpness of the 16-unit phase spread for the *signed* end
correction X-C. This is not a claim of sharpness after truncation. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum)

def opposite (p : Plan) : Plan := fun v h k => p v h k + 1

private theorem row_split (n t : Nat) (ht : 2*t+18 ≤ n) (g : Values) (v h : Bool) :
    line n g v h t =
      sum 4 (fun i => g v h t (t+5+i)) +
      sum (n-2*t-18) (fun i => g v h t (t+9+i)) +
      sum 4 (fun i => g v h t (n-t-9+i)) := by
  have a (i : Nat) : t+5+(4+i) = t+9+i := by omega
  have b (i : Nat) : t+5+(4+(n-2*t-18)+i) = n-t-9+i := by omega
  unfold line
  rw [show n-2*t-10=4+(n-2*t-18)+4 by omega]
  simp only [sum,List.range_add,List.map_append,List.map_map,Function.comp_def,
    List.sum_append,a,b]

private theorem end_gain (n : Nat) (hn : 30 ≤ n) (v h : Bool) (t x : Nat)
    (last : t+1=5*blocks n)
    (ends : ∀ i, i<4 → t+5 ≤ x+i ∧ x+i+t+5 < n ∧ rim n t (x+i)) :
    let f := BandRepair.repaired n
    let p := Witness.plan n
    sum 4 (fun i => retained n f p v h t (x+i)) =
    sum 4 (fun i => retained n f (opposite p) v h t (x+i)) + 2 := by
  let f := BandRepair.repaired n
  let p := Witness.plan n
  have a (i : Nat) (hi : i<4) :
      retained n f p v h t (x+i) = target p v h t (x+i) ∧
      retained n f (opposite p) v h t (x+i) = 0 := by
    obtain ⟨hx,hr,r⟩ := ends i hi
    have eq : actual n f v h t (x+i) = target p v h t (x+i) :=
      Witness.matches_plan n (by omega) v h _ _ (by omega) hx hr
    have opp : target p v h t (x+i) + target (opposite p) v h t (x+i) = 1 := by
      simp [target,opposite,Diagonal.stripe,show t%5=4 by omega]
      omega
    simp only [retained,r,ite_true,eq]
    omega
  have u : sum 4 (fun i => retained n f p v h t (x+i)) =
      sum 4 (fun i => target p v h t (x+i)) :=
    congrArg List.sum (List.map_congr_left fun i hi => (a i (List.mem_range.mp hi)).1)
  have w : sum 4 (fun i => retained n f (opposite p) v h t (x+i)) =
      sum 4 (fun _ => 0) :=
    congrArg List.sum (List.map_congr_left fun i hi => (a i (List.mem_range.mp hi)).2)
  change sum 4 (fun i => retained n f p v h t (x+i)) =
    sum 4 (fun i => retained n f (opposite p) v h t (x+i)) + 2
  rw [u,w]
  simp [sum,show List.range 4=[0,1,2,3] by rfl,target,Diagonal.stripe,show t%5=4 by omega]
  omega

private theorem side_gain (n : Nat) (hn : 30 ≤ n) (v h : Bool) :
    let f := BandRepair.repaired n
    let p := Witness.plan n
    clearSide n f p v h = clearSide n f (opposite p) v h + 4 := by
  let f := BandRepair.repaired n
  let p := Witness.plan n
  let t := 5*blocks n-1
  have last : t+1=5*blocks n := by unfold t blocks; omega
  have size : 2*t+18 ≤ n := by unfold blocks at last; omega
  have l := end_gain n hn v h t (t+5) last (by intro i hi; unfold rim; omega)
  have r := end_gain n hn v h t (n-t-9) last (by intro i hi; unfold rim; omega)
  have mid : sum (n-2*t-18) (fun i => retained n f p v h t (t+9+i)) =
      sum (n-2*t-18) (fun i => retained n f (opposite p) v h t (t+9+i)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp [retained, show ¬rim n t (t+9+i) by unfold rim; omega]
  dsimp only [clearSide]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),row_split n t size,row_split n t size]
  unfold f p at mid
  rw [l,r,mid]
  omega

theorem clearing_sharp (n : Nat) (hn : 30 ≤ n) :
    let f := BandRepair.repaired n
    let p := Witness.plan n
    clearing n f p = clearing n f (opposite p) + 16 := by
  dsimp only [clearing]
  rw [side_gain n hn false false,side_gain n hn false true,
    side_gain n hn true false,side_gain n hn true true]
  omega

/-- The signed correction X-C has range exactly 16 on these witnesses. -/
theorem phase_spread_sharp (n : Nat) (hn : 30 ≤ n) :
    let f := BandRepair.repaired n
    let p := Witness.plan n
    amount n (extra n f (opposite p)) + credits n f p =
      amount n (extra n f p) + credits n f (opposite p) + 16 := by
  have h := BandRepair.repaired_legal n (by omega)
  have := credit_identity n (by omega) _ h (Witness.plan n)
  have := credit_identity n (by omega) _ h (opposite (Witness.plan n))
  have := clearing_sharp n hn
  dsimp only at *
  omega

end GuardStrips.Arms
