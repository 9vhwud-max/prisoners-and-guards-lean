import GuardStrips.ArmSubset
import GuardStrips.ArmModel

/-!
# An independent phase at each end of each arm

Only the first four straight sites at either end (offsets 5 to 8) enter
a corner test. The two ends need not have a common phase. An exception
weight g is needed only at sites where the chosen pattern has an occupant
but the actual board does not.
-/
namespace GuardStrips.Arms
open Rings Band

abbrev EndPlan := Bool → Bool → Bool → Nat → Nat

/-- The third flag chooses the high-coordinate end of the line.
The central square and the interior of each long arm are not constrained. -/
def Fringe (n : Nat) (f : Field) (g : Values) (r : EndPlan) : Prop :=
  ∀ v h a t d, 2*t+20 ≤ n → 5 ≤ d → d ≤ 8 →
    let x := axis n a (t+d)
    g v h t x = 0 → Diagonal.stripe t (x+r v h a (t/5)) ≤ actual n f v h t x

def endpoint (n : Nat) (g : Values) (v h a : Bool) (t : Nat) : Nat :=
  ((List.range 4).map fun i => g v h t (axis n a (t+5+i))).sum

def fringeWeight (n : Nat) (g : Values) (e s : Bool) (t : Nat) : Nat :=
  endpoint n g false s e t + endpoint n g true e s t

variable {n t d j : Nat} {f : Field} {g : Values} {r : EndPlan} {v h a e s : Bool}

private theorem edge_sum (ht : 2*t+20 ≤ n) :
    endpoint n g v h false t + endpoint n g v h true t ≤ line n g v h t := by
  let m := n-2*t-18
  have l : n-2*t-10 = (4+m)+4 := by unfold m; omega
  simp only [line,l,List.range_add,List.map_append,List.sum_append,List.map_map,
    Function.comp_def,endpoint,axis,Bool.false_eq_true,ite_false,ite_true]
  have rev : ∀ i, i ≤ 3 → t+5+(4+m+i)=n-1-(t+5+(3-i)) := by
    intro i hi
    unfold m
    omega
  have r0 := rev 0 (by decide)
  have r1 := rev 1 (by decide)
  have r2 := rev 2 (by decide)
  have r3 := rev 3 (by decide)
  simp only [show List.range 4 = [0,1,2,3] by rfl,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,r0,r1,r2,r3,Nat.reduceSub]
  omega

theorem disjoint_fringe (ht : 2*t+20 ≤ n) :
    fringeWeight n g false false t + fringeWeight n g true false t +
    fringeWeight n g false true t + fringeWeight n g true true t ≤ layer n g t := by
  have b (v h : Bool) := edge_sum (g:=g) (v:=v) (h:=h) ht
  have := b false false
  have := b false true
  have := b true false
  have := b true true
  unfold fringeWeight layer
  omega

private theorem end_zero (h0 : endpoint n g v h a t = 0) (lo : 5 ≤ d) (hi : d ≤ 8) :
    g v h t (axis n a (t+d)) = 0 := by
  have eq (l : List Nat) (q : Nat → Nat) (zero : (l.map q).sum = 0)
      (x : Nat) (mem : x ∈ l) : q x = 0 := by
    induction l with
    | nil => contradiction
    | cons y l ih =>
      simp only [List.map_cons,List.sum_cons] at zero
      rcases List.mem_cons.mp mem with rfl|m
      · omega
      · exact ih (by omega) m
  have u := eq (List.range 4) (fun i => g v h t (axis n a (t+5+i))) h0 (d-5)
    (List.mem_range.mpr (by omega))
  simpa only [show t+5+(d-5)=t+d by omega] using u

private def bitPhase (n : Nat) (r : EndPlan) (v h a : Bool) (j : Nat) : Fin 2 :=
  ⟨(j + r v h a (j/5) + (if a then n-1 else 0))%2,by omega⟩

private def mergePhase (x y : Fin 2) : Phase := ⟨x.val+2*y.val,by omega⟩

private theorem bit_lo : ∀ x y : Fin 2,
    ((mergePhase x y).val.testBit 0).toNat = x.val := by decide

private theorem bit_hi : ∀ x y : Fin 2,
    ((mergePhase x y).val.testBit 1).toNat = y.val := by decide

private def phaseAt (n : Nat) (r : EndPlan) (e s : Bool) (j : Nat) : Phase :=
  mergePhase (bitPhase n r false s e j) (bitPhase n r true e s j)

private theorem phase_eq (hn : 2*t+20 ≤ n) (hj : j%5 = 0) (lo : j ≤ t) (hi : t ≤ j+5)
    (hd : d ≤ 8) :
    (if t%5 = 1 then 0 else if t%5 = 0 ∨ t%5 = 2 then 1
     else (t%5+d+1+(bitPhase n r v h a j).val)%2) =
    Diagonal.stripe t (axis n a (t+d)+r v h a (t/5)) := by
  unfold Diagonal.stripe
  by_cases e1 : t%5=1
  · simp [e1]
  by_cases e2 : t%5 = 0 ∨ t%5 = 2
  · simp [e1,e2]
  rw [ite_eq_right e1,ite_eq_right e2,ite_eq_right e2,ite_eq_right e1]
  have qr : t/5 = j/5 := by omega
  rw [qr]
  unfold bitPhase axis
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem quiet_block (ok : legal n f) (fr : Fringe n f g r)
    (hn : 2*j+40 ≤ n) (hj : j%5=0)
    (quiet : ∀ t, j ≤ t → t ≤ j+5 → fringeWeight n g e s t = 0) :
    blockOK (trace n f e s) j = true := by
  apply arm_subset (p:=phaseAt n r e s j) ok (by omega) hj
  intro t z lo hi hz out
  have off : ¬ (4 ≤ z ∧ z ≤ 12) := by omega
  rw [cell,ite_eq_right off]
  by_cases last : t=j+6
  · rw [ite_eq_left (show t%5=1 by omega)]
    exact Nat.zero_le _
  have hi' : t ≤ j+5 := by omega
  have ht : 2*t+20 ≤ n := by omega
  have u := quiet t lo hi'
  unfold fringeWeight at u
  rcases out with vert|hor
  · have ze : endpoint n g true e s t = 0 := by omega
    have b := end_zero (d:=8-z) ze (by omega) (by omega)
    have goal := fr true e s t (8-z) ht (by omega) (by omega) b
    simp only [phaseAt,ite_eq_left (show z < 8 by omega),bit_hi,
      show z-8+(8-z)=8-z by omega]
    rw [phase_eq ht hj lo hi' (by omega)]
    change _ ≤ f (axis n e (t+(z-8))) (axis n s (t+(8-z)))
    rw [show t+(z-8)=t by omega]
    exact goal
  · have ze : endpoint n g false s e t = 0 := by omega
    have b := end_zero (d:=z-8) ze (by omega) (by omega)
    have goal := fr false s e t (z-8) ht (by omega) (by omega) b
    simp only [phaseAt,ite_eq_right (show ¬ z < 8 by omega),bit_lo,
      show z-8+(8-z)=z-8 by omega]
    rw [phase_eq ht hj lo hi' (by omega)]
    change _ ≤ f (axis n e (t+(z-8))) (axis n s (t+(8-z)))
    rw [show t+(8-z)=t by omega]
    exact goal

end GuardStrips.Arms
