import GuardStrips.TwinWalk
import GuardStrips.LedgeLink
import GuardStrips.ArmSubset
import GuardStrips.Bridge

/-! Drop both rare classes before reading the positive interface.
Deleting cells preserves legality. The first and last two samples are
unaltered by the deletion, since the two exceptional phases are 2,7. -/
namespace GuardStrips.Twin
open Rings SquareHall SquareHall.Normal Hall
open Band (M)
open Ledge (base)
open Ledge (sample loc get laps cost cost_add ref_get edge_eq sample_le sample_bit)
set_option maxHeartbeats 1600000

def wipe (f : Field) : Field := fun x y =>
  if (x=y+9 ∧ y%10=7) ∨ (x=y+10 ∧ y%10=2) then 0 else f x y

theorem wipe_ok {N : Nat} {f : Field} (ok : legal N f) : legal N (wipe f) := by
  apply Arms.legal_of_le ok
  intro x y
  unfold wipe
  split <;> omega

def expected (t : Nat) : M :=
  let bits := (List.range 9).map fun i => decide (baseline t i = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

theorem wiped (f : Field) (t i : Nat) :
    get (wipe f) (loc false t i) =
      if blank t i then 0 else get f (loc false t i) := by
  simp only [wipe,loc,Ledge.get,Bool.false_eq_true,ite_false]
  split <;> split <;> unfold blank at * <;> omega

theorem sample_ref (n t : Nat) (h : t≤10*laps n+3) :
    sample false (wipe (reference (side n))) t = expected t := by
  apply Fin.ext
  unfold sample expected
  apply congrArg (fun bits : List Bool => (BitVec.ofBoolListLE bits).toNat)
  apply List.map_congr_left
  intro i hi
  rw [wiped,ref_get n false t i h (List.mem_range.mp hi),baseline]

theorem ref_period (k j : Nat) : expected (10*k+j) = expected j := by
  have e : baseline (10*k+j) = baseline j := by
    funext i
    unfold baseline
    split <;> split
    · rfl
    · unfold blank at *;omega
    · unfold blank at *;omega
    unfold base
    rw [show (10*k+j)%10=j%10 by omega]
  apply Fin.ext
  exact congrArg (fun f : Nat → Nat => (BitVec.ofBoolListLE
    ((List.range 9).map fun i => decide (f i = 1))).toNat) e

theorem ref_cost (k : Nat) : cost expected 0 (10*k) = k*quota := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have a (j : Nat) : cost expected (10*k) j = cost expected 0 j := by
      induction j with
      | zero => rfl
      | succ j hj => rw [cost,cost,hj,Nat.zero_add,ref_period]
    rw [Nat.mul_succ,cost_add,ih,Nat.zero_add,a,Nat.succ_mul k quota]
    have check : cost expected 0 10 = quota := by decide +kernel
    rw [check]

theorem exact_read (n : Nat) :
    cost (sample false (wipe (reference (side n)))) 0 (10*laps n) = laps n * quota := by
  rw [← ref_cost]
  suffices h : ∀ m, m ≤ 10*laps n → cost (sample false (wipe (reference (side n)))) 0 m =
      cost expected 0 m from h _ (by omega)
  intro m
  induction m with
  | zero => intros;rfl
  | succ m ih =>
    intro h
    rw [cost,cost,ih (by omega),Nat.zero_add,sample_ref _ _ (by omega)]

theorem rim (f : Field) (t : Nat) (h : t%10≤1) :
    sample false (wipe f) t = sample false f t := by
  apply Fin.ext
  unfold sample
  apply congrArg (fun bits : List Bool => (BitVec.ofBoolListLE bits).toNat)
  apply List.map_congr_left
  intro i _
  rw [wiped,ite_eq_right (by unfold blank;omega)]

variable {n : Nat} {f : Field}

theorem clipped (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, Bridge.belt n p) (t : Nat) (ht : t<10*laps n+2) :
    cut t (sample false (wipe (packed n f)) t) = true := by
  have m : ∀ p ∈ plus n f, Ledge.mid n p := by
    intro p h
    have b := a p h
    have c := Bridge.abs_gap n p
    unfold Bridge.belt at b
    unfold Ledge.mid
    split at c <;> omega
  have b := Ledge.packed_crop hn g m false t ht
  apply List.all_eq_true.mpr
  intro i hi
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  apply Classical.or_iff_not_imp_left.mpr
  intro off
  unfold baseline
  by_cases e : blank t i.val
  · rw [ite_eq_left e]
    apply Nat.le_trans (sample_le _ _ _ _ i.isLt)
    rw [wiped,ite_eq_left e]
    exact Nat.le_refl _
  rw [ite_eq_right e]
  have d := List.all_eq_true.mp b i hi
  simp only [Bool.or_eq_true,decide_eq_true_eq] at d
  have s := d.resolve_left off
  unfold Ledge.one at s ⊢
  rw [sample_bit _ _ _ _ i.isLt] at s
  rw [sample_bit _ _ _ _ i.isLt,wiped,ite_eq_right e]
  exact s

theorem price (cert : test) (hn : 20≤n) (g : Interior n f)
    (a : ∀ p ∈ plus n f, Bridge.belt n p) :
    cost (sample false (wipe (packed n f))) 0 (10*laps n) ≤
    cost (sample false (wipe (reference (side n)))) 0 (10*laps n) := by
  have h := telescope cert (sample false (wipe (packed n f))) (laps n) (by
    intro t ht
    exact ⟨clipped hn g a t ht,Ledge.from_board (wipe_ok (packed_legal hn g)) false _
      (by unfold laps at ht; unfold side;omega)⟩)
  rw [rim _ 0 (by omega),rim _ 1 (by omega),rim _ (10*laps n) (by omega),
    rim _ (10*laps n+1) (by omega),edge_eq n f false 0 (by omega) (by omega),
    edge_eq n f false 1 (by omega) (by omega), edge_eq n f false _ (.inr (Nat.le_refl _)) (by omega),
    edge_eq n f false (10*laps n+1) (by omega) (by omega),Ledge.ref_period false _ 1,
    show Ledge.refMask false (10*laps n) = Ledge.refMask false 0 from Ledge.ref_period false (laps n) 0] at h
  rw [exact_read]
  omega

end GuardStrips.Twin
