import GuardStrips.HearthWindow
import GuardStrips.Bridge
import GuardStrips.WingHalo


namespace GuardStrips.Hearth
open Rings SquareHall SquareHall.Normal Hall
set_option maxHeartbeats 1800000

def laps (n : Nat) := 4*n+4

theorem pack_region {n : Nat} {p : Point} (m : p ∈ cells n) :
    20 ≤ (pack n p).1 ∧ 20 ≤ (pack n p).2 ∧
    (pack n p).1 < 10*laps n ∧ (pack n p).2 < 10*laps n := by
  rw [pack_eq m]
  have b : 20 ≤ offset n p ∧ offset n p ≤ 30*n+25 := by
    unfold offset start origin
    repeat' first | omega | split
  simp only [level,laps];omega

open SquareHall.Wing (delta delta_eq)

def refMask (t : Nat) : M :=
  let bits := (List.range 10).map fun i => decide (base t i = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

private theorem raw_eq (t i : Nat) :
    raw (10+t) i = base t i := by
  unfold base raw
  have z (x y : Nat) (a b : Nat) (h : min x y % 10 = min a b % 10)
      (e : x-y=a-b) (d : y-x=b-a) (r : max x y % 2 = max a b % 2) :
      Diagonal.corner false 0 x y = Diagonal.corner false 0 a b := by
    simp only [Diagonal.corner,Bool.false_eq_true,false_and,ite_false,Nat.add_zero]
    rw [h,show 4+x-y=4+a-b by omega]
    split
    · rw [ite_eq_left (by omega)]
    rw [ite_eq_right (by omega)]
    unfold Diagonal.stripe
    rw [show min x y%5=min a b%5 by omega,show (1+max x y)%2=(1+max a b)%2 by omega]
  apply z <;> omega

theorem ref_get (n : Nat) (t i : Nat) (ht : t≤10*laps n+3) (hi : i<10) :
    get (reference (side n)) (loc t i) = base t i := by
  have u := corner_profile (n:=side n) (x:=(loc t i).1) (y:=(loc t i).2)
    false false (by simp [loc] <;> omega)
    (by simp [loc,side] <;> unfold laps at ht <;> omega)
  simp [origin,cornerAt] at u
  rw [get,u,← raw_eq]
  unfold raw loc
  congr 1 <;> omega

theorem ref_eq (n : Nat) (t : Nat) (ht : t≤10*laps n+3) :
    sample (reference (side n)) t = refMask t := by
  apply Fin.ext
  unfold sample refMask
  apply congrArg (fun bits : List Bool => (BitVec.ofBoolListLE bits).toNat)
  apply List.map_congr_left
  intro i hi
  rw [ref_get n t i ht (List.mem_range.mp hi)]

theorem ref_period (k j : Nat) : refMask (10*k+j) = refMask j := by
  have e : base (10*k+j) = base j := by
    funext i
    unfold base
    rw [show (10*k+j)%10=j%10 by omega]
  apply Fin.ext
  exact congrArg (fun f : Nat → Nat => (BitVec.ofBoolListLE
    ((List.range 10).map fun i => decide (f i = 1))).toNat) e

theorem ref_cost (k : Nat) : cost refMask 0 (10*k) = k*quota := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have a (j : Nat) : cost refMask (10*k) j = cost refMask 0 j := by
      induction j with
      | zero => rfl
      | succ j hj => rw [cost,cost,hj,Nat.zero_add,ref_period]
    rw [Nat.mul_succ,cost_add,ih,Nat.zero_add,a,Nat.succ_mul k quota]
    have check : cost refMask 0 10 = quota := by decide +kernel
    rw [check]

theorem loc_mem (n : Nat) (t i : Nat) (ht : t ≤ 10*laps n+3) (hi : i<10) :
    loc t i ∈ cells (side n) := by
  rw [cells_mem]; unfold laps at ht
  simp [loc,side] <;> omega

def mid (n : Nat) (p : Point) := -3 ≤ delta n p ∧ delta n p ≤ 3
def flank (n : Nat) (p : Point) := -4 ≤ delta n p ∧ delta n p ≤ 5

theorem edge_eq (n : Nat) (f : Field) (g : Interior n f) (t : Nat)
    (h : t ≤ 1 ∨ 10*laps n ≤ t) (ht : t ≤ 10*laps n+1) :
    sample (packed n f) t = refMask t := by
  rw [← ref_eq n t (by omega)]
  apply Fin.ext
  unfold sample
  apply congrArg (fun bits : List Bool => (BitVec.ofBoolListLE bits).toNat)
  apply List.map_congr_left
  intro i _
  have eq : get (packed n f) (loc t i) = get (reference (side n)) (loc t i) := by
    apply plant_outside
    intro p hp e
    have b := pack_region (change_mem hp)
    have r : 30 ≤ (pack n p).2 := by
      have u := (g.support p hp).2.1
      rw [pack_eq (change_mem hp)]
      have z : 20 ≤ offset n p := by unfold offset start;omega
      omega
    rw [e] at b r
    simp only [loc] at b r <;> omega
  rw [eq]

end GuardStrips.Hearth
