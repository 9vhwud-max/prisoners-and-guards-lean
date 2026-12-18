import GuardStrips.LedgeWindow

namespace GuardStrips.Ledge
open Rings SquareHall SquareHall.Normal Hall
open Band (M)
set_option maxHeartbeats 1800000

def laps (n : Nat) := 4*n+5

def refMask (v : Bool) (t : Nat) : M :=
  let bits := (List.range 9).map fun i => decide (base v t i = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

private theorem raw_eq (v : Bool) (t i : Nat) :
    raw v (10+t) i = base v t i := by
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
  split <;> apply z <;> omega

theorem ref_get (n : Nat) (v : Bool) (t i : Nat) (ht : t≤10*laps n+3) (hi : i<9) :
    get (reference (side n)) (loc v t i) = base v t i := by
  have u := corner_profile (n:=side n) (x:=(loc v t i).1) (y:=(loc v t i).2)
    false false (by cases v <;> simp [loc] <;> omega)
    (by cases v <;> simp [loc,side] <;> unfold laps at ht <;> omega)
  simp [origin,cornerAt] at u
  rw [get,u,← raw_eq]
  cases v <;> rfl

theorem ref_eq (n : Nat) (v : Bool) (t : Nat) (ht : t≤10*laps n+3) :
    sample v (reference (side n)) t = refMask v t := by
  apply Fin.ext
  unfold sample refMask
  apply congrArg (fun bits : List Bool => (BitVec.ofBoolListLE bits).toNat)
  apply List.map_congr_left
  intro i hi
  rw [ref_get n v t i ht (List.mem_range.mp hi)]

theorem ref_period (v : Bool) (k j : Nat) : refMask v (10*k+j) = refMask v j := by
  have e : base v (10*k+j) = base v j := by
    funext i
    unfold base
    rw [show (10*k+j)%10=j%10 by omega]
  apply Fin.ext
  exact congrArg (fun f : Nat → Nat => (BitVec.ofBoolListLE
    ((List.range 9).map fun i => decide (f i = 1))).toNat) e

theorem ref_cost (v : Bool) (k : Nat) : cost (refMask v) 0 (10*k) = k*quota v := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have a (j : Nat) : cost (refMask v) (10*k) j = cost (refMask v) 0 j := by
      induction j with
      | zero => rfl
      | succ j hj => rw [cost,cost,hj,Nat.zero_add,ref_period]
    rw [Nat.mul_succ,cost_add,ih,Nat.zero_add,a,Nat.succ_mul k (quota v)]
    have check : cost (refMask v) 0 10 = quota v := by cases v <;> decide +kernel
    rw [check]

theorem loc_mem (n : Nat) (v : Bool) (t i : Nat) (ht : t ≤ 10*laps n+3) (hi : i<9) :
    loc v t i ∈ cells (side n) := by
  rw [cells_mem]; unfold laps at ht
  cases v <;> simp [loc,side] <;> omega

theorem pack_region {n : Nat} {p : Point} (m : p ∈ cells n) :
    20 ≤ (pack n p).1 ∧ 20 ≤ (pack n p).2 ∧
    (pack n p).1 < 10*laps n ∧ (pack n p).2 < 10*laps n ∧
    ((pack n p).1-(pack n p).2)+((pack n p).2-(pack n p).1) = gap n p := by
  rw [pack_eq m]
  have b : 20 ≤ offset n p ∧ offset n p ≤ 30*n+25 := by
    unfold offset start origin
    repeat' first | omega | split
  simp only [gap,level,laps];omega

def mid (n : Nat) (p : Point) := 4 ≤ gap n p ∧ gap n p ≤ 8
def flank (n : Nat) (p : Point) := 2 ≤ gap n p ∧ gap n p ≤ 10

variable {n : Nat} {f : Field}

theorem insert_source {p : Point} (m : p ∈ plus (side n) (packed n f)) :
    ∃ q ∈ plus n f, pack n q = p := by
  obtain ⟨_,_,e,d⟩ := extras_mem.mp m
  unfold packed plant at e
  split at e
  · exact List.mem_map.mp (by simpa using (by assumption :
      (p.1,p.2) ∈ (plus n f).map (pack n)))
  split at e <;> omega

theorem remove_source {p : Point} (m : p ∈ minus (side n) (packed n f)) :
    ∃ q ∈ minus n f, pack n q = p := by
  obtain ⟨_,_,d,e⟩ := holes_mem.mp m
  unfold packed plant at e
  split at e
  · omega
  split at e
  · exact List.mem_map.mp (by simpa using (by assumption :
      (p.1,p.2) ∈ (minus n f).map (pack n)))
  omega

theorem edge_eq (n : Nat) (f : Field) (v : Bool) (t : Nat)
    (h : t ≤ 1 ∨ 10*laps n ≤ t) (ht : t ≤ 10*laps n+1) :
    sample v (packed n f) t = refMask v t := by
  rw [← ref_eq n v t (by omega)]
  apply Fin.ext
  unfold sample
  apply congrArg (fun bits : List Bool => (BitVec.ofBoolListLE bits).toNat)
  apply List.map_congr_left
  intro i _
  have eq : get (packed n f) (loc v t i) = get (reference (side n)) (loc v t i) := by
    apply plant_outside
    intro p hp e
    have b := pack_region (change_mem hp)
    rw [e] at b
    cases v <;> simp only [loc,ite_true,ite_false,Bool.false_eq_true] at b <;> omega
  rw [eq]

end GuardStrips.Ledge
