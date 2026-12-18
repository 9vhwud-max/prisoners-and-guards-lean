import GuardStrips.WingHalo

/-! # Exact phase tests

For regular additions only: the zero at the centre is a hypothesis.
In the twelve-offset strip the tests are a 12-by-10 table. Outside
it a whole wing is automatically transferable.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Normal
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def exactRule (d : Int) (t : Nat) :=
  d ≤ -4 ∨ 9 ≤ d ∨ (6 ≤ d ∧ t=6) ∨ (d=8 ∧ t=3)

def leftRule (d : Int) (t : Nat) :=
  d ≤ -3 ∨ ((d = -2 ∨ d=0) ∧ (t=1 ∨ t=9)) ∨ (d = -1 ∧ (t=1 ∨ t=8))

def rightRule (d : Int) (t : Nat) :=
  8 ≤ d ∨ (d=7 ∧ (t=4 ∨ t=6)) ∨ (d=6 ∧ t=6)

def routed (d : Int) (t : Nat) := leftRule d t ∨ (7 ≤ d ∧ rightRule d t)

instance (d : Int) (t : Nat) : Decidable (exactRule d t) := by unfold exactRule; infer_instance
instance (d : Int) (t : Nat) : Decidable (leftRule d t) := by unfold leftRule; infer_instance
instance (d : Int) (t : Nat) : Decidable (rightRule d t) := by unfold rightRule; infer_instance
instance (d : Int) (t : Nat) : Decidable (routed d t) := by unfold routed; infer_instance

def sample (i : Fin 12) (j : Fin 10) : Point :=
  (10+j.val+(i.val-3),10+j.val+(3-i.val))

def blank (i : Fin 12) (j : Fin 10) :=
  template (sample i j).1 (sample i j).2 = 0

instance (i : Fin 12) (j : Fin 10) : Decidable (blank i j) := by unfold blank;infer_instance

private theorem finite : ∀ i : Fin 12, ∀ j : Fin 10, blank i j →
    (sameHalo (sample i j) ↔ exactRule ((i.val:Int)-3) j.val) ∧
    (subHalo false (sample i j) ↔ leftRule ((i.val:Int)-3) j.val) ∧
    (subHalo true (sample i j) ↔ rightRule ((i.val:Int)-3) j.val) := by
  decide +kernel

def census (A : Int → Nat → Bool) : Nat :=
  ((List.finRange 12).flatMap fun i => (List.finRange 10).filter fun j =>
    decide (blank i j) && A ((i.val:Int)-3) j.val).length

theorem table_size :
    census (fun _ _ => true) = 49 ∧
    census (fun d t => decide (exactRule d t)) = 4 ∧
    census (fun d t => decide (leftRule d t)) = 10 ∧
    census (fun d t => decide (rightRule d t)) = 7 ∧
    census (fun d t => !decide (routed d t)) = 33 := by decide +kernel

def step (p : Point) (k : Nat) : Point := (p.1+10*k,p.2+10*k)

private theorem step_stripe (b : Bool) (p : Point) (k : Nat) :
    stripe b (step p k) = stripe b p := by
  have h (x y : Nat) : Diagonal.stripe (x+10*k) (y+10*k) = Diagonal.stripe x y := by
    unfold Diagonal.stripe
    rw [show (x+10*k)%5=x%5 by omega,show (1+(y+10*k))%2=(1+y)%2 by omega]
  cases b <;> exact h _ _

private theorem shift (p : Point) (k : Nat) (lo : 2 ≤ p.1 ∧ 2 ≤ p.2) :
    (sameHalo (step p k) ↔ sameHalo p) ∧
    (∀ b, subHalo b (step p k) ↔ subHalo b p) := by
  have point (i j : Fin 5) : haloPoint (step p k) i j = step (haloPoint p i j) k := by
    simp only [haloPoint,step,Prod.mk.injEq]
    omega
  have same (q : Point) : sameAt (step p k) (step q k) ↔ sameAt p q := by
    unfold sameAt
    rw [step_stripe]
    simp only [step,Nat.add_le_add_iff_right,Nat.add_lt_add_iff_right,template_period]
  have sub (b : Bool) (q : Point) : subAt b (step q k) ↔ subAt b q := by
    unfold subAt
    rw [step_stripe]
    simp only [step,template_period]
  simp only [sameHalo,subHalo,point,same,sub,and_self,implies_true]

variable {n : Nat} {p : Point} {f : Field}

theorem table (m : p ∈ plus n f) (r : regular n p)
    (a : -3 ≤ delta n p) (b : delta n p ≤ 8) :
    (movable n p ↔ exactRule (delta n p) (phase n p)) ∧
    (subHalo false (pack n p) ↔ leftRule (delta n p) (phase n p)) ∧
    (subHalo true (pack n p) ↔ rightRule (delta n p) (phase n p)) := by
  have h : p ∈ cells n := change_mem (List.mem_append.mpr (.inl m))
  have d := delta_eq h
  have bigger : 20 ≤ offset n p := by unfold offset start; omega
  have x : 20 ≤ (pack n p).1 := by rw [pack_eq h]; simp only; omega
  have y : 20 ≤ (pack n p).2 := by rw [pack_eq h]; simp only; omega
  let i : Fin 12 := ⟨(delta n p+3).toNat,by omega⟩
  let j : Fin 10 := ⟨phase n p,by unfold phase; omega⟩
  let k := min (pack n p).1 (pack n p).2 / 10 - 1
  have di : (i.val : Int)-3 = delta n p := by unfold i; simp only; omega
  have eq : pack n p = step (sample i j) k := by
    apply Prod.ext <;> simp only [step,sample,j,phase,k] <;> omega
  have z := phase_zero m r
  rw [eq] at z
  simp only [step,template_period] at z
  have t := finite i j z
  rw [di] at t
  have sh := shift (sample i j) k (by simp only [sample]; omega)
  rw [movable_iff h r,eq,sh.1,sh.2,sh.2]
  exact t

theorem exact_phase (m : p ∈ plus n f) (r : regular n p) :
    movable n p ↔ exactRule (delta n p) (phase n p) := by
  by_cases o : outer n p
  · exact iff_of_true (outer_movable r o) (by unfold exactRule; unfold outer at o; omega)
  unfold outer at o
  exact (table m r (by omega) (by omega)).1

end GuardStrips.SquareHall.Wing
