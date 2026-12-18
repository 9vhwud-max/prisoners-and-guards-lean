import GuardStrips.BandGeometry

/-!
# From the actual board to a seven-layer corner test

Only the eight off-track positions at distances 5 through 8 from the
diagonal are prescribed on each layer. The nine central bits come from
the board itself. Reflection of either or both axes is allowed.
-/
namespace GuardStrips.Band
open Rings

variable {n j t z : Nat} {f : Field} {e s : Bool} {p : Phase}

private def inward (n : Nat) (f : Field) (e s : Bool) (x y : Nat) :=
  f (if e then n-1-x else x) (if s then n-1-y else y)

/-- At layer t, z is eight plus the signed diagonal offset. -/
def sample (n : Nat) (f : Field) (e s : Bool) (t z : Nat) :=
  inward n f e s (t+(z-8)) (t+(8-z))

/-- A single phase on the two narrow arm fringes of a seven-layer block.
The last argument of `cell` is immaterial off the track. -/
def ArmMatch (n : Nat) (f : Field) (e s : Bool) (j : Nat) (p : Phase) : Prop :=
  ∀ t z, j ≤ t → t ≤ j+6 → z ≤ 16 → z < 4 ∨ 12 < z →
    sample n f e s t z = cell p t z 0

private theorem sample_binary (ok : legal n f) (hn : 2*j+30 ≤ n)
    (ht : t ≤ j+6) (hz : z ≤ 16) : sample n f e s t z ≤ 1 := by
  unfold sample inward
  have x : (if e then n-1-(t+(z-8)) else t+(z-8)) < n := by split <;> omega
  have y : (if s then n-1-(t+(8-z)) else t+(8-z)) < n := by split <;> omega
  rcases ok _ _ x y with h|⟨h,_⟩ <;> omega

private theorem read_cell (ok : legal n f) (hn : 2*j+30 ≤ n) (hj : j%5=0)
    (agree : ArmMatch n f e s j p) (ht : t ≤ 6) (hz : z ≤ 16) :
    cell p t z (trace n f e s (j+t)) = sample n f e s (j+t) z := by
  by_cases on : 4 ≤ z ∧ z ≤ 12
  · rw [cell,ite_eq_left on,trace_bit _ _ _ _ _ _ (by omega)]
    have h : view n f e s (j+t) (z-4) = sample n f e s (j+t) z := by
      simp only [view,sample,inward,show z-4-4 = z-8 by omega,show 4-(z-4)=8-z by omega]
    have b := sample_binary (e := e) (s := s) (t := j+t) ok hn (by omega) hz
    rw [h]
    rcases (show sample n f e s (j+t) z = 0 ∨ sample n f e s (j+t) z = 1 by omega)
      with v|v <;> simp [v]
  rw [agree (j+t) z (by omega) (by omega) hz (by omega)]
  simp only [cell,ite_eq_right on,show (j+t)%5=t%5 by omega]

private theorem closed_sum (v : Field) (e s : Bool) :
    ((List.range 9).map fun k => v (if e then 2-k/3 else k/3)
      (if s then 2-k%3 else k%3)).sum = around v + v 1 1 := by
  cases e <;> cases s <;>
    simp [show List.range 9 = [0,1,2,3,4,5,6,7,8] by rfl,around] <;> omega

private theorem closed_bound (ok : legal n f) (x y : Nat) (hx : x+2<n) (hy : y+2<n)
    (occ : inward n f e s (x+1) (y+1) ≠ 0) :
    ((List.range 9).map fun k => inward n f e s (x+k/3) (y+k%3)).sum ≤ 5 := by
  let X := if e then n-1-(x+1) else x+1
  let Y := if s then n-1-(y+1) else y+1
  let v := window f n X Y
  have bx : 0 < X ∧ X+1<n := by unfold X; split <;> omega
  have by' : 0 < Y ∧ Y+1<n := by unfold Y; split <;> omega
  have recode (a b : Nat) (ha : a≤2) (hb : b≤2) :
      inward n f e s (x+a) (y+b) = v (if e then 2-a else a) (if s then 2-b else b) := by
    cases e <;> cases s <;>
      simp only [v,window,pad,inward,X,Y,Bool.false_eq_true,ite_false,ite_true] <;>
      rw [ite_eq_right (by omega)] <;> congr 1 <;> omega
  have eq : ((List.range 9).map fun k => inward n f e s (x+k/3) (y+k%3)).sum =
      around v + v 1 1 := by
    rw [← closed_sum v e s]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    exact recode _ _ (by omega) (by omega)
  have xy : f X Y ≠ 0 := occ
  have centre : v 1 1 = f X Y := by
    unfold v window pad; rw [ite_eq_right (by omega)]; rfl
  rcases ok X Y (by omega) (by omega) with a|⟨a,b⟩
  · exact False.elim (xy a)
  have sx : span n X = 3 := by simp [span,show X ≠ 0 by omega,bx.2]
  have sy : span n Y = 3 := by simp [span,show Y ≠ 0 by omega,by'.2]
  rw [sx,sy] at b
  rw [eq,centre,a]
  change 2 * around v ≤ 3*3-1 at b
  omega

private theorem combine_slices (l : List Nat) (a b c g : Nat → Nat)
    (u : ∀ k ∈ l, a k + (b k + c k) = g k) :
    (l.map a).sum + ((l.map b).sum + (l.map c).sum) = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    specialize ih (fun i hi => u i (by simp [hi]))
    have e := u k (by simp)
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem one_layer (ok : legal n f) (hn : 2*j+30 ≤ n) (hj : j%5=0)
    (agree : ArmMatch n f e s j p) (r : Nat) (hr : r ≤ 4) :
    let u := trace n f e s
    allowed p (r+1) (u (j+r)) (u (j+r+1)) (u (j+r+2)) = true := by
  let u := trace n f e s
  unfold allowed
  apply List.all_eq_true.mpr
  intro i _
  split
  · rfl
  rename_i filled
  apply decide_eq_true
  let X := j+r+(i.val-6)
  let Y := j+r+(6-i.val)
  have c : cell p (r+1) (i.val+2) (u (j+r+1)) = inward n f e s (X+1) (Y+1) := by
    rw [show j+r+1=j+(r+1) by omega,read_cell ok hn hj agree (by omega) (by omega)]
    unfold sample X Y
    congr 1 <;> omega
  have pop : inward n f e s (X+1) (Y+1) ≠ 0 := fun z => filled (c.trans z)
  have ub := closed_bound ok X Y (by unfold X; omega) (by unfold Y; omega) pop
  apply Nat.le_trans _ ub
  apply Nat.le_of_eq
  unfold slice
  apply combine_slices
  intro k hk
  have small := List.mem_range.mp hk
  let a := i.val-6+k/3
  let b := 6-i.val+k%3
  let z := i.val+2+k/3-k%3
  have hz : z ≤ 16 := by unfold z; omega
  have h : min a b ≤ 2 := by unfold a b; omega
  have translate (m : Nat) (who : min a b = m) :
      cell p (r+1-1+m) z (u (j+r+m)) = inward n f e s (X+k/3) (Y+k%3) := by
    rw [show r+1-1+m = r+m by omega,show j+r+m=j+(r+m) by omega,
      read_cell ok hn hj agree (by omega) hz]
    unfold sample
    unfold a b at who
    unfold z X Y
    congr 1 <;> omega
  rcases (show min a b=0 ∨ min a b=1 ∨ min a b=2 by omega) with d|d|d
  · simp only [a,b] at d
    simp [d]
    exact translate 0 d
  · simp only [a,b] at d
    simp [d]
    exact translate 1 d
  · simp only [a,b] at d
    simp [d]
    exact translate 2 d

/-- Correct arm data in the fringe suffice to pass a whole block.
No assumption is made on the nine free bits in any layer. -/
theorem arm_block (ok : legal n f) (hn : 2*j+30 ≤ n) (hj : j%5=0)
    (agree : ArmMatch n f e s j p) : blockOK (trace n f e s) j = true := by
  apply List.any_eq_true.mpr
  refine ⟨p,List.mem_finRange p,decide_eq_true ?_⟩
  have step := one_layer ok hn hj agree
  exact ⟨step 0 (by decide),step 1 (by decide),step 2 (by decide),
    step 3 (by decide),step 4 (by decide)⟩

/-- Every phase misses an actual arm cell at a failed block. -/
theorem failure_mismatch (ok : legal n f) (hn : 2*j+30 ≤ n) (hj : j%5=0)
    (failed : blockOK (trace n f e s) j = false) (p : Phase) :
    ∃ t z, j ≤ t ∧ t ≤ j+6 ∧ z ≤ 16 ∧ (z < 4 ∨ 12 < z) ∧
      sample n f e s t z ≠ cell p t z 0 := by
  apply Classical.byContradiction
  intro no
  have agree : ArmMatch n f e s j p := by
    intro t z lo hi hz out
    apply Classical.byContradiction
    intro ne
    exact no ⟨t,z,lo,hi,hz,out,ne⟩
  have := arm_block ok hn hj agree
  simp [failed] at this

end GuardStrips.Band
