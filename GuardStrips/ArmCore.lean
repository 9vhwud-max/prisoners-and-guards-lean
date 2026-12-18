import GuardStrips.WedgeCount
import GuardStrips.RigidLaw

/-! The core is not an ordinary board: at its cut edges an occupant
may still have four occupied neighbours. Tiling copies with a single
empty separating row and column gives the periodic density estimate
without applying an ordinary-board bound to this cut-out. -/
namespace GuardStrips.Arms
open Rings Band
open Rigid (sum)

private def tile (s t : Nat) (f : Field) : Rigid.Grid := fun i j =>
  if j%(s+1)<s ∧ i%(s+1)<s then f (t+j%(s+1)) (t+i%(s+1)) else 0

private theorem tile_bin (n s t : Nat) (hn : 2*t+s=n) (f : Field) (ok : legal n f) :
    Rigid.Binary (tile s t f) := by
  intro i j
  unfold tile
  split
  · have := ok (t+j%(s+1)) (t+i%(s+1)) (by omega) (by omega)
    omega
  · omega

private theorem adjacent_idx {i s r : Nat} (a : (i+1)%(s+1)<s) (b : (i+r)%(s+1)<s)
    (hr : r ≤ 2) : (i+r)%(s+1)+1=(i+1)%(s+1)+r := by
  have e (d : Nat) : (i+d)%(s+1)=(i%(s+1)+d)%(s+1) := by simp
  have u := Nat.mod_lt i (show 0<s+1 by omega)
  have cases (d : Nat) (hd : d ≤ 2) :
      (i+d)%(s+1) = i%(s+1)+d ∨
      (i+d)%(s+1)+(s+1) = i%(s+1)+d := by
    rw [e d]
    by_cases h : i%(s+1)+d < s+1
    · exact .inl (Nat.mod_eq_of_lt h)
    right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have := cases 1 (by omega)
  have := cases r hr
  omega

private theorem compare {n s t i j : Nat} (hn : 2*t+s=n) (f : Field)
    (a : (i+1)%(s+1)<s) (b : (j+1)%(s+1)<s) (r c : Nat) (hr : r ≤ 2) (hc : c ≤ 2) :
    tile s t f (i+r) (j+c) ≤
    window f n (t+(j+1)%(s+1)) (t+(i+1)%(s+1)) c r := by
  unfold tile
  split
  · rename_i v
    have x := adjacent_idx b v.1 hc
    have y := adjacent_idx a v.2 hr
    unfold window pad
    rw [ite_eq_right (by omega),
      show t+(j+1)%(s+1)+c-1=t+(j+c)%(s+1) by omega,
      show t+(i+1)%(s+1)+r-1=t+(i+r)%(s+1) by omega]
    exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem tile_plain (n s t : Nat) (hn : 2*t+s=n) (f : Field) (ok : legal n f) :
    Rigid.Plain (tile s t f) := by
  intro i j
  by_cases e : tile s t f (i+1) (j+1) = 0
  · exact .inl e
  right
  unfold tile at e
  split at e
  · rename_i a
    have u := ok (t+(j+1)%(s+1)) (t+(i+1)%(s+1)) (by omega) (by omega)
    have l (x : Nat) : span n x ≤ 3 := by unfold span; split <;> split <;> omega
    have v := Nat.mul_le_mul (l (t+(j+1)%(s+1))) (l (t+(i+1)%(s+1)))
    have z : around (window f n (t+(j+1)%(s+1)) (t+(i+1)%(s+1))) ≤ 4 := by omega
    let h := compare hn f a.2 a.1
    unfold around at z
    have := h 0 0 (by decide) (by decide)
    have := h 0 1 (by decide) (by decide)
    have := h 0 2 (by decide) (by decide)
    have := h 1 0 (by decide) (by decide)
    have := h 1 2 (by decide) (by decide)
    have := h 2 0 (by decide) (by decide)
    have := h 2 1 (by decide) (by decide)
    have := h 2 2 (by decide) (by decide)
    simp only [Nat.add_zero] at *
    omega
  · contradiction

private theorem tile_count (n s t : Nat) (hn : 2*t+s=n) (f : Field) :
    Rigid.total (s+1) (s+1) (tile s t f) = inner n f t := by
  have step (k : Nat) (a : Nat → Nat) : sum (k+1) a = sum k a + a k := by
    simp [sum,List.range_succ]
  have z (k : Nat) : sum k (fun _ => 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [step,ih]
  have eq (i : Nat) (hi : i < s) :
      sum (s+1) (tile s t f i) = sum s (fun j => f (t+j) (t+i)) := by
    rw [step,show tile s t f i s = 0 by simp [tile,Nat.mod_eq_of_lt (show s<s+1 by omega)]]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simp [tile,Nat.mod_eq_of_lt (show j<s+1 by omega),Nat.mod_eq_of_lt (show i<s+1 by omega),hj',hi]
  have ez : tile s t f s = fun _ => 0 := by
    funext j
    simp [tile,Nat.mod_eq_of_lt (show s<s+1 by omega)]
  unfold Rigid.total
  rw [step,ez,z,Nat.add_zero]
  change _ = sum (n-2*t) (fun y => sum (n-2*t) (fun x => f (t+x) (t+y)))
  rw [show n-2*t=s by omega]
  exact congrArg List.sum (List.map_congr_left fun i hi => eq i (List.mem_range.mp hi))

theorem inner_density (n s t : Nat) (hn : 2*t+s=n) (f : Field) (ok : legal n f) :
    5 * inner n f t ≤ 3*s^2+6*s+3 := by
  have bin := tile_bin n s t hn f ok
  have px : Rigid.PX (tile s t f) (s+1) := by intro i j; simp [tile]
  have py : Rigid.PY (tile s t f) (s+1) := by intro i j; simp [tile]
  have law := Rigid.law_of_plain bin (tile_plain n s t hn f ok) (by omega) (by omega) px py
  have h := Rigid.density_upper bin law px py
  rw [tile_count n s t hn f] at h
  have : 3*((s+1)*(s+1)) = 3*s^2+6*s+3 := by grind
  omega

theorem core_density (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    5*core n f ≤ 3*(coreSide n)^2+6*coreSide n+3 :=
  inner_density _ _ _ (by have := split_side n hn; omega) f ok

theorem graft_core (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (ub : ∀ v h, Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) ≤ (3*blocks n+2)*(2*n)) :
    5*total n f ≤ 5*(seams n f + arms (coreSide n) (blocks n) + amount n (extra n f p) + 84) +
      (3*(coreSide n)^2+6*coreSide n+3) := by
  have := partition n hn f ok
  have := core_density n hn f ok
  have := graft_actual n hn f ok p ub
  omega

theorem graft_no_fee (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (ub : ∀ v h, Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) ≤ (3*blocks n+2)*(2*n)) :
    excess n f ≤ amount n (extra n f p) := by
  have := graft_core n hn f ok p ub
  have hs : 20 ≤ coreSide n := by unfold coreSide; omega
  have v := Nat.mul_le_mul_left (coreSide n) hs
  rw [Nat.mul_comm,Nat.mul_comm (coreSide n),← Nat.pow_two] at v
  unfold excess
  omega

end GuardStrips.Arms
