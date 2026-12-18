import GuardStrips.ArmEnds

/-!
# A geometric charge for failed corner tests

A vacant template site can affect only the test of its own five-layer
block and, on the first layer only, its predecessor. The last block of
each corner can look into the unconstrained core, so at most four tests
are exempt. Only vacancies in the narrow fringes need to be charged.
-/
namespace GuardStrips.Arms
open Rings Band

variable {n j k : Nat} {f : Field} {g : Values} {r : EndPlan} {e s : Bool}

def startFold (n : Nat) (g : Values) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => layer n g j + startFold n g (j+5) k

/-- Total exception weight on the first layers (F) of all blocks. -/
def starts (n : Nat) (g : Values) := startFold n g 0 (blocks n)

private theorem start_fold_le (n : Nat) (g : Values) (j k : Nat) :
    startFold n g j k ≤ fold n g j k := by
  induction k generalizing j with
  | zero => simp [startFold,fold]
  | succ k ih =>
    have := ih (j+5)
    rw [startFold,fold,block]
    omega

theorem starts_le (n : Nat) (g : Values) : starts n g ≤ amount n g :=
  start_fold_le n g 0 (blocks n)

/-- By indexing this auxiliary sum by a function of depth, we can
apply it to individual corners or to the sum over all four corners. -/
private def weight (w : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*w j+w (j+1)+w (j+2)+w (j+3)+w (j+4)+weight w (j+5) k

private theorem weight_four (a b c d : Nat → Nat) (j k : Nat) :
    weight a j k + weight b j k + weight c j k + weight d j k =
    weight (fun t => a t + b t + c t + d t) j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have := ih (j+5)
    simp only [weight]
    omega

private theorem weight_mono {w : Nat → Nat} (hn : 2*j+10*k+20 ≤ n)
    (h : ∀ t, 2*t+20 ≤ n → w t ≤ layer n g t) :
    weight w j k ≤ fold n g j k + startFold n g j k := by
  induction k generalizing j with
  | zero => simp [weight,fold,startFold]
  | succ k ih =>
    have := ih (j:=j+5) (by omega)
    have := h j (by omega)
    have := h (j+1) (by omega)
    have := h (j+2) (by omega)
    have := h (j+3) (by omega)
    have := h (j+4) (by omega)
    rw [weight,fold,startFold,block]
    omega

private theorem one_corner (ok : legal n f) (fr : Fringe n f g r)
    (hn : 2*j+10*k+20 ≤ n) (hj : j%5=0) (hk : 1 ≤ k) :
    faults (trace n f e s) j k + fringeWeight n g e s j ≤
    weight (fringeWeight n g e s) j k + 1 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [faults,weight]
    by_cases empty : k=0
    · subst k
      simp only [faults, weight]
      split <;> omega
    have next := ih (j:=j+5) (by omega) (by omega) (by omega)
    split
    · omega
    · rename_i failed
      have hit : 1 ≤ fringeWeight n g e s j + fringeWeight n g e s (j+1) +
          fringeWeight n g e s (j+2) + fringeWeight n g e s (j+3) +
          fringeWeight n g e s (j+4) + fringeWeight n g e s (j+5) := by
        apply Classical.byContradiction
        intro none
        apply failed
        apply quiet_block ok fr (by omega) hj
        intro t lo hi
        rcases (show t=j ∨ t=j+1 ∨ t=j+2 ∨ t=j+3 ∨ t=j+4 ∨ t=j+5 by omega)
          with h|h|h|h|h|h <;> subst t <;> omega
      omega

/-- Fringe phases are independent, and *only* vacancies must be paid for.
Only the first layer of a five-layer block is charged twice. -/
theorem breaks_fringe (hn : 20 ≤ n) (ok : legal n f) (fr : Fringe n f g r) :
    breaks n f ≤ amount n g + starts n g + 4 := by
  by_cases empty : blocks n = 0
  · simp [breaks,four,empty,faults]
  have room : 2*0+10*blocks n+20 ≤ n := by unfold blocks; omega
  have bound (e s : Bool) := one_corner (e:=e) (s:=s) ok fr room (by omega) (by omega)
  have := bound false false
  have := bound true false
  have := bound false true
  have := bound true true
  have eq := weight_four (fringeWeight n g false false) (fringeWeight n g true false)
    (fringeWeight n g false true) (fringeWeight n g true true) 0 (blocks n)
  have upper := weight_mono (g:=g) (w:=fun t =>
    fringeWeight n g false false t + fringeWeight n g true false t +
    fringeWeight n g false true t + fringeWeight n g true true t) room
    (fun _ ht => disjoint_fringe ht)
  simp only [breaks,four,amount,starts]
  omega

def common (p : Plan) : EndPlan := fun v h _ => p v h

theorem fringe_of_diff (n : Nat) (f : Field) (p : Plan) : Fringe n f (diff n f p) (common p) := by
  intro v h a t d _ _ _
  dsimp only [diff,common,target]
  have aux (x y : Nat) : (if x=y then 0 else 1) = 0 → y ≤ x := by
    by_cases b : x=y <;> simp [b]
  exact aux _ _

theorem breaks_le (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    breaks n f ≤ 2 * distance n f p + 4 := by
  have := breaks_fringe hn ok (fringe_of_diff n f p)
  have := starts_le n (diff n f p)
  unfold distance
  omega

end GuardStrips.Arms
