import GuardStrips.ArmLimit
import GuardStrips.WedgeLaw
import GuardStrips.WedgeCount
import GuardStrips.RigidCylinder

/-! Measure only the two four-site ends of each straight segment.
The far interior of every arm is unrestricted. -/
namespace GuardStrips.Arms
open Rings Band

theorem fringe_missing (n : Nat) (f : Field) (p : Plan) :
    Fringe n f (missing n f p) (common p) := by
  intro v h a t d _ _ _
  have hr : rim n t (axis n a (t+d)) := by
    cases a <;> simp [rim,axis] <;> omega
  simp only [missing,hr,ite_true,common,target]
  omega

theorem edge_breaks (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    breaks n f ≤ 2*amount n (missing n f p)+4 := by
  have := breaks_fringe hn ok (fringe_missing n f p)
  have := starts_le n (missing n f p)
  omega

theorem hybrid_bound (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (v h : Bool) : Rigid.total (5*blocks n+3) (2*n) (hybrid n f p v h) ≤
      (3*blocks n+2)*(2*n) := by
  have H := (Rigid.cylinder_bound (by omega : 2 ≤ 5*blocks n+3) (by omega : 3 ≤ 2*n)
    (hybrid_cylinder n hn f ok p v h)).1
  rw [show 3*(5*blocks n+3)+1 = 5*(3*blocks n+2) by omega, Nat.mul_assoc] at H
  omega

private theorem pair_sum {n : Nat} {a b c : Values} (v h : Bool) (t : Nat)
    (H : ∀ x, t+5 ≤ x → x+t+5<n → a v h t x + b v h t x ≤ c v h t x) :
    line n a v h t + line n b v h t ≤ line n c v h t := by
  have aux (l : List Nat) (hl : ∀ i ∈ l, i < n-2*t-10) :
      (l.map fun i => a v h t (t+5+i)).sum + (l.map fun i => b v h t (t+5+i)).sum ≤
      (l.map fun i => c v h t (t+5+i)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi := hl i (by simp)
      have := H (t+5+i) (by omega) (by omega)
      have := ih (by intro k hk; exact hl k (by simp [hk]))
      simp only [List.map_cons,List.sum_cons]
      omega
  exact aux _ (fun _ hi => List.mem_range.mp hi)

theorem amount_pair {n : Nat} {a b c : Values}
    (H : ∀ v h t x, zone n t x → a v h t x + b v h t x ≤ c v h t x) :
    amount n a + amount n b ≤ amount n c := by
  have step (t : Nat) (ht : t < 5*blocks n) :
      layer n a t + layer n b t ≤ layer n c t := by
    have l (v h : Bool) := pair_sum (n:=n) (a:=a) (b:=b) (c:=c) v h t
      (fun i hi hj => H v h t i ⟨ht,hi,hj⟩)
    have := l false false
    have := l false true
    have := l true false
    have := l true true
    unfold layer
    omega
  have aux (j k : Nat) (hk : j+5*k ≤ 5*blocks n) :
      fold n a j k + fold n b j k ≤ fold n c j k := by
    induction k generalizing j with
    | zero => simp [fold]
    | succ k ih =>
      have := ih (j+5) (by omega)
      have := step j (by omega)
      have := step (j+1) (by omega)
      have := step (j+2) (by omega)
      have := step (j+3) (by omega)
      have := step (j+4) (by omega)
      simp only [fold,block]
      omega
  exact aux 0 _ (by simp)

theorem edge_le (n : Nat) (f : Field) (ok : legal n f) (p : Plan) :
    edgeDistance n f p ≤ distance n f p := by
  unfold edgeDistance distance
  apply amount_pair
  intro v h t x z
  obtain ⟨_,_,_⟩ := z
  have := actual_bin ok v h t x (by omega) (by omega)
  have := (target_cylinder p v h 0 n).bin t x
  unfold extra missing diff
  split <;> split <;> omega

theorem edge_includes : Includes edgeDistance := by
  intro n f p _ ok E
  have := edge_le n f ok p
  omega

end GuardStrips.Arms
