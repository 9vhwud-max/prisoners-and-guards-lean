import GuardStrips.BandRepair

/-! Trace the stripe phase through the V5 central patches.
Only seed sides 30..39 have any straight arms outside the free centre.
The numerical check is deliberately separate from the induction. -/
namespace GuardStrips.Arms.Witness
open Rings Diagonal
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def shift (n : Nat) := if n%2 = 0 then 5 else 0

/-- The only unprescribed horizontal sites are in the phase-zero
corner boxes where the local repair is made on the outside layer. -/
def Far (cut : Bool) (n t x : Nat) : Prop :=
  cut = false ∨ 4 ≤ t ∨ (9 ≤ x ∧ (n%2=0 ∨ 9 ≤ n-1-x))

instance (cut n t x) : Decidable (Far cut n t x) := by unfold Far; infer_instance

/-- Horizontal coordinates read from the left on top and from the
right on the bottom. Vertical coordinates read downward on the right
and upward on the left. -/
def Agrees (f : Field) (cut : Bool) (n t x : Nat) : Prop :=
  f (n-1-t) x = stripe t (x+shift n) ∧
  f t (n-1-x) = stripe t (x+shift n) ∧
  (Far cut n t x →
     f x t = stripe t x ∧ f (n-1-x) (n-1-t) = stripe t x)

instance (f cut n t x) : Decidable (Agrees f cut n t x) := by
  unfold Agrees; infer_instance

def seedArms (n : Nat) : Bool :=
  (List.range 5).all fun t =>
    (List.range (n-2*t-10)).all fun i =>
      decide (Agrees (Diagonal.seed false n) false n t (t+5+i) ∧
              Agrees (Diagonal.seed true n) true n t (t+5+i))

private theorem seed_step (k : Nat)
    (prev : (List.range k).all (fun i => seedArms (30+i)) = true)
    (next : seedArms (30+k) = true) :
    (List.range (k+1)).all (fun i => seedArms (30+i)) = true := by
  rw [List.range_succ]
  simp [prev, next]

private theorem verified0 : (List.range 0).all (fun i => seedArms (30+i)) = true := rfl
private theorem verified1 : (List.range 1).all (fun i => seedArms (30+i)) = true :=
  seed_step 0 verified0 (by decide +kernel)
private theorem verified2 : (List.range 2).all (fun i => seedArms (30+i)) = true :=
  seed_step 1 verified1 (by decide +kernel)
private theorem verified3 : (List.range 3).all (fun i => seedArms (30+i)) = true :=
  seed_step 2 verified2 (by decide +kernel)
private theorem verified4 : (List.range 4).all (fun i => seedArms (30+i)) = true :=
  seed_step 3 verified3 (by decide +kernel)
private theorem verified5 : (List.range 5).all (fun i => seedArms (30+i)) = true :=
  seed_step 4 verified4 (by decide +kernel)
private theorem verified6 : (List.range 6).all (fun i => seedArms (30+i)) = true :=
  seed_step 5 verified5 (by decide +kernel)
private theorem verified7 : (List.range 7).all (fun i => seedArms (30+i)) = true :=
  seed_step 6 verified6 (by decide +kernel)
private theorem verified8 : (List.range 8).all (fun i => seedArms (30+i)) = true :=
  seed_step 7 verified7 (by decide +kernel)
private theorem verified9 : (List.range 9).all (fun i => seedArms (30+i)) = true :=
  seed_step 8 verified8 (by decide +kernel)
private theorem verified10 : (List.range 10).all (fun i => seedArms (30+i)) = true :=
  seed_step 9 verified9 (by decide +kernel)

theorem seed_arms {n t x : Nat} (cut : Bool) (hn : 30 ≤ n) (small : n < 40)
    (ht : t < 5) (hx : t+5 ≤ x) (hr : x+t+5 < n) :
    Agrees (Diagonal.seed cut n) cut n t x := by
  have h := verified10
  simp only [seedArms,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  specialize h (n-30) (by omega) t ht (x-(t+5)) (by omega)
  rw [Nat.add_sub_of_le hn,Nat.add_sub_of_le hx] at h
  cases cut
  · exact h.1
  · exact h.2

end GuardStrips.Arms.Witness
