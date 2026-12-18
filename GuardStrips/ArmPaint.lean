import GuardStrips.ArmFrame
import GuardStrips.ArmModel

/-! Recursive propagation of the arms up to the free square.
A jump by ten layers removes twenty from the side, preserving both the
five-layer phase and the parity of the coordinate along each arm. -/
namespace GuardStrips.Arms.Witness
open Rings.Diagonal Band
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem painted (n : Nat) (cut : Bool) {t x : Nat} (ht : t < 5*blocks n)
    (hx : t+5 ≤ x) (hr : x+t+5 < n) :
    Agrees (paint cut n) cut n t x := by
  induction n using Nat.strongRecOn generalizing cut t x with
  | ind n ih =>
    unfold blocks at ht
    by_cases small : n < 40
    · have h := seed_arms cut (by omega) small (by omega : t < 5) hx hr
      have eq : paint cut n = seed cut n := by
        funext i j
        rw [paint,ite_eq_left small]
      rw [eq]
      exact h
    by_cases sh : t < 10
    · exact outer cut (by omega) sh hx hr
    have h := ih (n-20) (by omega) false (t := t-10) (x := x-10)
      (by unfold blocks; omega) (by omega) (by omega)
    have inner {i j : Nat} (l : 10 ≤ i) (u : 10 ≤ j) (v : i+10<n) (w : j+10<n) :
        paint cut n i j = paint false (n-20) (i-10) (j-10) := by
      rw [paint,ite_eq_right small,ite_eq_left (by unfold inside; omega)]
    have b : stripe (t-10) (x-10+shift (n-20)) = stripe t (x+shift n) := by
      apply stripe_eq (by omega)
      unfold shift
      rw [show (n-20)%2=n%2 by omega]
      omega
    have a : stripe (t-10) (x-10) = stripe t x := stripe_eq (by omega) (by omega)
    unfold Agrees at h ⊢
    rw [b,a,show n-20-1-(t-10)=n-1-t-10 by omega,
        show n-20-1-(x-10)=n-1-x-10 by omega] at h
    have sides := h.2.2 (.inl rfl)
    simp only [inner (i := n-1-t) (j := x) (by omega) (by omega) (by omega) (by omega),
      inner (i := t) (j := n-1-x) (by omega) (by omega) (by omega) (by omega),
      inner (i := x) (j := t) (by omega) (by omega) (by omega) (by omega),
      inner (i := n-1-x) (j := n-1-t) (by omega) (by omega) (by omega) (by omega)]
    exact ⟨h.1,h.2.1,fun _ => sides⟩

end GuardStrips.Arms.Witness
