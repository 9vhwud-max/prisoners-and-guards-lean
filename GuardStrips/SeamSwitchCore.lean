import GuardStrips.ArmWitness
import GuardStrips.ArmSubset

/-! Why the final corner blocks of the repaired construction are
compatible too. The one additional F layer touched by the stencil
is the outer layer of the bounded free square, verified here through
the seed table and the recursive embedding. The following E layer
only requires the nonnegative lower bound zero. -/
namespace GuardStrips.Arms
open Rings Band
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def full (n t x : Nat) (f : Field) :=
  f x t = 1 ∧ f x (n-1-t) = 1 ∧ f t x = 1 ∧ f (n-1-t) x = 1

private instance (n t x : Nat) (f : Field) : Decidable (full n t x f) := by
  unfold full; infer_instance

private theorem seed_full {n t x : Nat} {c : Bool} (hn : 20 ≤ n) (lt : n < 40)
    (hc : c=false ∨ 30 ≤ n) (ht : t=5*blocks n) (hx : t+5 ≤ x) (hr : x+t+5<n) :
    full n t x (Diagonal.seed c n) := by
  have cert : (List.range 20).all (fun k =>
      let s := 20+k
      let u := 5*blocks s
      (List.range (s-2*u-10)).all fun i =>
        decide (full s u (u+5+i) (Diagonal.seed false s) ∧
          (30 ≤ s → full s u (u+5+i) (Diagonal.seed true s)))) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at cert
  specialize cert (n-20) (by omega)
  rw [Nat.add_sub_of_le hn,← ht] at cert
  specialize cert (x-(t+5)) (by omega)
  rw [Nat.add_sub_of_le hx] at cert
  cases c
  · exact cert.1
  · exact cert.2 (by simp at hc; exact hc)

private theorem full_paint (n : Nat) {t x : Nat} {c : Bool} (hn : 20 ≤ n)
    (hc : c=false ∨ 30 ≤ n) (ht : t=5*blocks n) (hx : t+5 ≤ x) (hr : x+t+5<n) :
    full n t x (Diagonal.paint c n) := by
  induction n using Nat.strongRecOn generalizing t x c with
  | ind n ih =>
    by_cases small : n < 40
    · have h : Diagonal.paint c n = Diagonal.seed c n := by
        funext i j
        rw [Diagonal.paint,ite_eq_left small]
      rw [h]
      exact seed_full hn small hc ht hx hr
    have eq : t-10 = 5*blocks (n-20) := by unfold blocks at *; omega
    have ten : 10 ≤ t := by unfold blocks at ht; omega
    have w := ih (n-20) (by omega) (x:=x-10) (by omega) (.inl rfl) eq (by omega) (by omega)
    have inner {i j : Nat} (l : 10 ≤ i) (u : 10 ≤ j) (v : i+10<n) (r : j+10<n) :
        Diagonal.paint c n i j = Diagonal.paint false (n-20) (i-10) (j-10) := by
      rw [Diagonal.paint,ite_eq_right small,ite_eq_left (by unfold Diagonal.inside; omega)]
    unfold full at w ⊢
    rw [show n-20-1-(t-10)=n-1-t-10 by omega] at w
    rw [inner (i:=x) (j:=t) (by omega) (by omega) (by omega) (by omega),
      inner (i:=x) (j:=n-1-t) (by omega) (by omega) (by omega) (by omega),
      inner (i:=t) (j:=x) (by omega) (by omega) (by omega) (by omega),
      inner (i:=n-1-t) (j:=x) (by omega) (by omega) (by omega) (by omega)]
    exact w

theorem repaired_core_edge {n t x : Nat} (hn : 30 ≤ n) (ht : t=5*blocks n)
    (hx : t+5 ≤ x) (hr : x+t+5<n) (v h : Bool) :
    actual n (BandRepair.repaired n) v h t x = 1 := by
  have ten : 5 ≤ t := by unfold blocks at ht; omega
  have f {i j : Nat} (lo : 5≤j) (hi : j+5<n) :
      BandRepair.repaired n i j = Diagonal.paint true n i j := by
    rw [BandRepair.repaired,ite_eq_right (by omega),ite_eq_right (by omega),
       ite_eq_right (by omega),ite_eq_right (by omega),Corner.improved,ite_eq_right (by omega),
       ite_eq_right (by omega)]
  have vals := full_paint n (by omega) (.inr hn) ht hx hr (c:=true)
  unfold full at vals
  cases v <;> cases h <;> simp only [actual,Bool.false_eq_true,ite_true,ite_false] <;>
    rw [f (by omega) (by omega)] <;> omega

end GuardStrips.Arms
