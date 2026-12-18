import GuardStrips.BandFreeCert
import GuardStrips.BandFreeWindow

/-!
# The worst free-band overrun is at most thirteen

Even a failed block consists of words coming from a legal board. The
relaxation checks just the four internal centres of that block of five
layers (one centre layer per step); the sixth word is used for lookahead.
-/
namespace GuardStrips.Band
open Rings
namespace Free

attribute [local irreducible] run read initial result phi

theorem bound {a b c d e f : M}
    (h1 : allowed a b c) (h2 : allowed b c d)
    (h3 : allowed c d e) (h4 : allowed d e f) :
    phi a b + 2*mass a b c d e ≤ 66 := by
  have seed : Reaches (phi a b) (read initial a b) := by
    rw [initial,read_tab]
    exact ⟨_,_,rfl,Nat.le_refl _⟩
  have u := extend (extend (extend (extend seed h1) h2) h3) h4
  obtain ⟨z,v,eq,le⟩ := u
  have cert : finish (read result e f) e = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked e (List.mem_finRange e)) f (List.mem_finRange f)
  rw [result,eq] at cert
  simp only [finish,decide_eq_true_eq] at cert
  unfold mass
  omega

theorem step_bound {n j : Nat} {f : Field} (ok : legal n f)
    (hn : 2*j+30 ≤ n) (e s : Bool) : stepCost (trace n f e s) j ≤ 66 := by
  have w := one_layer ok hn e s
  exact bound (w 0 (by decide)) (w 1 (by decide)) (w 2 (by decide)) (w 3 (by decide))

theorem over_corner {n j k : Nat} {f : Field} (ok : legal n f)
    (hn : 2*j+10*k+20 ≤ n) (e s : Bool) :
    overTrace (trace n f e s) j k ≤ 13 * faults (trace n f e s) j k := by
  induction k generalizing j with
  | zero => simp [overTrace,faults]
  | succ k ih =>
    have next := ih (j:=j+5) (by omega)
    rw [overTrace,faults]
    split
    · rename_i h
      obtain ⟨p,_,fits⟩ := List.any_eq_true.mp h
      have := bellman (of_decide_eq_true fits)
      rw [stepCost,allowance,potential,potential,show j+5+1=j+6 by omega]
      omega
    · have := step_bound (j:=j) ok (by omega) e s
      rw [allowance]
      omega
end Free

/-- Strict improvement over the estimate on arbitrary (possibly illegal) words. -/
theorem over_legal (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    over n f ≤ 13 * breaks n f := by
  have room : 2*0+10*blocks n+20 ≤ n := by unfold blocks; omega
  have h := Free.over_corner ok room
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [over,breaks,four]
  omega

end GuardStrips.Band
