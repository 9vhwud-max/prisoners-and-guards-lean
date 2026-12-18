import GuardStrips.FluxCert
import GuardStrips.FluxWindow

/-!
# Mixed Bellman bound

The potential is the same for ordinary and free steps. We may therefore
alternate the two transitions without paying for the number of runs.
For arbitrary actual boards this bounds the signed V6 residual rather
than the positive part alone. See FluxSharp for asymptotic sharpness.
-/
namespace GuardStrips.Band.Flux
open Rings

attribute [local irreducible] psi beginLayer fixed free run Free.run read
set_option maxRecDepth 3000

theorem psi_le (a b : M) : psi a b ≤ 6 := by
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bounded a
    (List.mem_finRange a)) b (List.mem_finRange b))

private theorem checked_phase (p : Phase) : check (fixed p) 53 = true := by
  have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases cases4 p with rfl|rfl|rfl|rfl
  · exact fixed0
  · exact fixed1
  · exact fixed2
  · exact fixed3

private theorem seed (a b : M) : Reaches (psi a b) (read beginLayer a b) := by
  rw [beginLayer,read_tab]
  exact ⟨_,_,rfl,Nat.le_refl _⟩

private theorem finish {a b : M} {u : Layer 9} {s budget : Nat}
    (cert : check u budget = true) (h : Reaches s (read u a b)) :
    s ≤ budget + psi a b := by
  have v : fits (read u a b) (budget + psi a b) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp cert a (List.mem_finRange a)) b (List.mem_finRange b)
  obtain ⟨z,w,eq,le⟩ := h
  rw [eq] at v
  simp only [fits,decide_eq_true_eq] at v
  exact Nat.le_trans le v

theorem compatible {p : Phase} {a b c d e f g : M} (h : Fits p a b c d e f g) :
    psi a b + 2*mass a b c d e ≤ 53 + psi f g := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have t := Band.extend (Band.extend (Band.extend (Band.extend
    (Band.extend (seed a b) h1) h2) h3) h4) h5
  have c := checked_phase p
  unfold fixed at c
  have := finish c t
  unfold mass
  omega

theorem relaxed {a b c d e f g : M}
    (h1 : Free.allowed a b c) (h2 : Free.allowed b c d) (h3 : Free.allowed c d e)
    (h4 : Free.allowed d e f) (h5 : Free.allowed e f g) :
    psi a b + 2*mass a b c d e ≤ 60 + psi f g := by
  have t := Free.extend (Free.extend (Free.extend (Free.extend
    (Free.extend (seed a b) h1) h2) h3) h4) h5
  have c := free_check
  unfold free at c
  have := finish c t
  unfold mass
  omega

theorem track {n j k : Nat} {f : Field} (ok : legal n f) (hn : 2*j+10*k+20 ≤ n) (e s : Bool) :
    let u := trace n f e s
    psi (u j) (u (j+1)) + 2*tally u j k ≤
      53*k + 7*faults u j k + psi (u (j+5*k)) (u (j+5*k+1)) := by
  induction k generalizing j with
  | zero => simp [tally,faults]
  | succ k ih =>
    have next := ih (j:=j+5) (by omega)
    dsimp only at next ⊢
    rw [show j+5+1=j+6 by omega,show j+5+5*k=j+5*(k+1) by omega] at next
    rw [tally,faults]
    split
    · rename_i h
      obtain ⟨p,_,fit⟩ := List.any_eq_true.mp h
      have := compatible (of_decide_eq_true fit)
      omega
    · have w := Free.one_layer (j:=j) ok (by omega) e s
      have := relaxed (w 0 (by decide)) (w 1 (by decide)) (w 2 (by decide))
        (w 3 (by decide)) (fifth_layer (j:=j) ok (by omega) e s)
      simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at this
      omega

theorem corner {n j k : Nat} {f : Field} (ok : legal n f) (hn : 2*j+10*k+20 ≤ n) (e s : Bool) :
    2*tally (trace n f e s) j k ≤ 53*k + 7*faults (trace n f e s) j k + 6 := by
  have := track ok hn e s
  have := psi_le (trace n f e s (j+5*k)) (trace n f e s (j+5*k+1))
  dsimp only at *
  omega

theorem charge (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    2*seams n f ≤ 212*blocks n + 24 + 7*breaks n f := by
  have h := corner (j:=0) (k:=blocks n) ok (by unfold blocks; omega)
  have := h true true
  have := h true false
  have := h false true
  have := h false false
  simp only [seams,breaks,four]
  omega

/-- The positive overruns may be large. It is their net of all savings
which satisfies a coefficient-seven estimate, uniformly over legal boards. -/
theorem net (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) :
    over n f ≤ under n f + 44 + 7*breaks n f := by
  have := charge n hn f ok
  have := seam_balance n f
  have := boundary_le n f 0
  omega

end GuardStrips.Band.Flux
