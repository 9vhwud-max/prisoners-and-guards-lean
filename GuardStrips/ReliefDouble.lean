import GuardStrips.ReliefPins

/-! # A compulsory centre request at each doubly billed hole

Its offset and phase are in a three-entry table. Different such holes
need different requests, because the comparison plan is fixed.
-/
namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut Normal
variable {n : Nat} {f : Field} {p q : Point} {R : Point → Point → Prop}
variable {P : Point → Prop} {F G L : Point → Point}
set_option maxHeartbeats 1400000

def pin (n : Nat) (p : Point) :=
  (delta n p=3 ∧ phase n p=1) ∨
    ((delta n p=2 ∨ delta n p=3) ∧ phase n p=4)

theorem pin_exception (m : p ∈ requests n f) (a : pin n p) : Bridge.marked n p := by
  obtain ⟨l,r⟩ := mem_select.mp m
  apply (exception_iff l r).mp
  intro c
  have h := c.2
  unfold routed leftRule at h
  unfold pin at a
  omega

private theorem zeros (x y : Nat) (k : Nat) (t : Fin 10) (ph : t.val=0 ∨ t.val=3)
    (a : 13+t.val+10*k ≤ x) (b : y≤12+t.val+10*k) (d : x≤y+3)
    (z : template x y=0) : y=11+t.val+10*k := by
  have check : ∀ t : Fin 10, (t.val=0 ∨ t.val=3) →
      template (13+t.val) (10+t.val)=1 ∧ template (13+t.val) (12+t.val)=1 ∧
      template (14+t.val) (12+t.val)=1 ∧ template (15+t.val) (12+t.val)=1 := by decide +kernel
  obtain ⟨u,v,w,h⟩ := check t ph
  by_cases e : y=10+t.val+10*k
  · rw [show x=13+t.val+10*k by omega,e,template_period,u] at z; contradiction
  by_cases e' : y=12+t.val+10*k
  · rcases (show x=13+t.val+10*k ∨ x=14+t.val+10*k ∨ x=15+t.val+10*k by omega) with g|g|g
    · rw [g,e',template_period,v] at z; contradiction
    · rw [g,e',template_period,w] at z; contradiction
    · rw [g,e',template_period,h] at z; contradiction
  omega

theorem pin_of_centre (mp : p ∈ requests n f) (mq : q ∈ minus n f)
    (h : Active n f p q) (a : sector n p=1) (b : delta n q=5)
    (ph : phase n q=0 ∨ phase n q=3) : pin n p := by
  have c := active_close h
  obtain ⟨w,full,i,j,e,_⟩ := h
  obtain ⟨m,r⟩ := mem_select.mp mp
  have cp : p ∈ cells n := change_mem (List.mem_append.mpr (.inl m))
  have cq : q ∈ cells n := change_mem (List.mem_append.mpr (.inr mq))
  have cw := full.1
  have u := pack_close cp r cq c
  have v := delta_eq cp
  have z := delta_eq cq
  have s := color n p
  have depth := (pack_NW cq).2.1
  let t := (⟨phase n q,by unfold phase;omega⟩ : Fin 10)
  let k := (pack n q).2/10-1
  have time : (pack n q).2=10+t.val+10*k := by simp only [t,k,phase];omega
  unfold close at u
  have row : (pack n p).2=11+t.val+10*k :=
    zeros _ _ k t ph (by omega) (by omega) (by omega) (phase_zero m r)
  have eq : phase n p=t.val+1 := by
    rw [phase]
    have : t.val=0 ∨ t.val=3 := ph
    omega
  rcases (show t.val=0 ∨ t.val=3 from ph) with lo|hi
  · by_cases d : delta n p=3
    · exact .inl ⟨d,by omega⟩
    have j' : close p w := by unfold close;unfold sees at i;omega
    have l := packed_sees cw cp i (same_offset r j')
    have l' := packed_sees cw cq j ((same_offset r j').trans (same_offset r c).symm)
    unfold sees at l l'
    have ne : w≠p := by intro h;subst w;omega
    have on : template (pack n w).1 (pack n w).2=1 :=
      (packed_value cw (safe_of_near r j')).trans (e.resolve_right ne)
    rcases (show (pack n w).2=10+10*k ∨ (pack n w).2=11+10*k by omega) with h|h
    · have bad : template 14 10=1 := read_bit (k:=k) on (by omega)
      exact False.elim ((by decide +kernel : ¬template 14 10=1) bad)
    · have bad : template 14 11=1 := read_bit (k:=k) on (by omega)
      exact False.elim ((by decide +kernel : ¬template 14 11=1) bad)
  exact .inr ⟨by omega,by omega⟩

theorem Allocation.double_pin (h : Allocation n f R P F G L) (a : Plan n f G)
    {r q : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (d : r≠q) (e : G (L r) = G (L q)) :
    ∃ z ∈ requests n f, G z=G (L r) ∧ pin n z ∧ Bridge.marked n z := by
  obtain ⟨x,b⟩ := h.users a mr u mq v d e
  obtain ⟨z,mz,eq,j⟩ := b 1 (by decide)
  obtain ⟨my,t⟩ := a.maps.pay _ mz
  rw [eq] at my t
  have ph := (h.double_phase a mr u mq v d e).2.1
  have p := pin_of_centre mz my t j x ph
  exact ⟨z,mz,eq,p,pin_exception mz p⟩

end GuardStrips.SquareHall.PathCharge
