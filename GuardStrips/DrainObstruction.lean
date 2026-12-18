import GuardStrips.DrainBoard
import GuardStrips.DrainCircuit
import GuardStrips.RigidCutSmall

/-! # A necessary fixed-point obstruction on the actual square

The universal assertion uses full active edges. The smaller graph
in this file gives only sufficient tests. In particular we never
extract a counterexample from failure of a range-restricted matching. -/
namespace GuardStrips.SquareHall.DrainBoard
open Hall Hall.Drain Rings Wing Bridge RigidCut
variable {n : Nat} {f : Field} {q : Point}
set_option maxHeartbeats 1200000

noncomputable abbrev sharedSet (n : Nat) (f : Field) :=
  common (requests n f) (minus n f) (Active n f) (Hearth.mid n) (belt n) (outer n)

structure Frozen (n : Nat) (f : Field) : Prop where
  canonical : Canonical n f
  many : 5 ≤ (requests n f).length ∧ 4 ≤ (minus n f).length
  nonempty : 0 < count (minus n f) (sharedSet n f)
  exact_load : load n f (Active n f) (sharedSet n f) = count (minus n f) (sharedSet n f) + 1
  survives : ∀ k, alive n f (Active n f) (k+1) = sharedSet n f
  least : ∀ S, count (minus n f) S < load n f (Active n f) S →
    ∀ y, sharedSet n f y → S y

theorem canonical_frozen (c : Canonical n f) : Frozen n f := by
  have u := c.active_circuit
  obtain ⟨e,_,k⟩ := entire (apart n) (holes_nodup _ _ _) u
  have v := deficient_size c.large c.ok (Q:=fun _ => True) (by have := u.balance;omega)
  have l := count_le (minus n f) (near (requests n f) (Active n f) (fun _ => True))
  rw [count_true] at v
  refine ⟨c,⟨v.2,by omega⟩,?_,e,k,fun _ => indispensable (apart n) u⟩
  obtain ⟨a,b,d⟩ := separate c.large c.ok (R:=Active n f) (fun _ _ a => a.1)
  have a1 := zero_loss a (sharedSet n f)
  have b1 := zero_loss b (sharedSet n f)
  have d1 := zero_loss d (sharedSet n f)
  have ne (i j k m : Nat) (a : i ≤ m) (b : j ≤ m) (c : k ≤ m) (d : i+j+k=m+1) : 0<m := by omega
  exact ne _ _ _ _ a1 b1 d1 e

theorem obstruction_iff : ¬RegularHall ↔ ∃ n f, Frozen n f := by
  rw [canonical_iff]
  exact ⟨fun ⟨n,f,c⟩ => ⟨n,f,canonical_frozen c⟩,fun ⟨n,f,c⟩ => ⟨n,f,c.canonical⟩⟩

/-- At every noninitial round, contested holes in the smaller graph
omit signed offset 1. The ranges are for holes, not for requests. -/
theorem ranges (k : Nat) (u : alive n f (trimmed n f) (k+1) q) :
    (-4 ≤ delta n q ∧ delta n q ≤ 0) ∨ (2 ≤ delta n q ∧ delta n q ≤ 10) := by
  have a {p} (h : Hearth.mid n p) (r : trimmed n f p q) := r.2.1 h
  have b {p} (h : belt n p) (r : trimmed n f p q) : 2 ≤ delta n q ∧ delta n q ≤ 10 := by
    have l := r.2.2 h
    have g := delta_step (n:=n) (active_close r.1)
    have t := abs_gap n q
    unfold belt at h
    unfold Ledge.flank at l
    split at t <;> omega
  rcases u.2 with ⟨_,l⟩|⟨x,z⟩|⟨l,_⟩
  · obtain ⟨p,m,r⟩ := pivot_incident l
    exact .inr (b (mem_select.mp m).2 r)
  · obtain ⟨p,m,r⟩ := pivot_incident x
    obtain ⟨v,o,t⟩ := pivot_incident z
    have h := a (mem_select.mp m).2 r
    have s := (mem_select.mp o).2
    have g := delta_step (n:=n) (active_close t.1)
    unfold Hearth.flank at h
    unfold outer at s
    omega
  obtain ⟨p,m,r⟩ := pivot_incident l
  exact .inr (b (mem_select.mp m).2 r)

/-- Arbitrarily many central additions and arbitrarily many remote
ones are compatible. Other alterations on the board are unrestricted. -/
theorem dispersed (hn : 20≤n) (ok : legal n f)
    (h : ∀ p ∈ requests n f, delta n p ≤ -9 ∨ Hearth.mid n p ∨ 10 ≤ delta n p) :
    Condition (requests n f) (minus n f) (trimmed n f) 0 := by
  apply empty hn ok (fun _ _ e => e) 1
  intro q e
  have none : ¬pivot (select (requests n f) (belt n)) (minus n f)
      (trimmed n f) (alive n f (trimmed n f) 0) q := by
    intro y
    obtain ⟨p,m,_⟩ := pivot_incident y
    obtain ⟨a,b⟩ := mem_select.mp m
    have r := h p a
    unfold belt at b
    unfold Hearth.mid at r
    omega
  rcases e.2 with ⟨_,l⟩|⟨x,z⟩|⟨l,_⟩
  · exact none l
  · obtain ⟨p,m,r⟩ := pivot_incident x
    obtain ⟨v,o,t⟩ := pivot_incident z
    have a := r.2.1 (mem_select.mp m).2
    obtain ⟨u,s⟩ := mem_select.mp o
    have c := h v u
    have g := delta_step (n:=n) (active_close t.1)
    unfold Hearth.flank at a
    unfold Hearth.mid at c
    unfold outer at s
    omega
  exact none l

end GuardStrips.SquareHall.DrainBoard
