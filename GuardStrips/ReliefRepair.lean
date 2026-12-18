import GuardStrips.ReliefTally

/-! # Starting from all three regional assignments

Resolve every initial tie in favour of the least numbered region, then
augment until no escaped hole remains. The finite process and the exact
criterion are valid both for physical and active conflict edges. A
canonical counterexample would have a much stronger property: from
every choice of missing root, *any* assignment of the rest reaches
every request by alternating steps.
-/
namespace GuardStrips.Hall.Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop}
variable {P Q : α → Prop} {F G : α → β} {r : α}

theorem Runs.final_route (h : Runs xs ys R P F Q G) : Route xs ys R Q G := by
  induction h with
  | nil m => exact m
  | step _ _ _ _ _ _ ih => exact ih

/-- An unsuccessful insertion creates a *unique* circuit. -/
theorem unique (hx : xs.Nodup) (hy : ys.Nodup) (m : Route xs ys R P F)
    (hr : r ∈ xs) (np : ¬P r) (stop : ¬Escape xs ys R P F r)
    (c : Circuit xs ys R Q) (sub : ∀ x ∈ xs, Q x → add P r x)
    (z : α) (hz : z ∈ xs) : Q z ↔ Reach xs R P F r z := by
  have qr : Q r := by
    apply Classical.byContradiction
    intro no
    have b := m.cut (Q:=Q) hx (fun i h q => (sub i h q).resolve_right
      (fun e => no (e ▸ q)))
    rw [c.balance] at b
    omega
  have back : ∀ x ∈ xs, Q x ∧ x≠r → P x :=
    fun x h q => (sub x h q.1).resolve_right q.2
  have a : Route xs ys R (fun x => Q x ∧ x≠r) F :=
    ⟨fun i h q => m.pay i h (back i h q),
     fun i h q j k t => m.inj i h (back i h q) j k (back j k t)⟩
  have mono {x} (w : Reach xs R (fun x => Q x ∧ x≠r) F r x) :
      Reach xs R P F r x := by
    induction w with
    | root => exact .root
    | next _ e p b ih => exact .next ih e (back _ e p) b
  have incl : ∀ x ∈ xs, Q x → Reach xs R P F r x :=
    fun x h q => mono (all_reached hy c hr qr a _ h q)
  refine ⟨incl _ hz,?_⟩
  intro w
  apply Classical.byContradiction
  intro no
  have b := (fundamental hx hy m hr np stop).below Q incl ⟨z,hz,w,no⟩
  rw [c.balance] at b
  omega

end GuardStrips.Hall.Relief

namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut
variable {n : Nat} {f : Field} {R : Point → Point → Prop}
variable {G : Point → Point}
set_option maxHeartbeats 1200000

def seed (n : Nat) (f : Field) (G : Point → Point) :=
  Keep (requests n f) (fun _ => False) G G (sector n)

theorem Plan.initial (a : Plan n f G) (g : Graph n f R) :
    Route (requests n f) (minus n f) R (seed n f G) G :=
  retain ⟨fun _ _ h => False.elim h,fun _ _ h => False.elim h⟩ (a.palette g)

theorem dropped {r : Point}
    (u : ¬seed n f G r) :
    ∃ w ∈ requests n f, G w=G r ∧ sector n w < sector n r := by
  obtain ⟨w,mw,e,d⟩ := lower u
  simp only [rank,priority,false_and,exists_false,and_false,ite_false] at d
  exact ⟨w,mw,e,by omega⟩

/-- A finite sequence that never loses a previously paid request and
ends with exactly the minimum possible number of failures. No request
without a lower-colour competitor can be one of those failures. -/
theorem repair (g : Graph n f R) (a : Plan n f G) :
    ∃ P F, Runs (requests n f) (minus n f) R (seed n f G) G P F ∧
      Terminal (requests n f) (minus n f) R P F ∧
      defect (requests n f) (minus n f) R = count (requests n f) (fun r => ¬P r) ∧
      ∀ r ∈ requests n f, ¬P r → ∃ w ∈ requests n f, G w=G r ∧ sector n w < sector n r := by
  obtain ⟨P,F,k,t⟩ := complete (a.initial g)
  exact ⟨P,F,k,t,t.exact_loss (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _),
    fun _ _ np => dropped (fun p => np (k.keeps _ p))⟩

/-- It is not enough to check escape only at the starting assignment.
This tests every reachable prefix of the finite process. -/
theorem dynamic_iff (g : Graph n f R) (a : Plan n f G) :
    Condition (requests n f) (minus n f) R 0 ↔
      ∀ P F, Runs (requests n f) (minus n f) R (seed n f G) G P F →
        ∀ r ∈ requests n f, ¬P r → Escape (requests n f) (minus n f) R P F r := by
  have hx : (requests n f).Nodup := select_nodup (extras_nodup _ _ _) _
  have hy : (minus n f).Nodup := holes_nodup _ _ _
  constructor
  · intro h P F run r hr np
    apply Classical.byContradiction
    intro no
    exact (fundamental hx hy run.final_route hr np no).witness h
  · intro h
    obtain ⟨P,F,k,t⟩ := complete (a.initial g)
    exact (t.hall_iff hx hy).mpr (fun x hx =>
      Classical.byContradiction (fun np => t.stuck x hx np (h P F k x hx np)))

/-- Canonical failure: every vertex can be omitted, and every such
assignment makes the entire board reachable from the omission. -/
theorem canonical (c : Canonical n f) (g : Graph n f R)
    (r : Point) (mr : r ∈ requests n f) :
    let P := fun x => True ∧ x≠r
    (∃ F, Route (requests n f) (minus n f) R P F) ∧
    (∀ F, Route (requests n f) (minus n f) R P F →
      ∀ x ∈ requests n f, Reach (requests n f) R P F r x) := by
  have h := c.circuit g.low
  have hy : (minus n f).Nodup := holes_nodup _ _ _
  refine ⟨start h.nodup hy (h.proper _ (fun _ _ _ => trivial)
    ⟨r,mr,trivial,fun v => v.2 rfl⟩),?_⟩
  exact fun _ m x mx => all_reached hy h mr trivial m x mx trivial

/-- One possibly contested hole away from offset five. A *single*
initial alternating search is then decisive. At offset five the
three-colour possibility cannot be discarded by this argument. -/
theorem lone (g : Graph n f R) (a : Plan n f G) (q : Point)
    (only : ∀ y, collision n f G y → y=q) (offset : delta n q≠5) :
    Condition (requests n f) (minus n f) R 0 ↔
      ∀ r ∈ requests n f, ¬seed n f G r →
        Escape (requests n f) (minus n f) R (seed n f G) G r := by
  have m := a.initial g
  have hx : (requests n f).Nodup := select_nodup (extras_nodup _ _ _) _
  have tied (r : Point) (mr : r ∈ requests n f) (u : ¬seed n f G r) : G r=q := by
    obtain ⟨z,mz,b,h⟩ := dropped u
    exact only _ ⟨z,mz,r,mr,b,rfl,Nat.ne_of_lt h⟩
  have same (r : Point) (mr : r ∈ requests n f) (u : ¬seed n f G r)
      (s : Point) (ms : s ∈ requests n f) (v : ¬seed n f G s) : s=r := by
    apply Classical.byContradiction
    intro d
    have eq := (tied s ms v).trans (tied r mr u).symm
    obtain ⟨ij,w,mw,ew,ki,kj⟩ := three a.maps ms v mr u d eq
    have i := a.range _ ms
    have j := a.range _ mr
    have k := a.range _ mw
    rw [←eq] at j
    rw [ew] at k
    exact offset ((tied s ms v) ▸ triple i j k ij ki kj)
  constructor
  · exact fun h => (dynamic_iff g a).mp h _ _ (.nil m)
  · intro go
    by_cases h : ∃ r ∈ requests n f, ¬seed n f G r
    · obtain ⟨r,mr,u⟩ := h
      obtain ⟨B,b,_⟩ := augment m (go r mr u)
      intro Q
      rw [Nat.add_zero]
      apply b.cut hx
      intro s ms _
      by_cases v : seed n f G s
      · exact .inl v
      exact .inr (same r mr u s ms v)
    · intro Q
      rw [Nat.add_zero]
      exact m.cut hx (fun r mr _ => Classical.byContradiction (fun v => h ⟨r,mr,v⟩))

end GuardStrips.SquareHall.PathCharge
