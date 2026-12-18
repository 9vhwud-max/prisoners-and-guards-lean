import GuardStrips.ReliefRegion

/-! # Locating the remaining conflicts after alternating repair

All comparisons use active edges. The terminal matching can be taken on
the original conflict graph, the active graph, or any graph between them.
In the first case it has exactly the V9 regular deficiency.
-/
namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut
variable {n : Nat} {f : Field} {R : Point → Point → Prop}
variable {P : Point → Prop} {F G L : Point → Point}
set_option maxHeartbeats 1200000

structure Graph (n : Nat) (f : Field) (R : Point → Point → Prop) : Prop where
  low : ∀ p q, Active n f p q → R p q
  high : ∀ p q, R p q → close p q

theorem distance (n : Nat) (f : Field) : Graph n f close :=
  ⟨fun _ _ h => active_close h,fun _ _ h => h⟩

theorem pruned (n : Nat) (f : Field) : Graph n f (Active n f) :=
  ⟨fun _ _ h => h,fun _ _ h => active_close h⟩

theorem Plan.palette (a : Plan n f G) (g : Graph n f R) :
    Palette (requests n f) (minus n f) R (sector n) G :=
  ⟨fun _ h => ⟨(a.maps.pay _ h).1,g.low _ _ (a.maps.pay _ h).2⟩,a.maps.inj⟩

theorem triple {i j k : Nat} {d : Int} (a : band i d) (b : band j d) (c : band k d)
    (ij : i≠j) (ki : k≠i) (kj : k≠j) : d=5 := by
  unfold band at a b c
  omega

theorem inside {i j k : Nat} {d : Int} (a : band i d) (b : band j d) (c : scope k d)
    (ij : j≠i) (ik : i≠k) :
    (-4≤d ∧ d≤0 ∨ 2≤d ∧ d≤10) ∧
      (band k d ∨ (k=2 ∧ d=0) ∨ (k=1 ∧ (d=6 ∨ d=7))) := by
  unfold band scope at *
  omega

/-- Full geometric meaning of one label. The source x and the owner z
of its charged hole are in the SAME blocked circuit, with different
colours. The second original user w may be outside this circuit. -/
structure Local (n : Nat) (f : Field) (R : Point → Point → Prop)
    (P : Point → Prop) (F G : Point → Point) (r x : Point) : Prop where
  base : Bill (requests n f) R P F G (sector n) r x
  hole : G x ∈ minus n f
  range : (-4≤delta n (G x) ∧ delta n (G x)≤0) ∨ (2≤delta n (G x) ∧ delta n (G x)≤10)
  owner : ∃ z ∈ requests n f, Reach (requests n f) R P F r z ∧ P z ∧ F z = G x ∧
    sector n x ≠ sector n z ∧ (band (sector n z) (delta n (G x)) ∨
      (sector n z=2 ∧ delta n (G x)=0) ∨
      (sector n z=1 ∧ (delta n (G x)=6 ∨ delta n (G x)=7)))

theorem locate (g : Graph n f R) (a : Plan n f G)
    (t : Terminal (requests n f) (minus n f) R P F)
    {r x : Point} (h : Bill (requests n f) R P F G (sector n) r x) :
    Local n f R P F G r x := by
  obtain ⟨z,mz,u,p,e,d⟩ := h.occupied
  obtain ⟨w,mw,eq,ne⟩ := h.conflict
  have b := a.range _ mw
  rw [eq] at b
  have c := close_scope n (g.high _ _ (t.pay _ mz p).2)
  rw [e] at c
  obtain ⟨lo,hi⟩ := inside (a.range _ h.mem) b c ne d
  exact ⟨h,(a.maps.pay _ h.mem).1,lo,z,mz,u,p,e,d,hi⟩

structure Allocation (n : Nat) (f : Field) (R : Point → Point → Prop)
    (P : Point → Prop) (F G L : Point → Point) : Prop where
  label : ∀ r ∈ requests n f, ¬P r → Local n f R P F G r (L r)
  unique : ∀ r ∈ requests n f, ¬P r → ∀ q ∈ requests n f, ¬P q →
    G (L r) = G (L q) → sector n (L r) = sector n (L q) → r=q

theorem allocate (g : Graph n f R) (a : Plan n f G)
    (t : Terminal (requests n f) (minus n f) R P F) :
    ∃ L, Allocation n f R P F G L := by
  obtain ⟨J,b,c⟩ := charge t (a.palette g)
    (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _)
  exact ⟨J,fun r m u => locate g a t (b r m u),c⟩

theorem Allocation.twice (h : Allocation n f R P F G L) (a : Plan n f G)
    {r q : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (d : r≠q) (e : G (L r) = G (L q)) :
    delta n (G (L r)) = 5 ∧
    ∃ w ∈ requests n f, G w = G (L r) ∧ sector n w ≠ sector n (L r) ∧
      sector n w ≠ sector n (L q) := by
  have b := (h.label _ mr u).base
  have c := (h.label _ mq v).base
  have distinct : L r ≠ L q := fun k =>
    d (h.unique _ mr u _ mq v e (congrArg (sector n) k))
  obtain ⟨ne,w,mw,eq,i,j⟩ := three a.maps b.mem b.discarded c.mem c.discarded distinct e
  have x := a.range _ c.mem
  have y := a.range _ mw
  rw [←e] at x
  rw [eq] at y
  exact ⟨triple (a.range _ b.mem) x y ne i j,w,mw,eq,i,j⟩

/-- At most two losses can be charged to a hole, even at offset 5. -/
theorem Allocation.capacity (h : Allocation n f R P F G L)
    {r q s : Point} (mr : r ∈ requests n f) (u : ¬P r)
    (mq : q ∈ requests n f) (v : ¬P q) (ms : s ∈ requests n f) (b : ¬P s)
    (e : G (L r) = G (L q)) (d : G (L r) = G (L s)) :
    r=q ∨ r=s ∨ q=s := by
  obtain ⟨z,mz,_,paid,eq,i⟩ := (h.label _ mr u).base.occupied
  have j := different (h.label _ mq v).base.discarded mz
    paid (eq.trans e)
  have k := different (h.label _ ms b).base.discarded mz
    paid (eq.trans d)
  have l := color n (L r)
  have f1 := color n (L q)
  have g := color n (L s)
  have m := color n z
  by_cases x : sector n (L r) = sector n (L q)
  · exact .inl (h.unique _ mr u _ mq v e x)
  by_cases y : sector n (L r) = sector n (L s)
  · exact .inr (.inl (h.unique _ mr u _ ms b d y))
  exact .inr (.inr (h.unique _ mq v _ ms b (e.symm.trans d) (by omega)))

theorem exceptional (hn : 20≤n) (ok : legal n f) (g : Graph n f R)
    (t : Terminal (requests n f) (minus n f) R P F) :
    ∃ L : Point → Point, (∀ r ∈ requests n f, ¬P r →
      L r ∈ requests n f ∧ Bridge.marked n (L r) ∧ Reach (requests n f) R P F r (L r)) ∧
      (∀ r ∈ requests n f, ¬P r → ∀ q ∈ requests n f, ¬P q → L r=L q → r=q) := by
  obtain ⟨J,b⟩ := wings hn ok
  have w : Route (requests n f) (minus n f) R (fun x => ¬Bridge.marked n x) J :=
    ⟨fun x hx e => ⟨(b.pay x hx e).1,g.low _ _ (b.pay x hx e).2⟩,b.inj⟩
  obtain ⟨M,h,i⟩ := t.threads (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _) w
  refine ⟨M,?_,i⟩
  intro r hr u
  obtain ⟨m,_,k,a⟩ := h r hr u
  exact ⟨m,Classical.not_not.mp k,a⟩

end GuardStrips.SquareHall.PathCharge
