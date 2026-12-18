import GuardStrips.LayerFraction
import GuardStrips.Amplification

/-! # Diagonal repetition with separate multiplicities for both signs

For NW-supported edits the scatter map is a diagonal translation on
the whole changed set. Successive images lie in disjoint coordinate
slabs. Count any predicate on phase and original occupancy. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

variable {n N k : Nat} {p : Point} {f : Field}

private abbrev edits (n : Nat) (f : Field) := changeSet n f (reference n)

private theorem distinct (n : Nat) (f : Field) : (edits n f).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨extras_nodup _ _ _,holes_nodup _ _ _,?_⟩
  intro q m z h e
  subst z
  have := extras_mem.mp m
  have := holes_mem.mp h
  omega

private theorem shift (N k : Nat) (a : NW n p) :
    scatter n N (n*k) p = (p.1+10*(n*k),p.2+10*(n*k)) := by
  unfold NW at a
  simp only [scatter,shove,ite_eq_left (show 2*p.1<n by omega),
    ite_eq_left (show 2*p.2<n by omega)]

private theorem translated (big : n+20*(n*k) ≤ N) (a : NW n p) :
    let q := scatter n N (n*k) p
    NW N q ∧ 10*(n*k) ≤ q.1 ∧ q.1 < 10*(n*(k+1)) ∧
      Fold.phase q = Fold.phase p ∧ reference N q.1 q.2 = reference n p.1 p.2 := by
  dsimp only
  rw [shift N k a,Nat.mul_succ]
  unfold NW at a
  simp only [NW,Fold.phase,Prod.mk.injEq]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [nw_reference (by omega) (by omega),nw_reference (by omega) (by omega),template_period]

private theorem step_perm (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ edits n f, NW n p)
    (big : n+20*(n*(k+1)) ≤ N) (par : n%2=N%2)
    (prev : ∀ p ∈ edits N (copies n N f k), p.1 < 10*(n*k)) :
    (edits N (copies n N f (k+1))).Perm
      (edits N (copies n N f k) ++ (edits n f).map (scatter n N (n*k))) := by
  let J := scatter n N (n*k)
  have room : n+20*(n*k) ≤ N := by rw [Nat.mul_succ] at big;omega
  have base : legal N (reference N) := BandRepair.repaired_legal N (by omega)
  have g := Normal.NW_interior ok nw
  have before := (repeat_coupon hn g room par).1
  have after := (repeat_coupon hn g big par).1
  have unique : ((edits n f).map J).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (scatter_inj room _ _ e)) (distinct n f)
  have sep (u : Point) (m : u ∈ edits n f) : J u ∉ edits N (copies n N f k) := by
    intro h
    have := prev _ h
    exact Nat.not_le_of_gt this (translated room (nw u m)).2.1
  apply (List.perm_ext_iff_of_nodup (distinct _ _) _).mpr
  · intro y
    rw [List.mem_append,List.mem_map]
    change y ∈ edits N (copies n N f (k+1)) ↔ y ∈ edits N (copies n N f k) ∨
      ∃ u ∈ edits n f, J u = y
    by_cases v : ∃ u ∈ edits n f, J u = y
    · obtain ⟨u,m,rfl⟩ := v
      refine iff_of_true ?_ (.inr ⟨u,m,rfl⟩)
      have mem : J u ∈ cells N := scatter_inside room (change_mem m)
      have same : copies n N f k (J u).1 (J u).2 = reference N (J u).1 (J u).2 := by
        apply Classical.byContradiction
        exact fun neq => sep u m ((changeSet_mem before base).mpr ⟨mem,neq⟩)
      have ref := BandRepair.repaired_legal n hn
      have agr : reference N (J u).1 (J u).2 = reference n u.1 u.2 :=
        (translated room (nw u m)).2.2.2.2
      refine (changeSet_mem after base).mpr ⟨mem,?_⟩
      have h : copies n N f (k+1) (J u).1 (J u).2 = f u.1 u.2 :=
        plant_image ok ref (scatter_inj room) (change_mem m) (same.trans agr)
      rw [h,agr]
      exact ((changeSet_mem ok ref).mp m).2
    have out : copies n N f (k+1) y.1 y.2 = copies n N f k y.1 y.2 := by
      rw [copies]
      exact plant_outside (fun u m e => v ⟨u,m,e⟩)
    rw [or_iff_left v,edits,edits,changeSet_mem after base,changeSet_mem before base,out]
  apply List.nodup_append.mpr
  refine ⟨distinct _ _,unique,?_⟩
  intro q m z u e
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp u
  subst q
  exact sep a h m

private def mark (P : Int × Nat → Nat → Prop) (n : Nat) (p : Point) :=
  P (Fold.phase p) (reference n p.1 p.2)

private theorem image_count (big : n+20*(n*k) ≤ N) (xs : List Point)
    (nw : ∀ p ∈ xs, NW n p) (P : Int × Nat → Nat → Prop) :
    count (xs.map (scatter n N (n*k))) (mark P N) = count xs (mark P n) := by
  classical
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    have e := translated big (nw u List.mem_cons_self)
    have same : mark P N (scatter n N (n*k) u) = mark P n u := by
      unfold mark
      rw [e.2.2.2.1,e.2.2.2.2]
    rw [List.map_cons,count_cons,count_cons,ih (fun p m => nw p (List.mem_cons_of_mem _ m))]
    by_cases h : mark P n u <;> simp only [same,h,ite_true,ite_false]

private theorem multiplicity (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ edits n f, NW n p) (big : n+20*(n*k) ≤ N) (par : n%2=N%2) :
    (∀ p ∈ edits N (copies n N f k), NW N p ∧ p.1 < 10*(n*k)) ∧
    (∀ P, count (edits N (copies n N f k)) (mark P N) = k * count (edits n f) (mark P n)) := by
  induction k with
  | zero =>
    have e : edits N (copies n N f 0) = [] := by
      rw [copies]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u m
      rcases List.mem_append.mp m with h|h <;> have := extras_mem.mp h <;> omega
    simp [e]
  | succ k ih =>
    have room : n+20*(n*k) ≤ N := by rw [Nat.mul_succ] at big;omega
    obtain ⟨loc,tally⟩ := ih room
    have perm := step_perm hn ok nw big par (fun u m => (loc u m).2)
    constructor
    · intro u m
      rcases List.mem_append.mp (perm.mem_iff.mp m) with a|a
      · obtain ⟨l,h⟩ := loc u a
        rw [Nat.mul_succ]
        exact ⟨l,by omega⟩
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp a
      have e := translated room (nw p h)
      exact ⟨e.1,e.2.2.1⟩
    intro P
    rw [reorder perm,cat,tally,image_count room _ nw,Nat.succ_mul]

private theorem signed (n : Nat) (f : Field) (P : Int × Nat → Prop) :
    count (edits n f) (mark (fun t b => b=0 ∧ P t) n) = count (plus n f) (fun p => P (Fold.phase p)) ∧
    count (edits n f) (mark (fun t b => b=1 ∧ P t) n) = count (minus n f) (fun p => P (Fold.phase p)) := by
  have pos (Q : Int × Nat → Nat → Prop) :
      count (plus n f) (mark Q n) = count (plus n f) (fun p => Q (Fold.phase p) 0) := by
    apply count_congr
    intro p m
    unfold mark
    rw [(extras_mem.mp m).2.2.2]
  have neg (Q : Int × Nat → Nat → Prop) :
      count (minus n f) (mark Q n) = count (minus n f) (fun p => Q (Fold.phase p) 1) := by
    apply count_congr
    intro p m
    unfold mark
    rw [(holes_mem.mp m).2.2.1]
  change count (plus n f ++ minus n f) _ = _ ∧ count (plus n f ++ minus n f) _ = _
  rw [cat,cat,pos,pos,neg,neg]
  simp

/-- Explicit host size and simultaneous phase counts on both shores. -/
theorem repeat_phases (hn : 20 ≤ n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p) (k : Nat) :
    let N := n+20*(n*k)
    let g := copies n N f k
    20 ≤ N ∧ legal N g ∧ (∀ p ∈ changeSet N g (reference N), NW N p) ∧
      (∀ P : Int × Nat → Prop,
        count (minus N g) (fun p => P (Fold.phase p)) =
          k * count (minus n f) (fun p => P (Fold.phase p))) ∧
      (∀ P : Int × Nat → Prop,
        count (plus N g) (fun p => P (Fold.phase p)) =
          k * count (plus n f) (fun p => P (Fold.phase p))) := by
  let N := n+20*(n*k)
  let g := copies n N f k
  have par : n%2=N%2 := by unfold N;omega
  obtain ⟨a,b⟩ := multiplicity (k:=k) hn ok nw (Nat.le_refl _) par
  refine ⟨by omega,(repeat_coupon hn (Normal.NW_interior ok nw) (Nat.le_refl _) par).1,
    fun p m => (a p m).1,?_,?_⟩
  · intro P
    rw [← (signed N g P).2,← (signed n f P).2,b]
  intro P
  rw [← (signed N g P).1,← (signed n f P).1,b]

theorem repetition (hn : 20 ≤ n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p) (k : Nat) :
    ∃ N : Nat, 20≤N ∧ ∃ g : Field, legal N g ∧
      (∀ p ∈ changeSet N g (reference N), NW N p) ∧
      (minus N g).length = k * (minus n f).length ∧
      (∀ P : Int × Nat → Prop, count (plus N g) (fun p => P (Fold.phase p)) =
        k * count (plus n f) (fun p => P (Fold.phase p))) := by
  obtain ⟨l,r,s,h,e⟩ := repeat_phases hn ok nw k
  exact ⟨_,l,_,r,s,by simpa only [count_true] using h (fun _ => True),e⟩

def stamp (n i : Nat) (p : Point) : Point := (p.1+10*(n*i),p.2+10*(n*i))

theorem repeat_mem (hn : 20≤n) (ok : legal n f)
    (nw : ∀ p ∈ changeSet n f (reference n), NW n p)
    (big : n+20*(n*k) ≤ N) (par : n%2=N%2) (q : Point) :
    q ∈ changeSet N (copies n N f k) (reference N) ↔
      ∃ i < k, ∃ p ∈ changeSet n f (reference n), stamp n i p = q := by
  induction k with
  | zero =>
    have e : edits N (copies n N f 0) = [] := by
      rw [copies]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u m
      rcases List.mem_append.mp m with h|h <;> have := extras_mem.mp h <;> omega
    simp only [← show edits N (copies n N f 0) = changeSet N (copies n N f 0) (reference N) by rfl,e]
    simp
  | succ k ih =>
    have room : n+20*(n*k) ≤ N := by rw [Nat.mul_succ] at big;omega
    have loc := (multiplicity hn ok nw room par).1
    have perm := step_perm hn ok nw big par (fun p m => (loc p m).2)
    change q ∈ edits N (copies n N f (k+1)) ↔ _
    rw [perm.mem_iff,List.mem_append,List.mem_map]
    constructor
    · rintro (m|⟨p,h,rfl⟩)
      · obtain ⟨i,l,p,h,e⟩ := (ih room).mp m
        exact ⟨i,by omega,p,h,e⟩
      exact ⟨k,by omega,p,h,(shift N k (nw p h)).symm⟩
    rintro ⟨i,l,p,h,rfl⟩
    by_cases e : i=k
    · subst i
      exact .inr ⟨p,h,shift N k (nw p h)⟩
    exact .inl ((ih room).mpr ⟨i,by omega,p,h,rfl⟩)

end GuardStrips.SquareHall.Layer
