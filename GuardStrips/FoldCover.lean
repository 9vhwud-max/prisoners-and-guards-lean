import GuardStrips.FoldLaw

/-! # Sufficient local rules for a fold

Separating the retained insertions from all their positive diagonal
translates gives both uniqueness and admissibility. For admissibility
alone one may keep clashes: it suffices that the projected insertions
in each relevant two-step neighbourhood are already occupied. -/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1200000

def Apart (n : Nat) (f : Field) (s : Point → Prop) :=
  ∀ a ∈ plus n f, s a → ∀ p ∈ plus n f, s p → ∀ t : Nat, 0<t →
    ¬close a (p.1+10*t,p.2+10*t)

/-- An overlapping projected insertion may be supported even by an
original insertion which is not retained. -/
def Absorbs (n : Nat) (f : Field) (s : Point → Prop) :=
  ∀ p ∈ plus n f, s p → ∀ q, close p q → inserts n f s q → f q.1 q.2 = 1

variable {n : Nat} {f : Field} {s : Point → Prop} {p q : Point}

theorem apart_unique (h : Apart n f s) : Unique n f s := by
  rintro a ma sa p mp sp ⟨t,ht,x,y⟩
  apply h a ma sa p mp sp t ht
  simp only [close]
  omega

theorem apart_absorbs (h : Apart n f s) : Absorbs n f s := by
  rintro p mp sp q near ⟨a,ma,sa,eq⟩
  rcases phase_iff.mp eq with rfl|⟨t,ht,x,y⟩|⟨t,ht,x,y⟩
  · exact (extras_mem.mp ma).2.2.1
  · exfalso
    apply h a ma sa p mp sp t ht
    unfold close at near
    simp only [close]
    omega
  exfalso
  apply h p mp sp a ma sa t ht
  unfold close at near
  simp only [close]
  omega

theorem absorbed_bound (hn : 20≤n) (hp : NW n p) (mp : p ∈ plus n f) (sp : s p)
    (near : close p q) (h : Absorbs n f s) : pattern n f s q.1 q.2 ≤ f q.1 q.2 := by
  have zoneq : zone n q := by unfold zone;unfold NW at hp;unfold close at near;omega
  obtain ⟨x,y⟩ := cells_mem.mp (zone_mem zoneq)
  have ref : reference n q.1 q.2 = template q.1 q.2 :=
    nw_reference ⟨zoneq.1.1,zoneq.2.1⟩ ⟨zoneq.1.2,zoneq.2.2⟩
  simp only [pattern,Prod.eta]
  split
  · exact Nat.zero_le _
  rename_i kept
  split
  · rename_i added
    exact Nat.le_of_eq (h _ mp sp q near added).symm
  have cap : reference n q.1 q.2 ≤ 1 := bit (BandRepair.repaired_legal n hn) x y
  apply Nat.le_of_not_gt
  intro gt
  apply kept
  exact ⟨q,holes_mem.mpr ⟨x,y,by omega,by omega⟩,rfl⟩

theorem absorbs_admissible (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (h : Absorbs n f s) : Admissible n f s := by
  intro p mp sp z nearby
  have loc := supp p (List.mem_append.mpr (.inl mp))
  have bnd : 0<z.1 ∧ z.1+1<n ∧ 0<z.2 ∧ z.2+1<n := by
    unfold sees at nearby
    unfold NW at loc
    omega
  let u := fun i j => pattern n f s (z.1+i-1) (z.2+j-1)
  have le (i j : Nat) (hi : i≤2) (hj : j≤2) : u i j ≤ window f n z.1 z.2 i j := by
    have edge : close p (z.1+i-1,z.2+j-1) := by
      unfold sees at nearby
      simp only [close]
      omega
    unfold window pad
    rw [ite_eq_right (by omega)]
    exact absorbed_bound hn loc mp sp edge h
  have cnt : around u ≤ around (window f n z.1 z.2) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
  have centre := le 1 1 (by decide) (by decide)
  unfold window pad at centre
  rw [ite_eq_right (by omega)] at centre
  change u 1 1 ≤ f z.1 z.2 at centre
  have old := ok z.1 z.2 (by omega) (by omega)
  simp only [span,ite_eq_right (show z.1≠0 by omega),ite_eq_right (show z.2≠0 by omega),
    ite_eq_left bnd.2.1,ite_eq_left bnd.2.2.2] at old
  change test 8 u
  unfold test
  omega

theorem apart_admissible (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (h : Apart n f s) : Admissible n f s :=
  absorbs_admissible hn ok supp (apart_absorbs h)

end GuardStrips.SquareHall.Fold
