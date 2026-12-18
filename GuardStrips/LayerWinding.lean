import GuardStrips.LayerModel
import GuardStrips.FoldExampleSource

/-! # A winding six-site source on the ordinary board

All six insertions are marked. The first and last differ by (10,10),
as do two of the nine active holes. A single retention fold can
therefore use one deletion credit to pay for the repeated insertion.
This is different from requiring every insertion on some sheet. -/
namespace GuardStrips.SquareHall.Layer.Winding
open Rings Hall Wing RigidCut
set_option maxHeartbeats 1600000

def A : List Point := [(29,27),(31,28),(34,31),(36,32),(38,34),(39,37)]
def H : List Point :=
  [(30,27),(29,28),(32,28),(32,29),(35,31),(34,32),(37,33),(39,35),(39,38)]

def f : Field := fun x y =>
  if (x,y) ∈ A then 1 else if (x,y) ∈ H then 0 else reference 140 x y

def partners : List Point := [(29,28),(32,28),(34,32),(37,33),(39,35),(39,38)]

private def mate (M : List Point) (p : Point) : Point := M[A.idxOf p]?.getD (0,0)

private def witness (g : Field) (p q z : Point) :=
  full 140 (unionBoard 140 g) z ∧ sees z p ∧ sees z q ∧
    (reference 140 z.1 z.2 = 1 ∨ z=p) ∧ (g z.1 z.2 = 1 ∨ z=q)

private instance (g : Field) (p q z : Point) : Decidable (witness g p q z) := by
  unfold witness full sees
  infer_instance

private def edge (g : Field) (p q : Point) :=
  (Probe.box q 1).any fun z => decide (witness g p q z)

def approved (holes : List Point) (g : Field) (M : List Point) : Bool :=
  ((cells 140).all fun p =>
    decide (test (span 140 p.1 * span 140 p.2 - 1) (window g 140 p.1 p.2))) &&
  decide (plus 140 g = A ∧ minus 140 g = holes) &&
  ((A ++ holes).all fun p => decide
    ((12 ≤ p.1 ∧ 2*p.1+54 ≤ 140) ∧ (12 ≤ p.2 ∧ 2*p.2+54 ≤ 140))) &&
  (holes.all fun q => A.any fun p => edge g p q) &&
  (A.all fun p => decide (exception (delta 140 p) (phase 140 p))) &&
  (A.all fun p =>
    decide (mate M p ∈ holes) && edge g p (mate M p) &&
      A.all fun q => decide (mate M q = mate M p → q=p))

structure Certificate (holes : List Point) (g : Field) : Prop where
  legal : Rings.legal 140 g
  add : plus 140 g = A
  del : minus 140 g = holes
  req : requests 140 g = A
  nw : ∀ p ∈ changeSet 140 g (reference 140), NW 140 p
  active : ∀ q ∈ holes, near A (Active 140 g) (fun _ => True) q
  marks : ∀ p ∈ A, Bridge.marked 140 p
  matched : Nonempty (Matching (requests 140 g) (minus 140 g) (Active 140 g) 0)

theorem certifies {holes : List Point} {g : Field} {M : List Point}
    (h : approved holes g M = true) : Certificate holes g := by
  simp only [approved,edge,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨valid,⟨add,del⟩⟩,nw⟩,act⟩,marks⟩,mt⟩ := h
  have ok : legal 140 g := by
    intro x y hx hy
    have a := valid (x,y) (cells_mem.mpr ⟨hx,hy⟩)
    have j : window g 140 x y 1 1 = g x y := by
      unfold window pad
      rw [ite_eq_right (by omega)]
      rfl
    simpa only [test,j] using a
  have support : ∀ p ∈ changeSet 140 g (reference 140), NW 140 p := by
    change ∀ p ∈ plus 140 g ++ minus 140 g, NW 140 p
    rw [add,del]
    exact nw
  have req : requests 140 g = A := by
    classical
    rw [← add]
    unfold requests select
    apply List.filter_eq_self.mpr
    exact fun p hp => decide_eq_true ((Normal.NW_interior ok support).add _ hp)
  refine ⟨ok,add,del,req,support,?_,marks,?_⟩
  · intro q mq
    obtain ⟨p,mp,z,_,w⟩ := act q mq
    exact ⟨p,mp,trivial,z,w⟩
  rw [req,del]
  refine ⟨⟨fun p => some (mate M p),?_,?_,?_⟩⟩
  · intro p m y u
    obtain rfl := Option.some.inj u
    obtain ⟨⟨mq,z,_,w⟩,_⟩ := mt p m
    exact ⟨mq,z,w⟩
  · intro p m v mv y a b
    exact (mt v mv).2 p m (Option.some.inj (a.trans b.symm))
  · simp [count,select]

abbrev Source := Certificate H f

theorem original : Source :=
  certifies (M:=partners) (by native_decide)

theorem counts : (requests 140 f).length = 6 ∧
    count (requests 140 f) (Bridge.marked 140) = 6 ∧
    count (minus 140 f) (near (requests 140 f) (Active 140 f) (fun _ => True)) = 9 := by
  rw [original.req,original.del,count_congr (q:=fun _ => True)
    (fun p m => iff_true_intro (original.marks p m)),count_true,
    count_congr (q:=fun _ => True)
    (fun q m => iff_true_intro (original.active q m)),count_true]
  exact ⟨rfl,rfl,rfl⟩

open RigidCut.FoldExample

def retain (p : Point) := p ≠ (39,37)

private def survivors := A.filter (fun p => decide (p ≠ (39,37)))

private theorem kept {p : Point} : p ∈ survivors ↔ p ∈ A ∧ retain p := by
  simp [survivors,retain]

private theorem lift_field : Fold.pattern 140 f retain = lift survivors H := by
  funext x y
  have off : Fold.erases 140 f (x,y) ↔ key (x,y) ∈ H.map key := by
    rw [Fold.erases,original.del,List.mem_map]
    rfl
  have on : Fold.inserts 140 f retain (x,y) ↔ key (x,y) ∈ survivors.map key := by
    rw [Fold.inserts,original.add,List.mem_map]
    simp only [kept,and_assoc]
    rfl
  unfold Fold.pattern lift
  split
  · rename_i er
    have disj : ∀ p ∈ survivors, key p ∉ H.map key := by decide
    have no : key (x,y) ∉ survivors.map key := by
      intro m
      obtain ⟨p,u,e⟩ := List.mem_map.mp m
      exact disj p u (e.symm ▸ off.mp er)
    simp only [no,off.mp er,ite_false,ite_true]
  · rename_i no
    simp only [on,mt off.mpr no,ite_false]

/-- Unlike an allocation lifting every request, a retention fold can spend
the repeated deletion credit on the repeated insertion. -/
theorem retained : Fold.Unique 140 f retain ∧ Fold.Admissible 140 f retain ∧
    Fold.loss 140 f retain = 1 ∧ Fold.savings 140 f = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro a u ma p v mp ⟨t,h,l,r⟩
    rw [original.add] at u v
    have check : survivors.all (fun x => survivors.all (fun y =>
        decide (Fold.phase x = Fold.phase y → x=y))) = true := by decide
    simp only [List.all_eq_true,decide_eq_true_eq] at check
    have := check a (kept.mpr ⟨u,ma⟩) p (kept.mpr ⟨v,mp⟩)
      (Fold.phase_iff.mpr (.inr (.inl ⟨t,h,l,r⟩)))
    subst a
    omega
  · have h : checkLift survivors H = true := by native_decide
    intro p m _ z near
    have v := original.nw p (List.mem_append.mpr (.inl m))
    unfold NW at v
    unfold Fold.sees at near
    rw [lift_field]
    exact safe_of_check h _ _ (by omega) (by omega)
  · rw [Fold.loss,original.add]
    unfold retain A
    simp only [count_cons,count_nil]
    decide
  · have small : H.all (fun p => H.all (fun q =>
        decide (Fold.phase p = Fold.phase q ∧ p.2 < q.2 → p=(29,28)))) = true := by decide
    simp only [List.all_eq_true,decide_eq_true_eq] at small
    have eq (p : Point) (m : p ∈ H) : Fold.credit 140 f p ↔ p=(29,28) := by
      rw [Fold.credit,original.del]
      constructor
      · rintro ⟨q,u,t,h,l,r⟩
        exact small p m q u ⟨Fold.phase_iff.mpr (.inr (.inr ⟨t,h,l,r⟩)),by omega⟩
      rintro rfl
      exact ⟨(39,38),by decide,1,by decide,rfl,rfl⟩
    rw [Fold.savings,original.del,count_congr eq]
    unfold H
    simp only [count_cons,count_nil]
    decide

end GuardStrips.SquareHall.Layer.Winding
