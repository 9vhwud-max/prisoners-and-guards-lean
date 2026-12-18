import GuardStrips.CircuitTreeBall

/-! # Simultaneous pruning to two incidences per hole

Keep the two endpoints selected by one tree. The reduced relation
is still a circuit. In particular a *single* such choice supports
every possible change of root, and every nonempty subset of holes
retains a strict reverse Hall surplus. -/
namespace GuardStrips.Hall.CircuitTree
open Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {r x : α}
variable (T : CircuitTree xs ys R r)

/-- Labelled incidences retained by the tree, in both orientations. -/
def edge (z : α) (y : β) : Prop :=
  ∃ x ∈ xs, x ≠ r ∧ T.pay x = y ∧ (x = z ∨ T.parent x = z)

theorem sub {z : α} {y : β} (h : T.edge z y) : R z y := by
  obtain ⟨i,m,n,rfl,h⟩ := h
  rcases h with rfl|rfl
  · exact (T.route.pay i m n).2
  exact (T.branch i m n).2.1

theorem endpoints {y : β} (my : y ∈ ys) :
    ∃ x ∈ xs, ∃ z ∈ xs, z ≠ x ∧ ∀ i, T.edge i y ↔ i = x ∨ i = z := by
  obtain ⟨a,m,n,rfl⟩ := T.onto y my
  refine ⟨a,m,T.parent a,(T.branch a m n).1,T.parent_ne m n,?_⟩
  intro i
  constructor
  · rintro ⟨j,b,c,e,u⟩
    obtain rfl := T.route.inj j b c a m n e
    exact u.imp Eq.symm Eq.symm
  exact fun u => ⟨a,m,n,rfl,u.imp Eq.symm Eq.symm⟩

def sparse : CircuitTree xs ys T.edge r where
  left := T.left
  right := T.right
  root := T.root
  pay := T.pay
  route := ⟨fun i a b => ⟨(T.route.pay i a b).1,i,a,b,rfl,.inl rfl⟩,T.route.inj⟩
  onto := T.onto
  parent := T.parent
  depth := T.depth
  start := T.start
  branch := fun i a b =>
    ⟨(T.branch i a b).1,⟨i,a,b,rfl,.inr rfl⟩,(T.branch i a b).2.2⟩
  shortest := fun i a b z m e => T.shortest i a b z m (T.sub e)

theorem reach (m : x ∈ xs) : Reach xs R (fun i => i ≠ r) T.pay r x := by
  generalize h : T.depth x = k
  induction k generalizing x with
  | zero =>
    obtain rfl := (T.depth_zero m).mp h
    exact .root
  | succ k ih =>
    have n : x ≠ r := fun e => by rw [e,T.start] at h;omega
    obtain ⟨a,b,c⟩ := T.branch x m n
    exact .next (ih a (by omega)) m n b

include T

/-- Changing the unmatched request does not require any extra edge. -/
theorem reroute (m : x ∈ xs) : ∃ F, Route xs ys R (fun z => z ≠ x) F := by
  obtain ⟨G,p⟩ := pivot T.route (T.reach m)
  have a (z : α) (n : z ≠ x) : shifted (fun i => i ≠ r) r x z :=
    ⟨or_comm.mp (Classical.em (z=r)),n⟩
  exact ⟨G,⟨fun i mi ni => p.route.pay i mi (a i ni),
    fun i mi ni j mj nj => p.route.inj i mi (a i ni) j mj (a j nj)⟩⟩

theorem full (y : β) (my : y ∈ ys) : near xs R (fun _ => True) y := by
  obtain ⟨i,m,n,rfl⟩ := T.onto y my
  exact ⟨i,m,trivial,(T.route.pay i m n).2⟩

theorem circuit : Circuit xs ys R (fun _ => True) := by
  refine ⟨T.left,?_,?_⟩
  · rw [count_true,count_congr (q:=fun _ => True) (fun y m => iff_true_intro (T.full y m)),
      count_true]
    exact T.size
  rintro P _ ⟨i,m,_,out⟩
  obtain ⟨F,h⟩ := T.reroute m
  exact h.cut T.left (fun z _ u e => out (e ▸ u))

theorem reverse (J : β → Prop) (pos : 0 < count ys J) :
    count ys J + 1 ≤ count xs (near ys (fun y x => R x y) J) := by
  let B := near ys (fun y x => R x y) J
  obtain ⟨y,m,v⟩ := count_pos.mp pos
  obtain ⟨i,a,_,b⟩ := T.full y m
  have cut := T.circuit.below (fun z => ¬B z) (fun _ _ _ => trivial)
    ⟨i,a,trivial,fun h => h ⟨y,m,v,b⟩⟩
  have le : count ys (near xs R (fun z => ¬B z)) ≤ count ys (fun t => ¬J t) := by
    apply count_mono
    rintro q mq ⟨z,_,out,eq⟩ sel
    exact out ⟨q,mq,sel,eq⟩
  have := T.size
  have := count_complement ys J
  have := count_complement xs B
  change count ys J + 1 ≤ count xs B
  omega

/-- The selected labels are all necessary: deleting even one of the
two incidences of a label destroys the strict reverse inequalities. -/
theorem minimal {S : α → β → Prop} (sub : ∀ i y, S i y → T.edge i y)
    (strict : ∀ J : β → Prop, 0 < count ys J →
      count ys J + 1 ≤ count xs (near ys (fun y x => S x y) J))
    {i : α} {y : β} (h : T.edge i y) : S i y := by
  have m : y ∈ ys := by
    obtain ⟨x,a,b,rfl,_⟩ := h
    exact (T.route.pay x a b).1
  have pos : 0 < count ys (fun t => t=y) := count_pos.mpr ⟨y,m,rfl⟩
  have big := strict _ pos
  obtain ⟨x,_,z,_,_,pair⟩ := T.endpoints m
  apply Classical.byContradiction
  intro absent
  have only : ∃ a, ∀ t, S t y → t = a := by
    rcases (pair i).mp h with rfl|rfl
    · exact ⟨z,fun t u => ((pair t).mp (sub t y u)).resolve_left
        (fun e => absent (e ▸ u))⟩
    exact ⟨x,fun t u => ((pair t).mp (sub t y u)).resolve_right
      (fun e => absent (e ▸ u))⟩
  obtain ⟨a,u⟩ := only
  have small : count xs (near ys (fun y x => S x y) (fun t => t=y)) ≤ 1 := by
    apply (select_nodup T.left _).length_le_of_subset (l₂:=[a])
    intro t e
    obtain ⟨_,v,_,rfl,l⟩ := mem_select.mp e
    exact List.mem_singleton.mpr (u _ l)
  omega

end GuardStrips.Hall.CircuitTree
