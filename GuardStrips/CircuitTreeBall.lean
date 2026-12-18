import GuardStrips.CircuitTree

/-! # Exact prefix identities for breadth-first alternating trees

The neighbourhood of a ball of depth d is exactly the set of tree
labels entering the next ball. This counts *all* incidences of the
ambient relation, even those not chosen for the tree. -/
namespace GuardStrips.Hall.CircuitTree
open Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop} {r x : α}
variable (T : CircuitTree xs ys R r)

def ball (d : Nat) (x : α) : Prop := T.depth x ≤ d

theorem parent_ne (m : x ∈ xs) (n : x ≠ r) : T.parent x ≠ x := by
  intro e
  have h := (T.branch x m n).2.2
  rw [e] at h
  omega

theorem depth_zero (m : x ∈ xs) : T.depth x = 0 ↔ x = r := by
  refine ⟨fun h => Classical.byContradiction fun u => ?_,fun e => e.symm ▸ T.start⟩
  have := (T.branch x m u).2.2
  omega

theorem paid_perm (P : β → Prop) :
    ((select xs (fun x => x ≠ r ∧ P (T.pay x))).map T.pay).Perm (select ys P) := by
  have nd : ((select xs (fun x => x ≠ r ∧ P (T.pay x))).map T.pay).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (select_nodup T.left _)
    intro i j a b ne eq
    obtain ⟨mi,ni,_⟩ := mem_select.mp a
    obtain ⟨mj,nj,_⟩ := mem_select.mp b
    exact ne (T.route.inj i mi ni j mj nj eq)
  apply (List.perm_ext_iff_of_nodup nd (select_nodup T.right P)).mpr
  intro y
  rw [List.mem_map,mem_select]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨mi,ni,q⟩ := mem_select.mp h
    exact ⟨(T.route.pay i mi ni).1,q⟩
  rintro ⟨my,q⟩
  obtain ⟨i,mi,ni,rfl⟩ := T.onto y my
  exact ⟨i,mem_select.mpr ⟨mi,ni,q⟩,rfl⟩

theorem pullback (P : β → Prop) :
    count xs (fun x => x ≠ r ∧ P (T.pay x)) = count ys P := by
  simpa only [count,List.length_map] using (T.paid_perm P).length_eq

include T

theorem prefix_count {P : α → Prop} (hr : P r) :
    count xs P = count xs (fun z => z ≠ r ∧ P z) + 1 := by
  have one := count_split xs (fun x => x = r) P
  rw [count_select,count_select] at one
  change count xs (fun x => x=r ∧ P x) + count xs (fun z => z ≠ r ∧ P z) = count xs P at one
  have lo : 0 < count xs (fun x => x = r ∧ P x) := count_pos.mpr ⟨r,T.root,rfl,hr⟩
  have hi : count xs (fun x => x = r ∧ P x) ≤ 1 :=
    (select_nodup T.left _).length_le_of_subset (l₂:=[r])
      (fun _ m => List.mem_singleton.mpr (mem_select.mp m).2.1)
  omega

theorem size : xs.length = ys.length + 1 := by
  have h := T.prefix_count (P:=fun _ => True) trivial
  have p := T.pullback (fun _ => True)
  rw [count_true] at h p
  exact h.trans (congrArg (· + 1) p)

theorem ball_iff (m : x ∈ xs) (n : x ≠ r) (d : Nat) :
    near xs R (T.ball d) (T.pay x) ↔ T.ball (d+1) x := by
  constructor
  · rintro ⟨z,mz,h,e⟩
    exact Nat.le_trans (T.shortest x m n z mz e) (Nat.succ_le_succ h)
  intro h
  obtain ⟨a,b,c⟩ := T.branch x m n
  refine ⟨T.parent x,a,?_,b⟩
  unfold ball at *
  omega

theorem ball_perm (d : Nat) :
    ((select xs (fun x => x ≠ r ∧ T.ball (d+1) x)).map T.pay).Perm
      (select ys (near xs R (T.ball d))) := by
  have eq : select xs (fun x => x ≠ r ∧ T.ball (d+1) x) =
      select xs (fun x => x ≠ r ∧ near xs R (T.ball d) (T.pay x)) := by
    unfold select
    apply List.filter_congr
    intro i mi
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨n,p⟩ => ⟨n,(T.ball_iff mi n d).mpr p⟩,
      fun ⟨n,p⟩ => ⟨n,(T.ball_iff mi n d).mp p⟩⟩
  rw [eq]
  exact T.paid_perm _

theorem ball_count (d : Nat) :
    count xs (T.ball (d+1)) = count ys (near xs R (T.ball d)) + 1 := by
  have h := T.prefix_count (P:=T.ball (d+1)) (by unfold ball;rw [T.start];omega)
  have v := (T.ball_perm d).length_eq
  rw [List.length_map] at v
  exact h.trans (congrArg (· + 1) v)

theorem frontier (d : Nat) :
    count ys (near xs R (T.ball d)) + 1 =
      count xs (T.ball d) + count xs (fun x => T.depth x = d+1) := by
  rw [← T.ball_count d,← count_split xs (T.ball d) (T.ball (d+1)),count_select,count_select]
  congr 1 <;> apply count_congr <;> intro z _ <;> unfold ball <;> omega

theorem population (m : x ∈ xs) :
    T.depth x + 1 ≤ count xs (T.ball (T.depth x)) := by
  generalize h : T.depth x = k
  induction k generalizing x with
  | zero =>
    exact count_pos.mpr ⟨r,T.root,by unfold ball;rw [T.start];omega⟩
  | succ k ih =>
    have n : x ≠ r := fun e => by rw [e,T.start] at h;omega
    obtain ⟨mp,_,l⟩ := T.branch x m n
    have prev := ih mp (by omega)
    have more : 0 < count xs (fun z => T.depth z=k+1) := count_pos.mpr ⟨x,m,h⟩
    have := (T.ball_count k).trans (T.frontier k)
    omega

theorem depth_bound (m : x ∈ xs) : T.depth x ≤ ys.length := by
  have := Nat.le_trans (T.population m) (count_le _ _)
  have := T.size
  omega

end GuardStrips.Hall.CircuitTree
