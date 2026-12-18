import GuardStrips.DrainThree

/-! # Simultaneous elimination of noncontested holes
A smallest maximizing deletion set is pivotal in at least two sectors
at every one of its members. Such a witness survives every pruning
round, even when the remaining deletion set would be much smaller. -/
namespace GuardStrips.Hall.Drain
variable {α β : Type} {xs : List α} {ys : List β} {R : α → β → Prop}
  {A B C : α → Prop} {S T : β → Prop} {y : β} {d : Nat}


def contested (xs : List α) (ys : List β) (R : α → β → Prop)
    (A B C : α → Prop) (S : β → Prop) (y : β) :=
  two (pivot (select xs A) ys R S y) (pivot (select xs B) ys R S y)
    (pivot (select xs C) ys R S y)

def kernel (xs : List α) (ys : List β) (R : α → β → Prop)
    (A B C : α → Prop) : Nat → β → Prop
  | 0 => fun y => y ∈ ys
  | k+1 => fun y => kernel xs ys R A B C k y ∧
      contested xs ys R A B C (kernel xs ys R A B C k) y

theorem contested_mono (h : ∀ z, S z → T z) (hy : S y) (e : contested xs ys R A B C S y) :
    contested xs ys R A B C T y := by
  rcases e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨pivot_mono h hy a,pivot_mono h hy b⟩
  · exact .inr (.inl ⟨pivot_mono h hy a,pivot_mono h hy b⟩)
  · exact .inr (.inr ⟨pivot_mono h hy a,pivot_mono h hy b⟩)

private theorem clamp (ys : List β) (S : β → Prop) (y : β) (m : y ∈ ys) (h : S y) :
    count ys (drop S y) < count ys S := by
  classical
  induction ys with
  | nil => simp at m
  | cons a ys ih =>
    rw [count_cons,count_cons]
    by_cases e : a=y
    · subst a
      have u : count ys (drop S y) ≤ count ys S := count_mono (fun _ _ t => t.1)
      simp only [drop,h,ne_eq,not_true_eq_false,and_false,ite_false,ite_true] at *
      omega
    · have b := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
      simp only [drop,e,ne_eq,not_false_eq_true,and_true] at *
      omega

private theorem smallest (P : (β → Prop) → Prop) (ys : List β)
    (h : ∃ S, P S) : ∃ S, P S ∧ ∀ T, P T → count ys S ≤ count ys T := by
  obtain ⟨S,t⟩ := h
  generalize hn : count ys S = k
  induction k using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases b : ∃ T, P T ∧ count ys T < k
    · obtain ⟨T,u,v⟩ := b
      exact ih _ v T u rfl
    exact ⟨S,t,fun T u => by rw [hn]; exact Nat.le_of_not_gt fun e => b ⟨T,u,e⟩⟩

theorem rigid (h : Partition A B C) (hy : ys.Nodup) (xs : List α) (R : α → β → Prop) :
    ∃ S, demand xs ys R A B C S = count ys S + defect xs ys R ∧
      (∀ y, S y → y ∈ ys) ∧ ∀ y, S y → contested xs ys R A B C S y := by
  let P := fun S => demand xs ys R A B C S = count ys S + defect xs ys R
  obtain ⟨U,e,z⟩ := smallest P ys (exact_witness h xs ys R)
  let S := fun y => y ∈ ys ∧ U y
  have c : count ys S = count ys U :=
    count_congr (fun _ m => ⟨And.right,fun a => ⟨m,a⟩⟩)
  have eq (X : List α) : loss X ys R S = loss X ys R U :=
    Nat.le_antisymm (mono (fun _ _ a => a.2)) (mono (fun _ m a => ⟨m,a⟩))
  have v : P S := by unfold P demand;rw [eq,eq,eq,c];exact e
  refine ⟨S,v,fun _ f => f.1,?_⟩
  intro y u
  have i := clamp ys S y u.1 u
  have j : ¬P (drop S y) := fun a => by have := z _ a;omega
  have k := demand_le h (defect_condition xs ys R) (drop S y)
  have m (X : List α) : loss X ys R S ≤ loss X ys R (drop S y) + 1 := by
    by_cases a : pivot X ys R S y
    · exact Nat.le_of_eq (pivot_step hy a)
    unfold pivot at a
    omega
  have m1 := m (select xs A)
  have m2 := m (select xs B)
  have m3 := m (select xs C)
  unfold P demand at j v
  unfold demand at k
  unfold contested two pivot
  omega

theorem survives (start : ∀ y, S y → y ∈ ys)
    (strong : ∀ y, S y → contested xs ys R A B C S y) (k : Nat) :
    ∀ y, S y → kernel xs ys R A B C k y := by
  induction k with
  | zero => exact start
  | succ k ih =>
    intro y m
    exact ⟨ih y m,contested_mono ih m (strong y m)⟩

theorem kernel_iff (h : Partition A B C) (hy : ys.Nodup) (k : Nat) :
    Condition xs ys R d ↔
      ∀ S, (∀ y, S y → kernel xs ys R A B C k y) →
        demand xs ys R A B C S ≤ count ys S + d := by
  refine ⟨fun a S _ => demand_le h a S,?_⟩
  intro a
  obtain ⟨S,e,b,c⟩ := rigid h hy xs R
  have u := a S (survives b c k)
  exact defect_le_iff.mp (by omega)

theorem zero_loss (ok : Condition xs ys R 0) (S : β → Prop) :
    loss xs ys R S ≤ count ys S := by
  obtain ⟨p,e⟩ := worst xs ys R S
  have a := count_split ys S (near xs R p)
  have b := count_le (select ys S) (near xs R p)
  change count (select ys S) (near xs R p) ≤ count ys S at b
  rw [count_select ys (fun x => ¬S x)] at a
  have := ok p
  omega

def Separate (xs : List α) (ys : List β) (R : α → β → Prop) (A B C : α → Prop) :=
  Condition (select xs A) ys R 0 ∧ Condition (select xs B) ys R 0 ∧ Condition (select xs C) ys R 0

/-- Even if the kernel does not empty, one of the three demands can
be discarded in full. The choice may be made separately at each n. -/
noncomputable def cap (xs : List α) (ys : List β) (R : α → β → Prop)
    (A B C : α → Prop) (k : Nat) :=
  let K := kernel xs ys R A B C k
  let a := loss (select xs A) ys R K
  let b := loss (select xs B) ys R K
  let c := loss (select xs C) ys R K
  min (min (a+b) (b+c)) (a+c)

theorem bound (h : Partition A B C) (hy : ys.Nodup) (ok : Separate xs ys R A B C) (k : Nat) :
    defect xs ys R ≤ cap xs ys R A B C k := by
  apply defect_le_iff.mpr
  apply (kernel_iff h hy k).mpr
  intro S s
  have m (X : List α) : loss X ys R S ≤ loss X ys R (kernel xs ys R A B C k) :=
    mono (fun y _ e => s y e)
  have a := m (select xs A)
  have b := m (select xs B)
  have c := m (select xs C)
  have x := zero_loss ok.1 S
  have y := zero_loss ok.2.1 S
  have z := zero_loss ok.2.2 S
  unfold demand cap
  dsimp only
  omega

end GuardStrips.Hall.Drain
