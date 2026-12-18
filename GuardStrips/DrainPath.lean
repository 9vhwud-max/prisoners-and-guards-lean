import GuardStrips.DrainKernel
import GuardStrips.ReliefTerminal

/-! # One alternating search locates every pivotal blocked hole
A maximum matching on the open holes suffices. No matching has to
be recomputed separately for each candidate release. -/
namespace GuardStrips.Hall.Drain
open Relief (Terminal Route Escape Reach)
variable {α β : Type} {xs : List α} {ys : List β} {R : α → β → Prop}
  {P : α → Prop} {F : α → β} {S : β → Prop} {y : β}

theorem pivot_iff (hx : xs.Nodup) (hy : ys.Nodup)
    (t : Terminal xs (select ys (fun z => ¬S z)) R P F) (m : y ∈ ys) (b : S y) :
    pivot xs ys R S y ↔ ∃ r ∈ xs, ¬P r ∧ near xs R (Reach xs R P F r) y := by
  let us := select ys (fun z => ¬drop S y z)
  have a : Route xs us R P F := by
    refine ⟨?_,t.inj⟩
    intro x h p
    obtain ⟨u,v⟩ := t.pay x h p
    obtain ⟨q,d⟩ := mem_select.mp u
    exact ⟨mem_select.mpr ⟨q,fun w => d w.1⟩,v⟩
  have e : loss xs ys R S = count xs (fun x => ¬P x) :=
    t.exact_loss hx (select_nodup hy _)
  unfold pivot
  rw [e]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have c : Terminal xs us R P F := by
      refine ⟨a,?_⟩
      rintro r hr p ⟨z,hz,d,l⟩
      obtain ⟨u,v⟩ := mem_select.mp hz
      by_cases k : z=y
      · exact no ⟨r,hr,p,k ▸ d⟩
      exact t.stuck r hr p ⟨z,mem_select.mpr ⟨u,fun s => v ⟨s,k⟩⟩,d,l⟩
    exact Nat.ne_of_lt h (c.exact_loss hx (select_nodup hy _))
  · rintro ⟨r,hr,p,z⟩
    have go : Escape xs us R P F r := by
      refine ⟨y,mem_select.mpr ⟨m,fun w => w.2 rfl⟩,z,?_⟩
      rintro ⟨x,hm,l,rfl⟩
      exact (mem_select.mp (t.pay x hm l).1).2 b
    obtain ⟨G,v,_⟩ := Relief.augment a go
    apply Nat.lt_of_le_of_lt (v.upper hx)
    have k := count_split xs (fun x => x=r) (fun x => ¬P x)
    rw [count_select,count_select] at k
    have pos : 0 < count xs (fun x => x=r ∧ ¬P x) := count_pos.mpr ⟨r,hr,rfl,p⟩
    have l : count xs (fun x => ¬Relief.add P r x) ≤ count xs (fun x => ¬x=r ∧ ¬P x) :=
      count_mono (fun _ _ u => ⟨fun f => u (.inr f),fun f => u (.inl f)⟩)
    omega

variable {A B C : α → Prop}

theorem stable (xs : List α) (ys : List β) (R : α → β → Prop) (A B C : α → Prop)
    (k : Nat) (big : ys.length ≤ k) :
    kernel xs ys R A B C (k+1) = kernel xs ys R A B C k := by
  let K := kernel xs ys R A B C
  have mem (i : Nat) : ∀ y, K i y → y ∈ ys := by
    induction i with
    | zero => exact fun _ h => h
    | succ i ih => exact fun y h => ih y h.1
  have strict (i : Nat) (ne : K (i+1) ≠ K i) : count ys (K (i+1)) < count ys (K i) := by
    have ex : ∃ y, K i y ∧ ¬K (i+1) y := by
      apply Classical.byContradiction
      intro bad
      exact ne (funext fun z => propext ⟨And.left,fun m =>
        Classical.byContradiction fun e => bad ⟨z,m,e⟩⟩)
    obtain ⟨z,m,e⟩ := ex
    have a := count_split ys (K (i+1)) (K i)
    rw [count_select,count_select] at a
    have b : count ys (K (i+1)) ≤ count ys (fun y => K (i+1) y ∧ K i y) :=
      count_mono (fun _ _ v => ⟨v,v.1⟩)
    have c : 0 < count ys (fun y => ¬K (i+1) y ∧ K i y) :=
      count_pos.mpr ⟨z,mem i z m,e,m⟩
    omega
  have limit (i : Nat) (ne : K (i+1) ≠ K i) : count ys (K (i+1)) + (i+1) ≤ ys.length := by
    induction i with
    | zero => have := strict 0 ne;have := count_le ys (K 0);omega
    | succ i ih =>
      have prev : K (i+1) ≠ K i := by
        intro e
        apply ne
        exact congrArg (fun T => fun z => T z ∧ contested xs ys R A B C T z) e
      have := strict (i+1) ne
      have := ih prev
      omega
  exact Classical.byContradiction (fun m => by have := limit k m;omega)

end GuardStrips.Hall.Drain
