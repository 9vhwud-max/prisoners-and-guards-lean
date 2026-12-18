import GuardStrips.ReliefThread

/-! # Charging a terminal loss to a collision of prescribed injections

Fix one comparison assignment per colour. At each hole retain exactly
one of its competing users, giving priority to the colour of the
terminal owner. This ensures that each terminal loss reaches a request
of a DIFFERENT colour from that owner. Both are in the loss's own
fundamental circuit. The other comparison user need not be there.
-/
namespace GuardStrips.Hall.Relief
universe u v
variable {α : Type u} {β : Type v}
variable {xs : List α} {ys : List β} {R : α → β → Prop}
variable {P : α → Prop} {F G : α → β} {c : α → Nat}

structure Palette (xs : List α) (ys : List β) (R : α → β → Prop)
    (c : α → Nat) (G : α → β) : Prop where
  pay : ∀ x ∈ xs, G x ∈ ys ∧ R x (G x)
  inj : ∀ x ∈ xs, ∀ w ∈ xs, G x = G w → c x = c w → x=w

def priority (xs : List α) (P : α → Prop) (F G : α → β) (c : α → Nat) (x : α) :=
  ∃ z ∈ xs, P z ∧ F z = G x ∧ c z = c x

open Classical in
noncomputable def rank (xs : List α) (P : α → Prop) (F G : α → β)
    (c : α → Nat) (x : α) :=
  if priority xs P F G c x then 0 else c x + 1

def Keep (xs : List α) (P : α → Prop) (F G : α → β) (c : α → Nat) (x : α) :=
  ∀ w ∈ xs, G w = G x → rank xs P F G c x ≤ rank xs P F G c w

theorem tie (m : Route xs ys R P F) {x w : α} (e : G x = G w)
    (d : rank xs P F G c x = rank xs P F G c w) : c x=c w := by
  unfold rank at d
  split at d <;> split at d
  · rename_i a b
    obtain ⟨i,mi,p,l,s⟩ := a
    obtain ⟨j,mj,q,u,t⟩ := b
    have eq := m.inj i mi p j mj q (l.trans (e.trans u.symm))
    exact s.symm.trans ((congrArg c eq).trans t)
  all_goals omega

theorem retain (m : Route xs ys R P F) (a : Palette xs ys R c G) :
    Route xs ys R (Keep xs P F G c) G := by
  refine ⟨fun x h _ => a.pay x h,?_⟩
  intro x hx p z hz q e
  exact a.inj x hx z hz e (tie m e (Nat.le_antisymm (p z hz e.symm) (q x hx e)))

theorem lower {x : α} (k : ¬Keep xs P F G c x) :
    ∃ w ∈ xs, G w=G x ∧ rank xs P F G c w < rank xs P F G c x := by
  apply Classical.byContradiction
  intro no
  exact k (fun w h e => Nat.le_of_not_gt (fun lt => no ⟨w,h,e,lt⟩))

theorem different {x z : α} (k : ¬Keep xs P F G c x)
    (mz : z ∈ xs) (p : P z) (e : F z = G x) : c x ≠ c z := by
  intro eq
  have fav : priority xs P F G c x := ⟨z,mz,p,e,eq.symm⟩
  exact k (fun _ _ _ => by rw [rank,ite_eq_left fav]; exact Nat.zero_le _)

/-- Two losses at one hole require three different original users.
In particular this cannot happen at a two-colour interface. -/
theorem three (a : Palette xs ys R c G) {x z : α}
    (mx : x ∈ xs) (kx : ¬Keep xs P F G c x)
    (mz : z ∈ xs) (kz : ¬Keep xs P F G c z)
    (d : x≠z) (e : G x=G z) :
    c x≠c z ∧ ∃ w ∈ xs, G w=G x ∧ c w ≠ c x ∧ c w ≠ c z := by
  refine ⟨fun h => d (a.inj _ mx _ mz e h),?_⟩
  obtain ⟨w,mw,eq,ux,uz⟩ : ∃ w ∈ xs, G w=G x ∧
      rank xs P F G c w < rank xs P F G c x ∧ rank xs P F G c w < rank xs P F G c z := by
    by_cases h : rank xs P F G c x ≤ rank xs P F G c z
    · obtain ⟨w,m,eq,u⟩ := lower kx
      exact ⟨w,m,eq,u,Nat.lt_of_lt_of_le u h⟩
    · obtain ⟨w,m,eq,u⟩ := lower kz
      exact ⟨w,m,eq.trans e.symm,Nat.lt_trans u (Nat.lt_of_not_ge h),u⟩
  exact ⟨w,mw,eq,fun h => (Nat.ne_of_lt ux) (congrArg _ (a.inj _ mw _ mx eq h)),
    fun h => (Nat.ne_of_lt uz) (congrArg _ (a.inj _ mw _ mz (eq.trans e) h))⟩

structure Bill (xs : List α) (R : α → β → Prop) (P : α → Prop)
    (F G : α → β) (c : α → Nat) (r x : α) : Prop where
  mem : x ∈ xs
  thread : Thread xs P F (Keep xs P F G c) G r x
  hit : Reach xs R P F r x
  discarded : ¬Keep xs P F G c x
  conflict : ∃ w ∈ xs, G w = G x ∧ c w ≠ c x
  occupied : ∃ z ∈ xs, Reach xs R P F r z ∧ P z ∧ F z = G x ∧ c x ≠ c z

/-- Inject all losses, for any terminal assignment and any set of
comparison injections, into pairs (hole, discarded colour). -/
theorem charge (t : Terminal xs ys R P F) (a : Palette xs ys R c G)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    ∃ L : α → α, (∀ r ∈ xs, ¬P r → Bill xs R P F G c r (L r)) ∧
      ∀ r ∈ xs, ¬P r → ∀ q ∈ xs, ¬P q → G (L r) = G (L q) → c (L r) = c (L q) → r=q := by
  obtain ⟨L,h,i⟩ := t.threads hx hy (retain t.toRoute a)
  refine ⟨L,?_,?_⟩
  · intro r hr np
    obtain ⟨mx,u,k,d⟩ := h r hr np
    refine ⟨mx,u,d,k,?_,?_⟩
    · obtain ⟨w,mw,eq,b⟩ := lower k
      exact ⟨w,mw,eq,fun ce => Nat.ne_of_lt b (congrArg _ (a.inj _ mw _ mx eq ce))⟩
    · obtain ⟨m,e⟩ := a.pay _ mx
      have s : Used xs P F (G (L r)) :=
        Classical.byContradiction (fun free => t.stuck r hr np
          ⟨G (L r),m,⟨L r,mx,d,e⟩,free⟩)
      obtain ⟨z,mz,p,b⟩ := s
      exact ⟨z,mz,.next d mz p (b.symm ▸ e),p,b,different k mz p b⟩
  · exact fun r hr u q hq v e b => i r hr u q hq v
      (a.inj _ (h r hr u).1 _ (h q hq v).1 e b)

end GuardStrips.Hall.Relief
