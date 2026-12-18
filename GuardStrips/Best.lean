import Std

/-!
A maximum over a disjoint family, with one bit to record uniqueness.
No finiteness assumptions on the underlying space of witnesses are needed.
-/

namespace GuardStrips

/-- `none` = no feasible witness; `some (s,u)` = score s, unique iff u. -/
abbrev Best := Option (Nat × Bool)

def combine : Best → Best → Best
  | none, y => y
  | x, none => x
  | some (n, u), some (m, v) =>
    if n > m then some (n, u) else if m > n then some (m, v) else some (n, false)

def shift (d : Nat) : Best → Best
  | none => none
  | some (s, u) => some (s + d, u)

theorem shift_comm (a b : Nat) (x : Best) :
    shift a (shift b x) = shift b (shift a x) := by
  match x with
  | none => rfl
  | some (s,u) => simp only [shift, Nat.add_right_comm s b a]

theorem shift_combine (d : Nat) (x y : Best) :
    combine (shift d x) (shift d y) = shift d (combine x y) := by
  match x, y with
  | none, _ => rfl
  | some (_, _), none => rfl
  | some (n, u), some (m, v) =>
    simp only [shift, combine, gt_iff_lt, Nat.add_lt_add_iff_right]
    split
    · rfl
    · split <;> rfl

variable {α ι : Type}

/-- A semantic characterization, including attainment and *both* directions
of the uniqueness test. -/
def Describes (w : α → Nat) (P : α → Prop) : Best → Prop
  | none => ∀ x, ¬ P x
  | some (n, u) =>
    (∀ x, P x → w x ≤ n) ∧
    ∃ x, P x ∧ w x = n ∧ (u = true ↔ ∀ y, P y → w y = n → y = x)

variable {w : α → Nat} {P Q : α → Prop} {r s : Best}

theorem Describes.congr (h : Describes w P r) (e : ∀ x, P x ↔ Q x) :
    Describes w Q r := (show P = Q from funext fun x => propext (e x)) ▸ h

theorem Describes.restrict (h : Describes w P r) (b : Bool) :
    Describes w (fun x => b = true ∧ P x) (if b then r else none) := by
  cases b
  · simp [Describes]
  · simpa using h

theorem Describes.union (hr : Describes w P r) (hs : Describes w Q s)
    (disj : ∀ x, P x → Q x → False) :
    Describes w (fun x => P x ∨ Q x) (combine r s) := by
  match r, s with
  | none, _ =>
    exact hs.congr (fun x => by simp [show ¬P x from hr x])
  | some (_, _), none =>
    exact hr.congr (fun x => by simp [show ¬Q x from hs x])
  | some (n, u), some (m, v) =>
    obtain ⟨ub, x, px, wx, ux⟩ := hr
    obtain ⟨vb, y, qy, wy, vy⟩ := hs
    simp only [combine]
    split
    · refine ⟨?_, x, Or.inl px, wx, ux.trans ?_⟩
      · intro z hz
        rcases hz with p | q
        · exact ub z p
        · have := vb z q; omega
      · constructor
        · intro hh z hz eq
          rcases hz with p | q
          · exact hh z p eq
          · have := vb z q; omega
        · exact fun hh z hz => hh z (.inl hz)
    · split
      · refine ⟨?_, y, Or.inr qy, wy, vy.trans ?_⟩
        · intro z hz
          rcases hz with p | q
          · have := ub z p; omega
          · exact vb z q
        · constructor
          · intro hh z hz eq
            rcases hz with p | q
            · have := ub z p; omega
            · exact hh z q eq
          · exact fun hh z hz => hh z (.inr hz)
      · have same : m = n := by omega
        rw [same] at vb wy
        refine ⟨fun z hz => hz.elim (ub z) (vb z), x, Or.inl px, wx, ?_⟩
        constructor
        · intro bad; contradiction
        · intro unique
          have e := unique y (.inr qy) wy
          exact False.elim (disj x px (e ▸ qy))

def collect (is : List ι) (f : ι → Best) : Best :=
  is.foldr (fun i v => combine (f i) v) none

theorem collect_shift (is : List ι) (f : ι → Best) (d : Nat) :
    collect is (fun i => shift d (f i)) = shift d (collect is f) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change combine _ (collect is _) = shift d (combine _ (collect is _))
    rw [ih, shift_combine]

theorem collect_spec {is : List ι} (nd : is.Nodup) {f : ι → Best}
    {A : ι → α → Prop} (hf : ∀ i, Describes w (A i) (f i))
    (disj : ∀ i j x, A i x → A j x → i = j) :
    Describes w (fun x => ∃ i ∈ is, A i x) (collect is f) := by
  induction is with
  | nil => simp [collect, Describes]
  | cons i is ih =>
    obtain ⟨notin, tail⟩ := List.nodup_cons.mp nd
    refine ((hf i).union (ih tail) ?_).congr ?_
    · rintro x hi ⟨j, hj, ax⟩
      exact notin ((disj i j x hi ax).symm ▸ hj)
    · intro x
      simp [or_and_right, exists_or]

def choose (n : Nat) (f : Fin n → Best) : Best := collect (List.finRange n) f

theorem choose_spec {n : Nat} {f : Fin n → Best} {A : Fin n → α → Prop}
    (hf : ∀ i, Describes w (A i) (f i))
    (disj : ∀ i j x, A i x → A j x → i = j) :
    Describes w (fun x => ∃ i, A i x) (choose n f) :=
  (collect_spec (List.nodup_finRange n) hf disj).congr fun x => by simp

theorem choose_shift {n : Nat} (f : Fin n → Best) (d : Nat) :
    choose n (fun i => shift d (f i)) = shift d (choose n f) :=
  collect_shift _ f d

end GuardStrips
