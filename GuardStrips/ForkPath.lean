import Std

/-! A finite two-colour obstruction, with no decision procedure or
external SAT certificate in the trusted base. A loop forces a colour.
For a pair prohibited on side i, taking either endpoint on i forces the
other to the opposite side. -/
namespace GuardStrips.Fork

variable {α : Type} {P : Bool → α → α → Prop}

abbrev Lit (α : Type) := Bool × α

def opp (s : Lit α) : Lit α := (!s.1, s.2)
@[simp] theorem opp_opp (s : Lit α) : opp (opp s) = s := by simp [opp]

inductive Walk (P : Bool → α → α → Prop) : Lit α → Lit α → Prop where
  | stay (s) : Walk P s s
  | step {s i x y} : Walk P s (i,x) → P i x y → Walk P s (!i,y)

namespace Walk
variable {a b c : Lit α}

theorem join (u : Walk P a b) (v : Walk P b c) : Walk P a c := by
  induction v with
  | stay => exact u
  | step _ e ih => exact .step ih e

theorem back (sym : ∀ i x y, P i x y → P i y x) (u : Walk P a b) :
    Walk P (opp b) (opp a) := by
  induction u with
  | stay => exact .stay _
  | @step i x y _ e ih =>
    have h : Walk P (i,y) (!i,x) := .step (.stay _) (sym _ _ _ e)
    exact join (by simpa only [opp,Bool.not_not] using h : Walk P (opp (!i,y)) (opp (i,x))) ih

theorem origin (u : Walk P a b) (diff : a ≠ b) : ∃ y, P a.1 a.2 y := by
  induction u with
  | stay => exact False.elim (diff rfl)
  | @step i x y _ e ih =>
    by_cases k : a = (i,x)
    · subst a; exact ⟨y,e⟩
    exact ih k

end Walk

def Split (P : Bool → α → α → Prop) (x : α) : Prop :=
  Walk P (true,x) (false,x) ∧ Walk P (false,x) (true,x)

structure Closed (P : Bool → α → α → Prop) (U : Lit α → Prop) : Prop where
  stable : ∀ a b, U a → Walk P a b → U b
  sound : ∀ a, U a → ¬U (opp a)

private theorem extend (sym : ∀ i x y, P i x y → P i y x) {U : Lit α → Prop}
    (ok : Closed P U) (a : Lit α) (old : ¬U (opp a)) (free : ¬Walk P a (opp a)) :
    Closed P (fun b => U b ∨ Walk P a b) := by
  constructor
  · rintro b c (h|h) e
    · exact .inl (ok.stable b c h e)
    exact .inr (h.join e)
  · rintro b (h|h) (g|g)
    · exact ok.sound b h g
    · have e := g.back sym
      rw [opp_opp] at e
      exact old (ok.stable _ _ h e)
    · exact old (ok.stable _ _ g (h.back sym))
    · exact free (g.join (h.back sym))

theorem paint (sym : ∀ i x y, P i x y → P i y x) (no : ∀ x, ¬Split P x)
    (l : List α) : ∃ U, Closed P U ∧ ∀ x ∈ l, U (true,x) ∨ U (false,x) := by
  induction l with
  | nil => exact ⟨fun _ => False, ⟨by simp,by simp⟩,by simp⟩
  | cons x l ih =>
    obtain ⟨U,ok,h⟩ := ih
    by_cases done : U (true,x) ∨ U (false,x)
    · exact ⟨U,ok,by simpa only [List.forall_mem_cons] using And.intro done h⟩
    have a : ∃ i : Bool, ¬Walk P (i,x) (opp (i,x)) := by
      by_cases e : Walk P (true,x) (false,x)
      · exact ⟨false,fun b => no x ⟨e,b⟩⟩
      exact ⟨true,e⟩
    obtain ⟨i,e⟩ := a
    have old : ¬U (opp (i,x)) := by
      cases i
      · exact fun b => done (.inl b)
      · exact fun b => done (.inr b)
    refine ⟨_,extend sym ok _ old e,?_⟩
    simp only [List.forall_mem_cons]
    constructor
    · cases i
      · exact .inr (.inr (.stay _))
      exact .inl (.inr (.stay _))
    intro y m
    exact (h y m).elim (fun b => .inl (.inl b)) (fun b => .inr (.inl b))

theorem double (sym : ∀ i x y, P i x y → P i y x) (l : List α)
    (mem : ∀ i x y, P i x y → x ∈ l)
    (fail : ∀ g : α → Bool, ∃ i x y, P i x y ∧ g x = i ∧ g y = i) :
    ∃ x, Split P x := by
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨U,ok,h⟩ := paint sym (fun x p => bad ⟨x,p⟩) l
  let g := fun x => decide (U (true,x))
  have colour (x) (m : x ∈ l) (i) (e : g x = i) : U (i,x) := by
    subst i
    by_cases b : U (true,x)
    · simp [g,b]
    simpa [g,b] using (h x m).resolve_left b
  obtain ⟨i,x,y,p,a,b⟩ := fail g
  exact ok.sound (i,y) (colour y (mem _ _ _ (sym i x y p)) i b)
    (ok.stable (i,x) _ (colour x (mem _ _ _ p) i a) (.step (.stay _) p))

theorem consistent (g : α → Bool)
    (safe : ∀ i x y, P i x y → g x = i → g y ≠ i) (x : α) : ¬Split P x := by
  have follow {a b : Lit α} (w : Walk P a b) (start : g a.2 = a.1) :
      g b.2 = b.1 := by
    induction w with
    | stay => exact start
    | @step i u v _ e ih =>
      have h : g v ≠ i := safe i u v e ih
      change g v = !i
      cases i <;> cases z : g v <;> simp_all
  intro bad
  cases e : g x with
  | true => exact Bool.noConfusion (e.symm.trans (follow bad.1 e))
  | false => exact Bool.noConfusion (e.symm.trans (follow bad.2 e))

end GuardStrips.Fork
