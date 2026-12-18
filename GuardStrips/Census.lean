import GuardStrips.Exact

/-!
Exact multiplicities for the two-column transfer. The invariant records a
duplicate-free enumeration of the maximizers, not just a numerical bound.
The lists below occur only in propositions; the executable table stores no
witnesses.
-/

namespace GuardStrips.Exact

variable {α ι : Type}

/-- The optimum and cardinality of its entire fibre, or infeasibility. -/
def Enumerates (w : α → Nat) (P : α → Prop) : Entry → Prop
  | none => ∀ x, ¬ P x
  | some (n, u) =>
    (∀ x, P x → w x ≤ n) ∧
    ∃ xs : List α, xs.Nodup ∧ xs.length = u ∧ xs ≠ [] ∧
      ∀ x, x ∈ xs ↔ P x ∧ w x = n

variable {w : α → Nat} {P Q : α → Prop} {r s : Entry}

theorem Enumerates.congr (hr : Enumerates w P r) (e : ∀ x, P x ↔ Q x) :
    Enumerates w Q r :=
  (show P = Q from funext fun x => propext (e x)) ▸ hr

theorem Enumerates.restrict (hr : Enumerates w P r) (b : Bool) :
    Enumerates w (fun x => b = true ∧ P x) (if b then r else none) := by
  cases b
  · simp [Enumerates]
  · simpa using hr

/-- At a tie the two lists concatenate, with no common member because
the underlying feasible classes are disjoint. -/
theorem Enumerates.union (hr : Enumerates w P r) (hs : Enumerates w Q s)
    (disj : ∀ x, P x → Q x → False) :
    Enumerates w (fun x => P x ∨ Q x) (merge r s) := by
  match r, s with
  | none, _ =>
    exact hs.congr (fun x => by simp [show ¬ P x from hr x])
  | some (_, _), none =>
    exact hr.congr (fun x => by simp [show ¬ Q x from hs x])
  | some (n, u), some (m, v) =>
    obtain ⟨ub, xs, ndx, lx, nx, hx⟩ := hr
    obtain ⟨vb, ys, ndy, ly, ny, hy⟩ := hs
    simp only [merge]
    split
    · refine ⟨?_, xs, ndx, lx, nx, ?_⟩
      · intro z hz
        rcases hz with p | q
        · exact ub z p
        · have := vb z q; omega
      · intro z
        rw [hx]
        constructor
        · exact fun t => ⟨Or.inl t.1, t.2⟩
        · rintro ⟨p | q, e⟩
          · exact ⟨p, e⟩
          · have := vb z q; omega
    · split
      · refine ⟨?_, ys, ndy, ly, ny, ?_⟩
        · intro z hz
          rcases hz with p | q
          · have := ub z p; omega
          · exact vb z q
        · intro z
          rw [hy]
          constructor
          · exact fun t => ⟨Or.inr t.1, t.2⟩
          · rintro ⟨p | q, e⟩
            · have := ub z p; omega
            · exact ⟨q, e⟩
      · have same : m = n := by omega
        rw [same] at vb hy
        refine ⟨fun z hz => hz.elim (ub z) (vb z), xs ++ ys, ?_, ?_, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨ndx, ndy, ?_⟩
          rintro x px _ qy rfl
          exact disj x ((hx x).mp px).1 ((hy x).mp qy).1
        · rw [List.length_append, lx, ly]
        · exact fun e => nx (List.append_eq_nil_iff.mp e).1
        · intro z
          rw [List.mem_append, hx, hy, or_and_right]

theorem sumOver_spec {is : List ι} (nd : is.Nodup) {f : ι → Entry}
    {A : ι → α → Prop} (hf : ∀ i, Enumerates w (A i) (f i))
    (disj : ∀ i j x, A i x → A j x → i = j) :
    Enumerates w (fun x => ∃ i ∈ is, A i x) (sumOver is f) := by
  induction is with
  | nil => simp [sumOver, Enumerates]
  | cons i is ih =>
    obtain ⟨notin, tail⟩ := List.nodup_cons.mp nd
    refine ((hf i).union (ih tail) ?_).congr ?_
    · rintro x hi ⟨j, hj, ax⟩
      exact notin ((disj i j x hi ax).symm ▸ hj)
    · intro x
      simp [or_and_right, exists_or]

theorem pick_spec {n : Nat} {f : Fin n → Entry} {A : Fin n → α → Prop}
    (hf : ∀ i, Enumerates w (A i) (f i))
    (disj : ∀ i j x, A i x → A j x → i = j) :
    Enumerates w (fun x => ∃ i, A i x) (pick n f) :=
  (sumOver_spec (List.nodup_finRange n) hf disj).congr fun x => by simp

variable {h : Nat}

/-- Adding the last column gives a bijection of the two optimal fibres. -/
theorem prepend_spec {A : Board h → Prop} (hr : Enumerates score A r) (c : Col h) :
    Enumerates score (fun x => ∃ y, A y ∧ x = c :: y) (addScore (pop c) r) := by
  match r with
  | none =>
    rintro _ ⟨y, hy, _⟩
    exact hr y hy
  | some (s, u) =>
    obtain ⟨ub, xs, nd, len, ne, mem⟩ := hr
    refine ⟨?_, xs.map (c :: ·), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [score, Nat.add_comm]
      exact Nat.add_le_add_right (ub z hz) _
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun diff e => diff (List.cons.inj e).2) nd
    · rw [List.length_map, len]
    · exact fun e => ne (List.map_eq_nil_iff.mp e)
    · intro x
      rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨py, ey⟩ := (mem y).mp hy
        exact ⟨⟨y, py, rfl⟩, by simp [score, ey, Nat.add_comm]⟩
      · rintro ⟨⟨y, py, rfl⟩, e⟩
        rw [score, Nat.add_comm] at e
        exact ⟨y, (mem y).mpr ⟨py, Nat.add_right_cancel e⟩, rfl⟩

theorem table_spec (k : Nat) (a b : Col h) :
    Enumerates score (Pending k a b) (read (table h k) a b) := by
  induction k generalizing a b with
  | zero =>
    change Enumerates _ _ (read (start h) a b)
    rw [start, read_tab]
    have single : Enumerates score (fun x => x = [b,a]) (some (score [b,a], 1)) := by
      refine ⟨?_, [[b,a]], by simp, rfl, by simp, ?_⟩
      · rintro _ rfl; exact Nat.le_refl _
      · intro x
        simp only [List.mem_singleton]
        exact ⟨fun e => ⟨e, congrArg score e⟩, fun t => t.1⟩
    refine (single.restrict (good none a (some b))).congr ?_
    intro x
    constructor
    · rintro ⟨ok, rfl⟩
      exact ⟨[], rfl, rfl, ok, trivial⟩
    · rintro ⟨ys, rfl, len, ok⟩
      have e := List.length_eq_zero_iff.mp len
      subst ys
      exact ⟨ok.1, rfl⟩
  | succ k ih =>
    rw [table_succ, advance, read_tab]
    let A := fun (i : Col h) (x : Board h) =>
      good (some i) a (some b) = true ∧ Pending k i a x
    have disj : ∀ i j x, A i x → A j x → i = j :=
      fun _ _ _ u v => (heads u.2 v.2).1
    have hh := pick_spec (A := A)
      (fun i => (ih i a).restrict (good (some i) a (some b))) disj
    simp only [moves, read_tab, Vector.getElem_ofFn]
    exact (prepend_spec hh b).congr fun x => (pending_step k a b x).symm

theorem close_spec (h k : Nat) :
    Enumerates (score (h := h)) (Valid (k+2)) (close (table h k)) := by
  let A := fun (b a : Col h) (x : Board h) => good (some a) b none = true ∧ Pending k a b x
  have left (b : Col h) :=
    pick_spec (A := A b) (fun a => (table_spec k a b).restrict (good (some a) b none))
      (fun _ _ _ u v => (heads u.2 v.2).1)
  have disj : ∀ b c x, (∃ a, A b a x) → (∃ a, A c a x) → b = c := by
    rintro b c x ⟨a, _, u⟩ ⟨d, _, v⟩
    exact (heads u v).2
  exact (pick_spec left disj).congr fun x => (valid_iff k x).symm

/-- A computed entry certifies the score, attainment and exact count. -/
theorem census_of_close {h k s c : Nat} (e : close (table h k) = some (s,c)) :
    Census h (k+2) s c := by
  have hh := close_spec h k
  rw [e] at hh
  exact hh

end GuardStrips.Exact
