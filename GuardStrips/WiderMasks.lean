import GuardStrips.Best

/-!
Bit-parallel maximization with an exact test for ties.

A feasible predecessor i of value (s,true) marks bit 2i in bucket s.
For (s,false) it also marks 2i+1. A filter admits or rejects the pair
of bits together. After filtering, a nonempty bucket is unique iff it
is a power of two. Buckets are formed once per middle column and reused
over every possible next column; no cubic transition tensor is stored.
-/

namespace GuardStrips.Wider
variable {n : Nat}

def marks (q : Bool) (i : Nat) : Nat :=
  if q then 2^(2*i) else 2^(2*i) ||| 2^(2*i+1)

def paint (f : Fin n → Option Bool) : Nat :=
  (List.finRange n).foldr (fun i m =>
    match f i with
    | none => m
    | some q => marks q i.val ||| m) 0

def slot (i : Fin n) (q : Bool) (j : Nat) : Prop :=
  j = 2*i.val ∨ (j = 2*i.val+1 ∧ q = false)

theorem paint_iff (f : Fin n → Option Bool) (j : Nat) :
    (paint f).testBit j = true ↔ ∃ i q, f i = some q ∧ slot i q j := by
  let act (i : Fin n) (m : Nat) :=
    match f i with
    | none => m
    | some q => marks q i.val ||| m
  have h (l : List (Fin n)) : (l.foldr act 0).testBit j = true ↔
      ∃ i ∈ l, ∃ q, f i = some q ∧ slot i q j := by
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.foldr_cons]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      cases e : f i with
      | none => simp [act, e, ih]
      | some q =>
        have acti (x : Nat) : act i x = marks q i.val ||| x := by simp [act,e]
        rw [acti,Nat.testBit_or,Bool.or_eq_true,ih]
        apply or_congr_left
        cases q <;> simp [marks,Nat.testBit_two_pow,slot] <;> omega
  simpa [paint, act] using h (List.finRange n)

def permit (g : Fin n → Bool) : Nat :=
  paint fun i => if g i then some false else none

theorem permit_iff (g : Fin n → Bool) (j : Nat) :
    (permit g).testBit j = true ↔ ∃ i, g i = true ∧ slot i false j := by
  rw [permit,paint_iff]
  apply exists_congr
  intro i
  cases g i <;> simp

theorem same {i k : Fin n} {q r : Bool} {j : Nat}
    (a : slot i q j) (b : slot k r j) : i = k := by
  apply Fin.ext
  unfold slot at *
  omega

/-- One table entry gives rise to zero, one, or two distinct witnesses.
Represent a witness by (its score, its bit index). -/
def atIndex (f : Fin n → Best) (i : Fin n) (x : Nat × Nat) : Prop :=
  ∃ q, f i = some (x.1,q) ∧ slot i q x.2

theorem index_spec (f : Fin n → Best) (i : Fin n) :
    Describes Prod.fst (atIndex f i) (f i) := by
  cases e : f i with
  | none => simp [Describes, atIndex, e]
  | some v =>
    obtain ⟨s,u⟩ := v
    refine ⟨?_, (s,2*i.val), ⟨u,e,Or.inl rfl⟩, rfl, ?_⟩
    · rintro x ⟨q,h,_⟩
      rw [e] at h
      exact Nat.le_of_eq (Prod.mk.inj (Option.some.inj h)).1.symm
    · constructor
      · rintro r x ⟨q,h,t⟩ hx
        rw [e] at h
        have he := Prod.mk.inj (Option.some.inj h)
        exact Prod.ext hx (t.resolve_right (by simp [← he.2, r]))
      · intro unique
        cases u with
        | true => rfl
        | false =>
          have bad := unique (s,2*i.val+1) ⟨false,e,Or.inr ⟨rfl,rfl⟩⟩ rfl
          have := Prod.mk.inj bad
          omega

theorem determined {α : Type} {w : α → Nat} {p : α → Prop} {x y : Best}
    (a : Describes w p x) (b : Describes w p y) : x = y := by
  match x, y with
  | none, none => rfl
  | none, some (_,_) => exact (a _ b.2.choose_spec.1).elim
  | some (_,_), none => exact (b _ a.2.choose_spec.1).elim
  | some (s,u), some (t,v) =>
    obtain ⟨us, i, hi, si, iu⟩ := a
    obtain ⟨ut, j, hj, sj, jv⟩ := b
    have eq : s = t := Nat.le_antisymm (si ▸ ut i hi) (sj ▸ us j hj)
    rw [← eq] at sj jv ⊢
    have uv : u = v := by
      apply Bool.eq_iff_iff.mpr
      rw [iu,jv]
      constructor
      · intro h k hk sk
        exact (h k hk sk).trans (h j hj sj).symm
      · intro h k hk sk
        exact (h k hk sk).trans (h i hi si).symm
    rw [uv]

def bucket (s m : Nat) : Best :=
  if m = 0 then none else some (s, decide (m = 2^m.log2))

theorem bucket_spec (s m : Nat) :
    Describes Prod.fst (fun x : Nat × Nat => x.1 = s ∧ m.testBit x.2 = true) (bucket s m) := by
  unfold bucket
  split
  · rename_i z; simp [Describes,z]
  · rename_i nz
    refine ⟨fun _ p => Nat.le_of_eq p.1, (s,m.log2), ⟨rfl,Nat.testBit_log2 nz⟩,
      rfl, ?_⟩
    rw [decide_eq_true_eq]
    constructor
    · rintro h ⟨t,i⟩ ⟨a,b⟩ _
      rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at b
      exact Prod.ext a b.symm
    · intro u
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_two_pow]
      by_cases p : m.testBit j = true
      · have e := (Prod.mk.inj (u (s,j) ⟨rfl,p⟩ rfl)).2
        simp [p,e.symm]
      · have ne : m.log2 ≠ j := fun e => p (e ▸ Nat.testBit_log2 nz)
        simp [p,ne]

def distinct (xs : List Nat) : List Nat :=
  xs.foldr (fun s t => if s ∈ t then t else s :: t) []

theorem distinct_ok (xs : List Nat) :
    (distinct xs).Nodup ∧ ∀ s, s ∈ distinct xs ↔ s ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    change (if x ∈ distinct xs then distinct xs else x :: distinct xs).Nodup ∧
      ∀ s, s ∈ (if x ∈ distinct xs then distinct xs else x :: distinct xs) ↔ s ∈ x :: xs
    split
    · rename_i h
      refine ⟨ih.1, fun s => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun a => a.elim (fun e => e.symm ▸ (ih.2 _).mp h) id⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption, ih.1⟩, by simp [ih.2]⟩

def levels (f : Fin n → Best) : List Nat :=
  distinct ((List.finRange n).filterMap fun i => (f i).map Prod.fst)

def bag (f : Fin n → Best) (s : Nat) : Nat :=
  paint fun i => match f i with
    | none => none
    | some (t,q) => if t = s then some q else none

theorem bag_iff (f : Fin n → Best) (s j : Nat) :
    (bag f s).testBit j = true ↔ ∃ i, atIndex f i (s,j) := by
  rw [bag, paint_iff]
  apply exists_congr
  intro i
  cases e : f i with
  | none => simp [atIndex,e]
  | some v =>
    obtain ⟨t,q⟩ := v
    by_cases eq : t = s <;> simp [atIndex,e,eq]

abbrev Bins := List (Nat × Nat)

def bins (f : Fin n → Best) : Bins := (levels f).map fun s => (s, bag f s)

def pick (xs : Bins) (m : Nat) : Best := collect xs fun x => bucket x.1 (x.2 &&& m)

theorem pick_eq {f : Fin n → Best} {m : Nat} {g : Fin n → Bool} (hm : m = permit g) :
    pick (bins f) m = choose n (fun i => if g i then f i else none) := by
  subst m
  have map (l : List Nat) :
      pick (l.map fun s => (s, bag f s)) (permit g) =
      collect l (fun s => bucket s (bag f s &&& permit g)) := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      simp only [pick,collect,List.map_cons,List.foldr_cons] at *
      rw [ih]
  rw [bins,map]
  have left := collect_spec (is := levels f) (w := Prod.fst)
    (A := fun s (x : Nat × Nat) => x.1 = s ∧ (bag f s &&& permit g).testBit x.2 = true)
    (distinct_ok _).1 (fun s => bucket_spec s _)
    (fun _ _ _ p q => p.1.symm.trans q.1)
  have right := choose_spec (w := Prod.fst)
    (A := fun i x => g i = true ∧ atIndex f i x)
    (fun i => (index_spec f i).restrict (g i))
    (fun _ _ _ ⟨_,_,_,p⟩ ⟨_,_,_,q⟩ => same p q)
  refine determined (left.congr ?_) right
  rintro ⟨s,j⟩
  simp only [Nat.testBit_and, Bool.and_eq_true,bag_iff,permit_iff]
  constructor
  · rintro ⟨_,_,rfl,⟨i,u,h,p⟩,⟨k,v,q⟩⟩
    have e := same p q
    subst k
    exact ⟨i,v,u,h,p⟩
  · rintro ⟨i,v,u,h,p⟩
    have hs : s ∈ levels f := by
      rw [levels,(distinct_ok _).2,List.mem_filterMap]
      exact ⟨i,List.mem_finRange i,by simp [h]⟩
    exact ⟨s,hs,rfl,⟨i,u,h,p⟩,⟨i,v,by rcases p with h | ⟨h,_⟩; exact .inl h; exact .inr ⟨h,rfl⟩⟩⟩

end GuardStrips.Wider
