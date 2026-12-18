import GuardStrips.CornerFlow

/-! # A limitation of the local density method

No translation-invariant divergence potential on the indicated overlap
states can both certify density 3/5 on every lawful window and have zero
residual on the regular NW corner of the repaired square. Potentials are
arbitrary signed integers, including scaled rational certificates.
-/
namespace GuardStrips.CornerDual
open Rigid

/-- K times the density bound, after redistribution through horizontal
and vertical overlaps. The two potential functions are independent. -/
def residual (K : Int) (base : Nat) (pop : Nat → Nat) (F G : Nat → Int) (z : Nat) :=
  ((base : Int) - (pop z : Int))*K + F (right z) + G (bottom z) - F (left z) - G (top z)

private theorem sum_perm {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem balance (F G : Nat → Int) :
    ((P.map left).map F).sum + ((N.map right).map F).sum =
      ((P.map right).map F).sum + ((N.map left).map F).sum ∧
    ((P.map top).map G).sum + ((N.map bottom).map G).sum =
      ((P.map bottom).map G).sum + ((N.map top).map G).sum := by
  simpa only [List.map_append,List.sum_append] using
    And.intro (sum_perm (horizontal.map F)) (sum_perm (vertical.map G))

private theorem formula (K : Int) (base : Nat) (pop : Nat → Nat) (F G : Nat → Int)
    (xs : List Nat) :
    (xs.map (residual K base pop F G)).sum =
      ((xs.length : Int) * base - ((xs.map pop).sum : Nat))*K +
      ((xs.map right).map F).sum + ((xs.map bottom).map G).sum -
      ((xs.map left).map F).sum - ((xs.map top).map G).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    unfold residual
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.sub_mul]
    omega

theorem nonneg (s : Nat → Int) (ok : ∀ z, Valid z → 0 ≤ s z) :
    0 ≤ (P.map s).sum := by
  have h (a : List Nat) (ha : a ⊆ P) : 0 ≤ (a.map s).sum := by
    induction a with
    | nil => exact Int.le_refl _
    | cons z zs ih =>
      rw [List.map_cons,List.sum_cons]
      exact Int.add_nonneg (ok z (valid z (List.mem_append.mpr (.inl (ha (by simp))))))
        (ih (fun _ h => ha (List.mem_cons_of_mem _ h)))
  exact h P (fun _ e => e)

/-- The exact weighted obstruction: unit coefficients, no numerical LP
assumptions whatsoever. -/
theorem signed5 (K : Int) (F G : Nat → Int) :
    (N.map (residual K 15 cells5 F G)).sum =
      (P.map (residual K 15 cells5 F G)).sum + 10*K := by
  obtain ⟨a,b,c,d,_,_⟩ := populations
  rw [formula,formula,a,b,c,d]
  have := balance F G
  omega

theorem signed4 (K : Int) (F G : Nat → Int) :
    (N.map (residual K 12 cells4 F G)).sum =
      (P.map (residual K 12 cells4 F G)).sum + 8*K := by
  obtain ⟨a,b,_,_,c,d⟩ := populations
  rw [formula,formula,a,b,c,d]
  have := balance F G
  omega

abbrev slack5 (K : Int) (F G : Nat → Int) := residual K 15 cells5 F G

theorem gap5 (K : Int) (F G : Nat → Int)
    (ok : ∀ z, Valid z → 0 ≤ slack5 K F G z) :
    10*K ≤ (N.map (slack5 K F G)).sum := by
  have := nonneg _ ok
  unfold slack5 at *
  rw [signed5]
  omega

abbrev Across := Nat → Nat → Nat → Nat → Int
abbrev Down := Nat → Nat → Nat → Int

/-- Exactly the arguments of Rigid.F and Rigid.G on a 4-by-5 window,
but without a restriction to nonnegative coefficients or a fixed K. -/
def slack4 (K : Int) (F : Across) (G : Down) (t : Tile) : Int :=
  (12 - (cells t : Int))*K +
    F (t.a/2) (t.b/2) (t.c/2) (t.d/2) + G t.b t.c t.d -
    F (t.a%16) (t.b%16) (t.c%16) (t.d%16) - G t.a t.b t.c

private def slim (F : Across) (z : Nat) := F (z%16) (z/16%16) (z/256%16) (z/4096%16)
private def short (G : Down) (z : Nat) := G (z%32) (z/32%32) (z/1024%32)

private theorem unpack (F : Across) (a b c d e : Nat) (ha : a<16) (hb : b<16)
    (hc : c<16) (hd : d<16) :
    slim F (a+16*(b+16*(c+16*(d+16*e)))) = F a b c d := by
  unfold slim
  congr 1 <;> omega

private theorem slim_col (F : Across) (z : Nat) :
    slim F (col z) = F (z%16) (z/32%16) (z/1024%16) (z/32768%16) :=
  unpack F _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

private theorem project (K : Int) (F : Across) (G : Down) (z : Nat) :
    slack4 K F G (tile z) = residual K 12 cells4 (slim F) (short G) z := by
  unfold slack4 residual cells4 short left right top bottom tile
  simp only [slim_col]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1 <;> omega
      · congr 1 <;> omega
    · congr 1 <;> omega
  · congr 1 <;> omega

theorem gap4 (K : Int) (F : Across) (G : Down)
    (ok : ∀ t, Rigid.Valid t → 0 ≤ slack4 K F G t) :
    8*K ≤ (N.map fun z => slack4 K F G (tile z)).sum := by
  have ok' (z : Nat) (h : Valid z) : 0 ≤ residual K 12 cells4 (slim F) (short G) z := by
    rw [← project]
    exact ok _ h.2.1
  simp only [project]
  rw [signed4]
  have := nonneg _ ok'
  omega

theorem witness (s : Nat → Int) (K : Int) (h : K ≤ (N.map s).sum) :
    ∃ p ∈ source, K ≤ 37*s (nw p) := by
  apply Classical.byContradiction
  intro bad
  have low (p : Nat × Nat) (hp : p ∈ source) : 37*s (nw p) ≤ K-1 := by
    have : ¬K ≤ 37*s (nw p) := fun e => bad ⟨p,hp,e⟩
    omega
  have bound (xs : List (Nat × Nat)) (sub : xs ⊆ source) :
      37*((xs.map nw).map s).sum ≤ (xs.length : Int)*(K-1) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have := low p (sub (by simp))
      simp only [List.length_cons,List.map_cons,List.sum_cons,
        Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
  have b := bound source (fun _ h => h)
  rw [source_exact,source_size] at b
  omega

/-- No valid potential can be tight throughout even this small regular
part of the NW corner. The witness is one of 37 specified windows. -/
theorem peak5 (K : Int) (F G : Nat → Int)
    (ok : ∀ z, Valid z → 0 ≤ slack5 K F G z) :
    ∃ p ∈ source, 10*K ≤ 37*slack5 K F G (nw p) :=
  witness _ _ (gap5 K F G ok)

theorem peak4 (K : Int) (F : Across) (G : Down)
    (ok : ∀ t, Rigid.Valid t → 0 ≤ slack4 K F G t) :
    ∃ p ∈ source, 8*K ≤ 37*slack4 K F G (tile (nw p)) :=
  witness (fun z => slack4 K F G (tile z)) _ (gap4 K F G ok)

theorem obstruction5 (K : Int) (pos : 0 < K) (F G : Nat → Int)
    (ok : ∀ z, Valid z → 0 ≤ slack5 K F G z) :
    ¬∀ x y, 12 ≤ x → x ≤ 24 → 12 ≤ y → y ≤ 21 → slack5 K F G (nw (x,y)) = 0 := by
  intro tight
  obtain ⟨⟨x,y⟩,h,b⟩ := peak5 K F G ok
  obtain ⟨l,r,t,d⟩ := source_inside _ h
  rw [tight x y l r t d] at b
  omega

theorem obstruction4 (K : Int) (pos : 0 < K) (F : Across) (G : Down)
    (ok : ∀ t, Rigid.Valid t → 0 ≤ slack4 K F G t) :
    ¬∀ x y, 12 ≤ x → x ≤ 24 → 12 ≤ y → y ≤ 21 → slack4 K F G (tile (nw (x,y))) = 0 := by
  intro tight
  obtain ⟨⟨x,y⟩,h,b⟩ := peak4 K F G ok
  obtain ⟨l,r,t,d⟩ := source_inside _ h
  rw [tight x y l r t d] at b
  omega

end GuardStrips.CornerDual
