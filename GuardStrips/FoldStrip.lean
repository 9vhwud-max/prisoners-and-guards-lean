import GuardStrips.FoldRate

/-! # Exact diagonal-period comparison at arbitrary width

Record one representative of every phase in the strip. The finite
cut used to encode them need not be legal: it is the periodic
superposition, rather than the cut, which passes the window tests. -/
namespace GuardStrips.SquareHall.Fold.Strip
open Rings Hall
set_option maxHeartbeats 1800000

def size (w : Nat) := 2*w+100

def ring (w : Nat) (p : Point) : Prop :=
  12 ≤ min p.1 p.2 ∧ min p.1 p.2 < 22 ∧ p.1 ≤ p.2+w ∧ p.2 ≤ p.1+w

instance (w : Nat) (p : Point) : Decidable (ring w p) := by unfold ring;infer_instance

def edit (w : Nat) (u : Field) : Field := fun x y =>
  if ring w (x,y) then u x y else reference (size w) x y

structure Law (w : Nat) (u : Field) : Prop where
  bin : ∀ x y, u x y ≤ 1
  period : ∀ x y k, u (x+10*k) (y+10*k) = u x y
  outside : ∀ x y, x>y+w ∨ y>x+w → u x y = template x y
  law : ∀ x y, 1≤x → 1≤y → check u (x,y)

variable {w : Nat} {u : Field} {p q : Point}

theorem mem_ring (m : p ∈ changeSet (size w) (edit w u) (reference (size w))) :
    ring w p := by
  apply Classical.byContradiction
  intro no
  have eq : edit w u p.1 p.2 = reference (size w) p.1 p.2 := ite_eq_right no
  rcases List.mem_append.mp m with a|a
  · obtain ⟨_,_,x,y⟩ := extras_mem.mp a
    omega
  obtain ⟨_,_,x,y⟩ := holes_mem.mp a
  omega

theorem ring_NW (h : ring w p) : NW (size w) p := by
  unfold ring at h
  unfold NW size
  omega

theorem ring_ref (h : ring w p) : reference (size w) p.1 p.2 = template p.1 p.2 := by
  have a := ring_NW h
  unfold NW at a
  exact nw_reference (by omega) (by omega)

theorem ring_edit (h : ring w p) : edit w u p.1 p.2 = u p.1 p.2 := ite_eq_left h

theorem support (w : Nat) (u : Field) :
    ∀ p ∈ changeSet (size w) (edit w u) (reference (size w)), NW (size w) p :=
  fun _ m => ring_NW (mem_ring m)

theorem distinct (a : ring w p) (b : ring w q) : ¬later p q := by
  rintro ⟨t,h,x,y⟩
  unfold ring at a b
  omega

theorem unique (w : Nat) (u : Field) :
    Unique (size w) (edit w u) (fun _ => True) := by
  intro a ma _ p mp _
  exact distinct (w:=w) (mem_ring (List.mem_append.mpr (.inl ma)))
    (mem_ring (List.mem_append.mpr (.inl mp)))

theorem representative (h : q.1 ≤ q.2+w ∧ q.2 ≤ q.1+w) :
    ∃ a, ring w a ∧ phase a = phase q := by
  let m := min q.1 q.2
  let t := 12 + (m+8)%10
  refine ⟨(q.1-m+t,q.2-m+t),?_⟩
  simp only [ring,phase,Prod.mk.injEq,t,m]
  omega

theorem Law.agree (h : Law w u) (eq : phase p = phase q) :
    u p.1 p.2 = u q.1 q.2 := by
  rcases phase_iff.mp eq with rfl|⟨k,_,x,y⟩|⟨k,_,x,y⟩
  · rfl
  · rw [x,y,h.period]
  rw [x,y,h.period]

/-- Pointwise majorisation holds even away from tested centres. -/
theorem pattern_le (h : Law w u) (q : Point) :
    pattern (size w) (edit w u) (fun _ => True) q.1 q.2 ≤ u q.1 q.2 := by
  simp only [pattern,Prod.eta]
  split
  · exact Nat.zero_le _
  rename_i kept
  split
  · rename_i add
    obtain ⟨a,m,_,e⟩ := add
    have r := mem_ring (List.mem_append.mpr (.inl m))
    rw [← h.agree e,← ring_edit (u:=u) r]
    exact Nat.le_of_eq (extras_mem.mp m).2.2.1.symm
  by_cases far : q.1>q.2+w ∨ q.2>q.1+w
  · exact Nat.le_of_eq (h.outside _ _ far).symm
  obtain ⟨a,r,e⟩ := representative (q:=q) (w:=w) (by omega)
  rw [← h.agree e,← template_phase e,← ring_ref r]
  have m : a ∈ cells (size w) := zone_mem (inner (ring_NW r))
  obtain ⟨x,y⟩ := cells_mem.mp m
  have cap : reference (size w) a.1 a.2 ≤ 1 :=
    bit (BandRepair.repaired_legal _ (by unfold size;omega)) x y
  apply Nat.le_of_not_gt
  intro bad
  exact kept ⟨a,holes_mem.mpr ⟨x,y,by omega,(ring_edit r).trans (by omega)⟩,e⟩

theorem admissible (h : Law w u) : Admissible (size w) (edit w u) (fun _ => True) := by
  intro p m _ z near
  have loc := support w u p (List.mem_append.mpr (.inl m))
  unfold NW at loc
  unfold sees at near
  have ok : check u z := h.law _ _ (by omega) (by omega)
  let a := fun i j => pattern (size w) (edit w u) (fun _ => True) (z.1+i-1) (z.2+j-1)
  let b := fun i j => u (z.1+i-1) (z.2+j-1)
  have le (i j : Nat) : a i j ≤ b i j := pattern_le h (z.1+i-1,z.2+j-1)
  have r : around a ≤ around b := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact le _ _
  have c := le 1 1
  change test 8 b at ok
  change test 8 a
  unfold test at ok ⊢
  omega

/-- One diagonal period, with each phase represented exactly once. -/
def population (w : Nat) (u : Field) :=
  ((cells (size w)).map fun p => if ring w p then u p.1 p.2 else 0).sum

theorem population_balance (h : Law w u) :
    population w u + (minus (size w) (edit w u)).length =
      population w template + (plus (size w) (edit w u)).length := by
  unfold population minus plus holes extras
  generalize cells (size w) = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true_eq]
    by_cases r : ring w p
    · have m := cells_mem.mp (zone_mem (inner (ring_NW r)))
      have cap : reference (size w) p.1 p.2 ≤ 1 :=
        bit (BandRepair.repaired_legal _ (by unfold size;omega)) m.1 m.2
      have a := h.bin p.1 p.2
      have b := ring_ref r
      have c := ring_edit (u:=u) r
      simp only [ite_eq_left r]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · have c : edit w u p.1 p.2 = reference (size w) p.1 p.2 := ite_eq_right r
      simp only [ite_eq_right r]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem upper (h : Law w u) : population w u ≤ population w template := by
  have a := capacity (by unfold size;omega) (support w u) (unique w u) (admissible h)
  rw [count_true] at a
  have c := population_balance h
  omega

end GuardStrips.SquareHall.Fold.Strip
