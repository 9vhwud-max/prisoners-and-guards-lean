import GuardStrips.FoldFormula

/-! # Local superposition tests certify the entire diagonal strip

At a centre seeing a projected insertion, move the whole window to
the corresponding source by a single diagonal translation. Elsewhere
the folded pattern is bounded by the template. -/
namespace GuardStrips.SquareHall.Fold
open Rings Hall
set_option maxHeartbeats 1200000

theorem pattern_binary (n : Nat) (f : Field) (s : Point → Prop) (x y : Nat) :
    pattern n f s x y ≤ 1 := by
  unfold pattern
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  exact (Strip.template_law 0).bin x y

variable {n : Nat} {f : Field} {s : Point → Prop} {p q z a : Point}

theorem pattern_phase (h : phase p = phase q) :
    pattern n f s p.1 p.2 = pattern n f s q.1 q.2 := by
  have e : erases n f p ↔ erases n f q := by unfold erases;rw [h]
  have i : inserts n f s p ↔ inserts n f s q := by unfold inserts;rw [h]
  simp only [pattern,Prod.eta,template_phase h]
  grind

theorem pattern_period (n : Nat) (f : Field) (s : Point → Prop) (x y k : Nat) :
    pattern n f s (x+10*k) (y+10*k) = pattern n f s x y :=
  pattern_phase (p:=(x+10*k,y+10*k)) (q:=(x,y)) (by simp only [phase,Prod.mk.injEq];omega)

theorem check_phase (xz : 1≤z.1) (yz : 1≤z.2) (xa : 1≤a.1) (ya : 1≤a.2)
    (eq : phase z = phase a) : check (pattern n f s) z ↔ check (pattern n f s) a := by
  unfold check
  apply iff_of_eq
  apply congrArg (test 8)
  funext i j
  apply pattern_phase (p:=(z.1+i-1,z.2+j-1)) (q:=(a.1+i-1,a.2+j-1))
  simp only [phase,Prod.mk.injEq] at eq ⊢
  omega

private theorem lift_centre (m : NW n p) (near : sees z q) (eq : phase p = phase q) :
    ∃ a, sees a p ∧ 1≤a.1 ∧ 1≤a.2 ∧ phase z = phase a := by
  unfold NW at m
  unfold sees at near
  rcases phase_iff.mp eq with e|⟨k,h,x,y⟩|⟨k,h,x,y⟩
  · subst q
    exact ⟨z,near,by omega,by omega,rfl⟩
  · refine ⟨(z.1+10*k,z.2+10*k),?_⟩
    simp only [sees,phase,Prod.mk.injEq]
    omega
  refine ⟨(z.1-10*k,z.2-10*k),?_⟩
  simp only [sees,phase,Prod.mk.injEq]
  omega

theorem global_iff (supp : ∀ p ∈ changeSet n f (reference n), NW n p) :
    Admissible n f s ↔ ∀ z : Point, 1≤z.1 → 1≤z.2 → check (pattern n f s) z := by
  constructor
  · intro h z x y
    by_cases hit : ∃ q, sees z q ∧ inserts n f s q
    · obtain ⟨q,near,p,mp,sp,e⟩ := hit
      have m := supp _ (List.mem_append.mpr (.inl mp))
      obtain ⟨a,t,i,j,u⟩ := lift_centre m near e
      exact (check_phase x y i j u).mpr (h p mp sp a t)
    let v := fun i j => pattern n f s (z.1+i-1) (z.2+j-1)
    let b := fun i j => template (z.1+i-1) (z.2+j-1)
    have le (i j : Nat) (hi : i≤2) (hj : j≤2) : v i j ≤ b i j := by
      have no : ¬inserts n f s (z.1+i-1,z.2+j-1) :=
        fun r => hit ⟨_,by simp only [sees];omega,r⟩
      unfold v pattern b
      split
      · exact Nat.zero_le _
      exact Nat.le_refl _
    have c := le 1 1 (by decide) (by decide)
    have cnt : around v ≤ around b := by
      unfold around
      repeat' first | apply Nat.add_le_add | exact le _ _ (by decide) (by decide)
    have old : test 8 b := (Strip.template_law 0).law _ _ x y
    change test 8 v
    unfold test at old ⊢
    omega
  intro all p mp _ z near
  have m := supp p (List.mem_append.mpr (.inl mp))
  unfold NW at m
  unfold sees at near
  exact all z (by omega) (by omega)

theorem pattern_outside (n : Nat) (f : Field) (s : Point → Prop) (x y : Nat)
    (far : x>y+n ∨ y>x+n) : pattern n f s x y = template x y := by
  have miss (p : Point) (m : p ∈ changeSet n f (reference n)) : phase p ≠ phase (x,y) := by
    have b := cells_mem.mp (change_mem m)
    intro eq
    simp only [phase,Prod.mk.injEq] at eq
    omega
  unfold pattern
  split
  · rename_i deleted
    obtain ⟨p,m,e⟩ := deleted
    exact False.elim (miss p (List.mem_append.mpr (.inr m)) e)
  split
  · rename_i inserted
    obtain ⟨p,m,_,e⟩ := inserted
    exact False.elim (miss p (List.mem_append.mpr (.inl m)) e)
  rfl

theorem strip_iff (supp : ∀ p ∈ changeSet n f (reference n), NW n p) :
    Admissible n f s ↔ Strip.Law n (pattern n f s) := by
  rw [global_iff supp]
  exact ⟨fun h => ⟨pattern_binary n f s,pattern_period n f s,pattern_outside n f s,
    fun x y => h (x,y)⟩,fun h z => h.law z.1 z.2⟩

end GuardStrips.SquareHall.Fold
