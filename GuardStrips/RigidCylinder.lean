import GuardStrips.Cylinder
import GuardStrips.Rigid
import GuardStrips.RigidLaw

/-!
# Rigidity of horizontal cylinders

Insert two alternating rows before every copy of a cylinder, in either
phase. Doubling the horizontal period accommodates both even and odd
circumferences. The two completions have the same total; when they attain
lattice density 3/5, vertical rigidity and the two-phase test both apply.
-/
namespace GuardStrips.Rigid

variable {f : Grid} {h L : Nat}

def withSeam (f : Grid) (h p : Nat) : Grid := fun i j =>
  let x := i%(h+2)
  if x<2 then (j+p)%2 else f (x-2) j

theorem withSeam.bin (cy : Cylinder f h L) (p : Nat) :
    Binary (withSeam f h p) := by
  intro i j
  simp only [withSeam]
  split
  · omega
  · exact cy.bin _ _

theorem withSeam.px (cy : Cylinder f h L) (p : Nat) :
    PX (withSeam f h p) (L+L) := by
  intro i j
  simp only [withSeam]
  split
  · omega
  · rw [← Nat.add_assoc j, cy.px, cy.px]

theorem withSeam.py (f : Grid) (h p : Nat) :
    PY (withSeam f h p) (h+2) := by
  intro i j
  simp [withSeam, Nat.add_mod_right]

theorem withSeam.alt (f : Grid) (h p i : Nat) (hi : i < 2) :
    withSeam f h p i = fun j => (j+p)%2 := by
  funext j
  simp only [withSeam, Nat.mod_eq_of_lt (show i<h+2 by omega), ite_eq_left hi]

theorem withSeam.core (f : Grid) (h p i : Nat) (hi : i < h) :
    withSeam f h p (i+2) = f i := by
  funext j
  simp [withSeam, Nat.mod_eq_of_lt (show i+2<h+2 by omega), show ¬i+2<2 by omega]

theorem withSeam.pattern (f : Grid) (h p i j : Nat) (hi : i<2) :
    mask (withSeam f h p) i j = 10+11*((j+p)%2) := by
  unfold mask
  simp only [alt f h p i hi]
  omega

theorem withSeam.hh (f : Grid) (h p : Nat) : Seam (withSeam f h p) := by
  intro j
  unfold HH
  change mask _ 0 j = mask _ 1 j ∧ (mask _ 0 j = 10 ∨ mask _ 0 j = 21)
  rw [pattern f h p 0 j (by decide),pattern f h p 1 j (by decide)]
  omega

theorem withSeam.phases (f : Grid) (h : Nat) (hh : 2≤h) :
    Phases (withSeam f h 0) (withSeam f h 1) := by
  refine ⟨hh' 0,hh' 1,?_,?_,?_⟩
  · intro j
    rw [pattern f h 0 0 j (by decide),pattern f h 1 0 j (by decide)]
    omega
  · intro j
    rw [core f h 0 0 (by omega),core f h 1 0 (by omega)]
  · intro j
    rw [core f h 0 1 (by omega),core f h 1 1 (by omega)]
where hh' := withSeam.hh f h

private def Closed (f : Grid) (i : Nat) : Prop :=
  ∀ j, f (i+1) (j+1) = 1 →
    triple f i j + triple f (i+1) j + triple f (i+2) j ≤ 5

private theorem simple (f : Grid) (h p i j : Nat) (hi : i < 2) :
    triple (withSeam f h p) i j ≤ 2 ∧
    ((j+1+p)%2 = 1 → triple (withSeam f h p) i j = 1) := by
  unfold triple
  simp only [withSeam.alt f h p i hi]
  omega

private theorem closed_aux (hh : 2 ≤ h) (cy : Cylinder f h L) (p i : Nat)
    (hi : i<h+2) : Closed (withSeam f h p) i := by
  have tr (u : Nat) (hu : u < h) (j : Nat) :
      triple (withSeam f h p) (u+2) j = triple f u j := by
    unfold triple
    rw [withSeam.core f h p u hu]
  have three (u j : Nat) : triple f u j ≤ 3 := by
    have a := cy.bin u j
    have b := cy.bin u (j+1)
    have c := cy.bin u (j+2)
    unfold triple
    omega
  have tz (k j : Nat) :
      triple (withSeam f h p) (k+(h+2)) j = triple (withSeam f h p) k j := by
    simp only [triple, withSeam.py f h p k]
  intro j occ
  have sub (u : Nat) : u = 0 ∨ u = 1 ∨ 2 ≤ u := by omega
  rcases sub i with rfl | rfl | lo
  · rw [withSeam.alt f h p 1 (by decide)] at occ
    have a := (simple f h p 0 j (by decide)).2 occ
    have b := (simple f h p 1 j (by decide)).2 occ
    rw [tr 0 (by omega)]
    have c := three 0 j
    change triple _ 0 j + triple _ 1 j + triple f 0 j ≤ 5
    omega
  · rw [withSeam.core f h p 0 (by omega)] at occ
    rw [tr 0 (by omega),tr 1 (by omega)]
    have a := (simple f h p 1 j (by decide)).1
    have b := cy.top j occ
    omega
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_comm] at e
  subst i
  rw [tr u (by omega)]
  by_cases h1 : u+2 < h
  · rw [show u+2+1=u+1+2 by omega, tr (u+1) (by omega),tr (u+2) h1]
    rw [show u+2+1=u+1+2 by omega, withSeam.core f h p (u+1) (by omega)] at occ
    exact cy.body u j h1 occ
  by_cases h2 : u+2 = h
  · rw [show u+2+1=h-1+2 by omega, tr (h-1) (by omega),
      show u+2+2=0+(h+2) by omega,tz]
    rw [show u+2+1=h-1+2 by omega, withSeam.core f h p (h-1) (by omega)] at occ
    have b := cy.bottom j occ
    rw [show u=h-2 by omega]
    have a := (simple f h p 0 j (by decide)).1
    omega
  rw [show u+2+1=0+(h+2) by omega, tz,
      show u+2+2=1+(h+2) by omega, tz]
  rw [show u+2+1=0+(h+2) by omega, withSeam.py f h p 0,
      withSeam.alt f h p 0 (by decide)] at occ
  have a := (simple f h p 0 j (by decide)).2 occ
  have b := (simple f h p 1 j (by decide)).2 occ
  have c := three u j
  omega

theorem withSeam.plain (hh : 2 ≤ h) (cy : Cylinder f h L) (p : Nat) :
    Plain (withSeam f h p) := by
  have all (i : Nat) : Closed (withSeam f h p) i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases hi : i<h+2
      · exact closed_aux hh cy p i hi
      let k := i-(h+2)
      have e := ih k (by unfold k; omega)
      have pc (u : Nat) : withSeam f h p (i+u) = withSeam f h p (k+u) := by
        rw [show i+u=k+u+(h+2) by unfold k; omega]
        exact funext (py f h p (k+u))
      have eq0 : withSeam f h p i = withSeam f h p k := pc 0
      unfold Closed triple
      rw [eq0, pc 1, pc 2]
      exact e
  intro i j
  by_cases empty : withSeam f h p (i+1) (j+1) = 0
  · exact Or.inl empty
  right
  have b := bin cy p (i+1) (j+1)
  have a := all i j (by omega)
  unfold triple at a
  omega


private theorem inc (n : Nat) (g : Nat → Nat) : sum (n+1) g = sum n g + g n := by
  simp [sum,List.range_succ]

private theorem duplicate_sum {g : Nat → Nat} (p : ∀ j, g (j+L) = g j) :
    sum (L+L) g = 2 * sum L g := by
  have h (n : Nat) : sum (L+n) g = sum L g + sum n g := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      rw [← Nat.add_assoc, inc, inc n, ih, Nat.add_comm L n, p]
      omega
  rw [h L]; omega

private theorem alt_count (p n : Nat) :
    sum (n+n) (fun j => (j+p)%2) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+(n+1) = n+n+1+1 by omega, inc, inc]
    omega

theorem withSeam.count (cy : Cylinder f h L) (p : Nat) :
    total (h+2) (L+L) (withSeam f h p) = 2 * total h L f + (L+L) := by
  have e (n : Nat) (hn : n≤h) :
      total (n+2) (L+L) (withSeam f h p) = 2*total n L f + (L+L) := by
    induction n with
    | zero =>
      unfold total
      rw [inc, inc]
      simp only [alt f h p 1 (by decide),alt f h p 0 (by decide),alt_count]
      simp [sum]
    | succ n ih =>
      specialize ih (by omega)
      unfold total at ih ⊢
      rw [show n+1+2=n+2+1 by omega, inc, inc n]
      simp only [core f h p n (by omega), duplicate_sum (g:=f n) (cy.px n)]
      omega
  exact e _ (Nat.le_refl _)

theorem withSeam.law (hh : 2 ≤ h) (hw : 3 ≤ L) (cy : Cylinder f h L) (p : Nat) :
    Law (withSeam f h p) :=
  law_of_plain (bin cy p) (plain hh cy p) (by omega : 0 < L+L) (by omega : 0 < h+2)
    (px cy p) (py f h p)

/-- The upper bound for an arbitrary cylinder and the necessary congruences
for equality. Row period is not assumed of the original board. -/
theorem cylinder_bound (hh : 2 ≤ h) (hw : 3 ≤ L) (cy : Cylinder f h L) :
    5 * total h L f ≤ (3*h+1)*L ∧
    (5 * total h L f = (3*h+1)*L → h%5=3 ∧ (h=3 ∨ L%2=0)) := by
  have b := seam_bound (withSeam.bin cy 0) (withSeam.law hh hw cy 0)
    (by omega : 0 < L+L) (withSeam.px cy 0) (withSeam.py f h 0)
    (withSeam.hh f h 0) (withSeam.count cy 0)
  rw [Nat.mul_add (3*h+1)] at b
  refine ⟨by omega, ?_⟩
  intro eq
  have he := b.2 (by omega)
  refine ⟨he, ?_⟩
  by_cases hs : h=3
  · exact Or.inl hs
  right
  have sat (p : Nat) : Tight (withSeam f h p) := by
    apply tight_of_eq (withSeam.bin cy p) (withSeam.law hh hw cy p)
      (by omega : 0 < L+L) (by omega : 0 < h+2)
      (withSeam.px cy p) (withSeam.py f h p)
    rw [withSeam.count cy p, Nat.mul_add (h+2), Nat.add_mul]
    rw [Nat.add_mul, Nat.mul_assoc] at eq
    omega
  apply horizontal_even (withSeam.phases f h hh)
    (withSeam.law hh hw cy 0) (withSeam.law hh hw cy 1)
    (sat 0) (sat 1) (withSeam.bin cy 0) (by omega : 0 < L+L) (withSeam.px cy 0)
  intro j
  rw [withSeam.core f h 0 3 (by omega)]
  exact cy.px 3 j

end GuardStrips.Rigid