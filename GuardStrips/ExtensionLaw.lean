import GuardStrips.ExtensionCore
import GuardStrips.RigidLaw

namespace GuardStrips.Extension
open Rings
variable {n x y : Nat} {f : Field}

private theorem original (hn : 2 ≤ n) (hf : legal n f) (hx : x < n) (hy : y < n)
    (occ : extend n f (y+1) (x+1) = 1) : mass n f x y ≤ 5 := by
  have ox := old_triple hn hx
  have oy := old_triple hn hy
  have u := middle_old hx
  have v := middle_old hy
  simp only [extend,old,u.1,v.1,u.2.2,v.2.2,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at occ
  have mid : f x y = 1 := by
    unfold pad at occ
    rw [ite_eq_right (by omega)] at occ
    exact occ
  have bd := (hf x y hx hy).resolve_left (by omega)
  rw [mass_eq,old_exact hx hy,mid]
  have e := Nat.mul_le_mul (Nat.le_refl (triple (gap n) x)) oy.2.2.2.1
  have d := Nat.mul_le_mul ox.2.2.2.1 (Nat.le_refl (triple (gap n) y))
  rw [ox.2.1] at e ⊢
  rw [oy.2.1] at d ⊢
  rcases ox.2.2.1 with u | u <;> rcases oy.2.2.1 with v | v <;>
    rw [u,v] at e d bd ⊢ <;> omega

private theorem edgeX (hn : 2 ≤ n) (hf : legal n f) (hx : n ≤ x) (lx : x < n+2)
    (hy : y < n) (occ : extend n f (y+1) (x+1) = 1) : mass n f x y ≤ 5 := by
  have ⟨a,b,c⟩ := new_triple hn hx lx
  have ⟨u,v,_,_,t⟩ := old_triple hn hy
  have ⟨r,s,d⟩ := middle_new hx lx
  have z := old_one hf (x+1) (y+1)
  rw [d,Nat.zero_mul] at z
  simp only [extend,r,s,Nat.zero_mul,Nat.one_mul] at occ
  have m := t (by omega)
  have w := old_bound hf x y
  rw [a,u,Nat.one_mul] at w
  rw [mass_eq,b,m,v]
  have := Nat.mul_le_mul c (Nat.le_refl (3-span n y))
  omega

private theorem edgeY (hn : 2 ≤ n) (hf : legal n f) (hx : x < n)
    (hy : n ≤ y) (ly : y < n+2) (occ : extend n f (y+1) (x+1) = 1) :
    mass n f x y ≤ 5 := by
  have ⟨a,b,c⟩ := new_triple hn hy ly
  have ⟨u,v,_,_,t⟩ := old_triple hn hx
  have ⟨r,s,d⟩ := middle_new hy ly
  have z := old_one hf (x+1) (y+1)
  rw [d,Nat.mul_zero] at z
  simp only [extend,r,s,Nat.mul_zero,Nat.mul_one] at occ
  have m := t (by omega)
  have w := old_bound hf x y
  rw [a,u,Nat.mul_one] at w
  rw [mass_eq,b,m,v]
  have := Nat.mul_le_mul (Nat.le_refl (3-span n x)) c
  omega

theorem tile_mass (hn : 2 ≤ n) (hf : legal n f) (lx : x < n+2) (ly : y < n+2)
    (occ : extend n f (y+1) (x+1) = 1) : mass n f x y ≤ 5 := by
  rcases Nat.lt_or_ge x n with hx|hx <;> rcases Nat.lt_or_ge y n with hy|hy
  · exact original hn hf hx hy occ
  · exact edgeY hn hf hx hy ly occ
  · exact edgeX hn hf hx lx hy occ
  · have u := middle_new hx lx
    have v := middle_new hy ly
    have z := old_one hf (x+1) (y+1)
    rw [u.2.2,Nat.zero_mul] at z
    simp only [extend,u.2.1,v.2.1,Nat.zero_mul,Nat.mul_zero] at occ
    omega

theorem plain (hn : 2 ≤ n) (hf : legal n f) : Rigid.Plain (extend n f) := by
  intro i j
  by_cases empty : extend n f (i+1) (j+1) = 0
  · exact .inl empty
  right
  have occ := binary hf (i+1) (j+1)
  have change (x y : Nat) :
      extend n f (i%(n+2)+y) (j%(n+2)+x) = extend n f (i+y) (j+x) := by
    simp only [extend,old,gap,core,mark,idx,Nat.mod_add_mod]
    rfl
  have main := tile_mass hn hf (Nat.mod_lt j (by omega)) (Nat.mod_lt i (by omega)) (by
    rw [change]; omega)
  have eq : mass n f (j%(n+2)) (i%(n+2)) = mass n f j i := by
    simp only [mass,box,triple,extend,old,gap,core,mark,idx,Nat.mod_add_mod,Nat.mod_mod]
    rfl
  rw [eq] at main
  simp only [mass,box,triple] at main
  omega

theorem law (hn : 2 ≤ n) (hf : legal n f) : Rigid.Law (extend n f) :=
  Rigid.law_of_plain (binary hf) (plain hn hf) (by omega) (by omega) (px n f) (py n f)

end GuardStrips.Extension
