import GuardStrips.ExtensionCorner

namespace GuardStrips.Extension
open Rings
variable {n x y : Nat} {f : Field} {a : Bool}

/-- Interior sites see no bonus. An original corner sees at most one,
and there the clipped degree-three rule leaves a unit of spare capacity. -/
private theorem old_pair (hn : 2 ≤ n) (hf : legal n f) (hx : x < n) (hy : y < n)
    (occ : joined n f a (y+1) (x+1) = 1) :
    mass n f x y + triple (cap n a) x * triple (cap n (!a)) y ≤ 5 := by
  simp only [joined,cap_old hx,Nat.zero_mul,Nat.add_zero] at occ
  have oldocc := occ
  rw [original_cell f hx hy] at oldocc
  have bd := (hf x y hx hy).resolve_left (by omega)
  have c := tile_mass hn hf (by omega : x < n+2) (by omega : y < n+2) occ
  have ⟨_,u,i,s,_⟩ := old_triple hn hx
  have ⟨_,v,j,t,_⟩ := old_triple hn hy
  have b := Nat.mul_le_mul (cap_around hx a) (cap_around hy (!a))
  rcases i with i|i <;> rcases j with j|j <;> rw [i,j] at b
  · rw [mass_eq,old_exact hx hy,oldocc,u,v]
    simp only [i,j] at s t bd ⊢
    omega
  all_goals omega

private theorem edge (hn : 2 ≤ n) (he : n%2 = 0) (hx : n ≤ x) (lx : x < n+2)
    (hy : y < n) (marked : mark n (y+1) = 1) (z : Nat)
    (lim : z ≤ triple (core n) x * triple (core n) y)
    (weak : a = true → x = n+1 → y = 0 → z ≤ 1) :
    z + triple (gap n) x * triple (mark n) y +
      triple (mark n) x * triple (gap n) y +
      triple (cap n a) x * triple (cap n (!a)) y ≤ 5 := by
  have ⟨u,v,w⟩ := new_triple hn hx lx
  have ⟨s,t,_,_,b⟩ := old_triple hn hy
  rw [u,s,Nat.one_mul] at lim
  rw [v,b marked,t]
  by_cases none : triple (cap n (!a)) y = 0
  · rw [none,Nat.mul_zero]
    have := Nat.mul_le_mul w (Nat.le_refl (3-span n y))
    omega
  have ⟨hy0,ha,h1⟩ := cap_marked he hy marked (!a) none
  have h : a = true := by simpa using ha
  rw [h1,cap_cross hn hx lx,ite_eq_left h]
  have s0 : span n y = 2 := by simp [hy0,span,show 1 < n by omega]
  rw [s0] at lim ⊢
  rcases (show x = n ∨ x = n+1 by omega) with e|e
  · rw [e,mark_end he]
    omega
  · have := weak h e hy0
    omega

private theorem corner (hn : 2 ≤ n) (he : n%2 = 0) (hf : legal n f)
    (hx : n ≤ x) (lx : x < n+2) (hy : n ≤ y) (ly : y < n+2)
    (occ : joined n f a (y+1) (x+1) = 1) :
    mass n f x y + triple (cap n a) x * triple (cap n (!a)) y ≤ 5 := by
  have u := middle_new hx lx
  have v := middle_new hy ly
  have z := old_one hf (x+1) (y+1)
  rw [u.2.2,Nat.zero_mul] at z
  simp only [joined,extend,u.2.1,v.2.1,Nat.zero_mul,Nat.mul_zero] at occ
  have c : cap n a (x+1) * cap n (!a) (y+1) = 1 := by omega
  have p : cap n a (x+1) = 1 := by
    have := (cap_new hx lx a).1
    by_cases h : cap n a (x+1) = 1
    · exact h
    rw [show cap n a (x+1) = 0 by omega,Nat.zero_mul] at c
    omega
  have q : cap n (!a) (y+1) = 1 := by rw [p,Nat.one_mul] at c; exact c
  have ⟨s,t,b⟩ := new_triple hn hx lx
  have ⟨i,j,d⟩ := new_triple hn hy ly
  have m := old_bound hf x y
  rw [s,i] at m
  rw [mass_eq,t,j,cap_cross hn hx lx,cap_cross hn hy ly]
  cases a
  · have e := (cap_new hy ly (!false)).2 rfl q
    rw [e] at m
    rw [e,mark_end he]
    simp
    omega
  · have e := (cap_new hx lx true).2 rfl p
    rw [e] at m
    rw [e,mark_end he]
    simp
    omega

theorem joined_mass (hn : 2 ≤ n) (he : n%2 = 0) (hf : legal n f)
    (ha : Choice n f a) (lx : x < n+2) (ly : y < n+2)
    (occ : joined n f a (y+1) (x+1) = 1) :
    box (fun j i => joined n f a i j) x y ≤ 5 := by
  unfold joined
  rw [add_box (fun j i => extend n f i j)
    (fun j i => cap n a j * cap n (!a) i),prod_box]
  change mass n f x y + _ ≤ 5
  rcases Nat.lt_or_ge x n with hx|hx <;> rcases Nat.lt_or_ge y n with hy|hy
  · exact old_pair hn hf hx hy occ
  · have ⟨r,s,d⟩ := middle_new hy ly
    have z := old_one hf (x+1) (y+1)
    rw [d,Nat.mul_zero] at z
    simp only [joined,cap_old hx,Nat.zero_mul,Nat.add_zero,extend,r,s,Nat.mul_zero,Nat.mul_one] at occ
    have l := old_bound hf x y
    rw [Nat.mul_comm] at l
    have e := edge (a := !a) hn he hy ly hx (by omega) _ l (by
      intro h hh hh'
      rw [hh,hh']
      exact ha.2 (by simpa using h))
    rw [mass_eq,Nat.mul_comm (triple (gap n) x),Nat.mul_comm (triple (mark n) x),
        Nat.mul_comm (triple (cap n a) x)]
    rw [Bool.not_not] at e
    omega
  · have ⟨r,s,d⟩ := middle_new hx lx
    have z := old_one hf (x+1) (y+1)
    rw [d,Nat.zero_mul] at z
    simp only [joined,cap_old hy,Nat.mul_zero,Nat.add_zero,extend,r,s,Nat.zero_mul,Nat.one_mul] at occ
    rw [mass_eq]
    exact edge hn he hx lx hy (by omega) _ (old_bound hf x y) (by
      intro h hh hh'
      rw [hh,hh']
      exact ha.1 h)
  · exact corner hn he hf hx lx hy ly occ

theorem joined_plain (hn : 2 ≤ n) (he : n%2 = 0) (hf : legal n f)
    (ha : Choice n f a) : Rigid.Plain (joined n f a) := by
  intro i j
  by_cases empty : joined n f a (i+1) (j+1) = 0
  · exact .inl empty
  right
  have occ := joined_binary hf a (i+1) (j+1)
  have change (x y : Nat) :
      joined n f a (i%(n+2)+y) (j%(n+2)+x) = joined n f a (i+y) (j+x) := by
    cases a <;> simp [joined,cap,tip,extend,old,gap,core,mark,idx,Nat.mod_add_mod] <;> rfl
  have main := joined_mass hn he hf ha (Nat.mod_lt j (by omega)) (Nat.mod_lt i (by omega)) (by
    rw [change]; omega)
  have eq : box (fun j i => joined n f a i j) (j%(n+2)) (i%(n+2)) =
      box (fun j i => joined n f a i j) j i := by
    cases a <;> simp [box,triple,joined,cap,tip,extend,old,gap,core,mark,idx,Nat.mod_add_mod] <;> rfl
  rw [eq] at main
  simp only [box,triple] at main
  omega

theorem joined_law (hn : 2 ≤ n) (he : n%2 = 0) (hf : legal n f)
    (ha : Choice n f a) : Rigid.Law (joined n f a) :=
  Rigid.law_of_plain (joined_binary hf a) (joined_plain hn he hf ha)
    (by omega) (by omega) (joined_px n f a) (joined_py n f a)

end GuardStrips.Extension
