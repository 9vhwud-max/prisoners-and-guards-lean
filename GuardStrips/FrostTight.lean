import GuardStrips.FrostShare

/-! # The two exact occupancy equations off the changed centres -/
namespace GuardStrips.SquareHall.RigidCut.Frost
open Hall Rings Wing
set_option maxHeartbeats 1800000
variable {n : Nat} {a b f : Field} {p q z : Point}
  {R : Point → Point → Prop} {E H : Point → Prop}

def Raises (n : Nat) (a b : Field) (p : Point) :=
  ∀ x ∈ cells n, b x.1 x.2 = a x.1 x.2 + if x=p then 1 else 0

theorem Raises.rim (u : Raises n a b p) (m : p ∈ cells n) (v : sees z p) :
    around (window b n z.1 z.2) = around (window a n z.1 z.2) + if p=z then 0 else 1 := by
  let i := p.1+1-z.1
  let j := p.2+1-z.2
  unfold sees at v
  have eq (r s : Point) : r=s ↔ r.1=s.1 ∧ r.2=s.2 := by
    rcases r with ⟨_,_⟩
    rcases s with ⟨_,_⟩
    simp only [Prod.mk.injEq]
  have w (x y : Nat) :
      window b n z.1 z.2 x y = window a n z.1 z.2 x y + if x=i ∧ y=j then 1 else 0 := by
    unfold window pad
    obtain ⟨l,r⟩ := cells_mem.mp m
    unfold i j
    split
    · split <;> omega
    · have k : (z.1+x-1,z.2+y-1) ∈ cells n := cells_mem.mpr (by simp only;omega)
      have t := u _ k
      simp only [eq] at t
      split at t <;> split <;> omega
  have bnd : i ≤ 2 ∧ j ≤ 2 := by unfold i j;omega
  have e : p=z ↔ i=1 ∧ j=1 := by rw [eq];unfold i j;omega
  simp only [around,w,e]
  have x : i=0 ∨ i=1 ∨ i=2 := by omega
  have y : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases x with x|x|x <;> rcases y with y|y|y <;> simp [x,y] <;> omega

def capacity (n : Nat) (z : Point) := (span n z.1 * span n z.2 - 1)/2

def Tight (n : Nat) (a : Field) (z : Point) :=
  z ∈ cells n ∧ a z.1 z.2 = 1 ∧ around (window a n z.1 z.2) = capacity n z

theorem Raises.tight (u : Raises n a b p) (m : p ∈ cells n) (s : sees z p)
    (l : ¬full n a z) (r : full n b z) : z=p ∨ Tight n a z := by
  by_cases e : z=p
  · exact .inl e
  have h := u.rim m s
  rw [ite_eq_right (Ne.symm e)] at h
  have k := u z r.1
  rw [ite_eq_right e] at k
  obtain ⟨c,i,v⟩ := r
  have a1 : a z.1 z.2 = 1 := by omega
  have t := Nat.le_of_not_gt (fun b => l ⟨c,a1,b⟩)
  exact .inr ⟨c,a1,by unfold capacity;omega⟩

theorem allow_raises (a0 : a p.1 p.2 = 0) (b1 : b p.1 p.2 = 1) (e : ¬E p) :
    Raises n (allow a b E) (allow a b (fun t => E t ∨ t=p)) p := by
  intro t _
  by_cases k : t=p
  · subst t
    simp [allow,a0,b1,e]
  rcases t with ⟨x,y⟩
  simp [allow,k]
  split <;> split <;> grind

/-- Away from the inserted centre, "saturation" means equality
at the actual clipped half-degree, not just a union overload. -/
theorem Forced.tight (u : Forced n f R z p q) (k : Fits n f R z E H) :
    (z=p ∨ Tight n (allow (reference n) f E) z) ∧
    (z=q ∨ Tight n (allow f (reference n) H) z) := by
  obtain ⟨l,r⟩ := u.needed E H k
  obtain ⟨a,b⟩ := u.saturation k
  obtain ⟨x,y,e,d⟩ := extras_mem.mp u.left
  obtain ⟨i,j,g,h⟩ := holes_mem.mp u.right
  exact ⟨(allow_raises d e l).tight (cells_mem.mpr ⟨x,y⟩) u.seesLeft k.1 a,
    (allow_raises h g r).tight (cells_mem.mpr ⟨i,j⟩) u.seesRight k.2.1 b⟩

end GuardStrips.SquareHall.RigidCut.Frost
