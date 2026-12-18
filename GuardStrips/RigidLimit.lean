import GuardStrips.RigidSlope
import GuardStrips.RigidRadius

/-!
# The fixed-height strip limit and its equality criterion

All limits below have an integer formulation. A rate d/p means that
for every natural c, eventually c times the absolute discrepancy between
p times the optimum and d times the width is at most the width. This
is equivalent to convergence of the population per column to d/p,
for p > 0. In fact the discrepancy is uniformly bounded.
-/
namespace GuardStrips.Rigid

variable {h a p d : Nat}

theorem Tail.rigidity (tail : Tail h a p d) (hh : 2≤h) (ha : 3≤a) (hp : 0<p) :
    5*d ≤ (3*h+1)*p ∧ (5*d = (3*h+1)*p ↔ h%5=3) := by
  obtain ⟨f,L,hw,_,cy,tie⟩ := tail.attains hh ha hp
  have bound := cylinder_bound hh hw cy
  have lhs : p * (5 * total h L f) = L * (5*d) := by
    rw [Nat.mul_left_comm p, tie, Nat.mul_left_comm]
  have rhs : p * ((3*h+1)*L) = L*((3*h+1)*p) := by
    simp only [Nat.mul_left_comm,Nat.mul_comm]
  have le := Nat.mul_le_mul_left p bound.1
  rw [lhs,rhs] at le
  have up := Nat.le_of_mul_le_mul_left le (show 0<L by omega)
  refine ⟨up,?_,?_⟩
  · intro eq
    have e : 5 * total h L f = (3*h+1)*L := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [lhs,rhs,eq]
    exact (bound.2 e).1
  intro phase
  obtain ⟨g,cg,e⟩ := (cylinder_equality_iff hh (by decide : 3≤4)).2 ⟨phase,by omega⟩
  have low := tail.dominates hh (by decide) cg
  have aux := congrArg (fun z => p*z) e
  change p*(5*total h 4 g)=p*((3*h+1)*4) at aux
  rw [Nat.mul_left_comm p, Nat.mul_left_comm p, Nat.mul_comm p 4,
      Nat.mul_left_comm (3*h+1)] at aux
  omega

theorem Tail.gap (tail : Tail h a p d) (hh : 2≤h) (ha : 3≤a) (hp : 0<p)
    (bad : h%5≠3) : p ≤ 208*(8*h+21)*((3*h+1)*p-5*d) := by
  obtain ⟨f,L,hw,_,cy,tie⟩ := tail.attains hh ha hp
  have g := Nat.mul_le_mul_left p (cylinder_gap hh hw cy bad)
  rw [Nat.mul_comm p L, Nat.mul_left_comm p, Nat.mul_sub,
      Nat.mul_left_comm p 5, tie, Nat.mul_left_comm 5, Nat.mul_left_comm p,
      Nat.mul_comm p L, Nat.mul_left_comm (3*h+1), ← Nat.mul_sub,
      Nat.mul_left_comm (208*(8*h+21))] at g
  exact Nat.le_of_mul_le_mul_left g (by omega)

private theorem maximum_le {n s : Nat} {u : Bool} (r : Result h n s u) : s≤h*n := by
  obtain ⟨x,hx,e,_⟩ := r.2
  rw [← e,← hx.1]
  suffices q : ∀ y : Board h, score y ≤ h*y.length from q x
  intro y
  induction y with
  | nil => simp [score]
  | cons b z ih =>
    rw [score,List.length_cons,Nat.mul_succ]
    have := pop_le b
    omega

/-- Explicit error bound for every width beyond the threshold. -/
theorem Tail.error (tail : Tail h a p d) (hp : 0<p) (n : Nat) (hn : a≤n) :
    ∃ s u, Result h n s u ∧
      p*s-n*d ≤ p*(h*(a+p)) ∧ n*d-p*s ≤ (a+p)*d := by
  let m := a+(n-a)%p
  let k := (n-a)/p
  have lim : m≤a+p := by
    unfold m
    have t := Nat.mod_lt (n-a) hp
    omega
  have eq : m+k*p=n := by
    have e := Nat.mod_add_div (n-a) p
    unfold m k
    rw [Nat.mul_comm _ p]
    omega
  obtain ⟨s,u,r,_⟩ := tail m (by unfold m;omega)
  obtain ⟨v,b⟩ := tail.jump (n:=m) (by unfold m;omega) r k
  rw [eq] at b
  refine ⟨_,v,b,?_⟩
  have p1 := Nat.mul_le_mul_left p (Nat.le_trans (maximum_le r)
    (Nat.mul_le_mul_left h lim))
  have p2 := Nat.mul_le_mul_right d lim
  rw [← eq, Nat.mul_add p,Nat.add_mul m, ← Nat.mul_assoc p k, Nat.mul_comm p k]
  omega

def Rate (h p d : Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N≤n →
    ∃ s u, Result h n s u ∧ c*(p*s-n*d) ≤ n ∧ c*(n*d-p*s) ≤ n

theorem Tail.rate (tail : Tail h a p d) (hp : 0<p) : Rate h p d := by
  intro c
  refine ⟨a + c*(p*(h*(a+p))) + c*((a+p)*d),?_⟩
  intro n hn
  obtain ⟨s,u,r,l,k⟩ := tail.error hp n (by omega)
  refine ⟨s,u,r,?_,?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_left _ l) (by omega)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ k) (by omega)

/-- The affine translation of a fixed-height strip achieves the cylinder
upper bound exactly in one congruence class of heights. -/
theorem strip_slope (h : Nat) (hh : 2≤h) :
    ∃ a p d, 3≤a ∧ 0<p ∧ Tail h a p d ∧
      5*d ≤ (3*h+1)*p ∧ (5*d = (3*h+1)*p ↔ h%5=3) := by
  obtain ⟨a,p,d,ha,hp,_,t⟩ := eventual_periodicity h
  have tail : Tail h a p d := t
  exact ⟨a,p,d,ha,hp,tail,tail.rigidity hh ha hp⟩

/-- Integer convergence, exact equality criterion, and a quantitative
gap in the other four residue classes. -/
theorem strip_rate (h : Nat) (hh : 2≤h) :
    ∃ p d, 0<p ∧ Rate h p d ∧ 5*d ≤ (3*h+1)*p ∧
      (5*d = (3*h+1)*p ↔ h%5=3) ∧
      (h%5≠3 → p ≤ 208*(8*h+21)*((3*h+1)*p-5*d)) := by
  obtain ⟨a,p,d,ha,hp,t,ub,e⟩ := strip_slope h hh
  exact ⟨p,d,hp,t.rate hp,ub,e,t.gap hh ha hp⟩

end GuardStrips.Rigid