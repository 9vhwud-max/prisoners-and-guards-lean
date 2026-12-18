import GuardStrips.CornerNormal

/-! # Reflecting a NW edit into any of the four corners

The target side is odd, so that all four phases agree. Only added
points of different translates must be separated; empty sites may
overlap. -/
namespace GuardStrips.SquareHall.TracePlant
open Rings Normal
set_option maxHeartbeats 1500000
variable {n N t : Nat} {p q : Point} {e s : Bool}

def J (n N t : Nat) (e s : Bool) (p : Point) : Point :=
  if p.1<n ∧ p.2<n then cornerAt N e s (p.1+10*t) (p.2+10*t)
  else (N+p.1,N+p.2)

theorem img (h : p ∈ cells n) :
    J n N t e s p = cornerAt N e s (p.1+10*t) (p.2+10*t) :=
  ite_eq_left (cells_mem.mp h)

theorem inj (big : n+20*t+1 ≤ N) (a c : Point) (eq : J n N t e s a = J n N t e s c) :
    a = c := by
  cases e <;> cases s <;> simp only [J,cornerAt,Bool.false_eq_true,ite_false,ite_true] at eq
  all_goals split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;>
    apply Prod.ext <;> omega

theorem agreed (big : n+20*t+1≤N) (odd : N%2=1) (reg : NW n p) (near : close p q) :
    J n N t e s q ∈ cells N ∧
    reference N (J n N t e s q).1 (J n N t e s q).2 = reference n q.1 q.2 := by
  unfold NW at reg
  unfold close at near
  have m : q ∈ cells n := cells_mem.mpr ⟨by omega,by omega⟩
  rw [img m]
  constructor
  · rw [cells_mem]
    cases e <;> cases s <;> simp [cornerAt] <;> omega
  have a := corner_profile (n:=N) (x:=q.1+10*t) (y:=q.2+10*t) e s (by omega) (by omega)
  have b := corner_profile (n:=n) (x:=q.1) (y:=q.2) false false (by omega) (by omega)
  change reference n q.1 q.2 = Diagonal.corner false 0 q.1 q.2 at b
  have o : origin N e s = 0 := by simp [origin,odd]
  dsimp only at a
  rw [a,o,b]
  exact (corner_phase q.1 q.2 0 (10*t) (by omega) (by omega)).symm

def Spaced (n : Nat) (f : Field) (d : Nat) : Prop :=
  ∀ a ∈ plus n f, ∀ p ∈ plus n f, ∀ k : Nat,
    0 < k → ¬close a (p.1+10*(d*k),p.2+10*(d*k))

theorem disjoint {n N i j d : Nat} {f : Field} {e s u v : Bool} {a p q : Point}
    (big : n+20*(d*j)+1≤N) (ord : i≤j) (diff : i ≠ j ∨ e ≠ u ∨ s ≠ v)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) (sep : Spaced n f d)
    (ma : a ∈ plus n f) (mp : p ∈ plus n f)
    (mq : q ∈ cells n) (near : close p q) :
    J n N (d*i) e s a ≠ J n N (d*j) u v q := by
  intro h
  have ca : a ∈ changeSet n f (reference n) := List.mem_append.mpr (.inl ma)
  rw [img (change_mem ca),img mq] at h
  have l := supp a ca
  have r := supp p (List.mem_append.mpr (.inl mp))
  have k := Nat.mul_le_mul_left d ord
  unfold NW at l r
  unfold close at near
  have axis (x y : Nat) (g t : Bool) (hx : 2*x+50≤N) (hy : 2*y+50≤N)
      (eq : (if g then N-1-x else x) = if t then N-1-y else y) : g=t ∧ x=y := by
    cases g <;> cases t <;> simp at eq ⊢ <;> omega
  have c := axis (a.1+10*(d*i)) (q.1+10*(d*j)) e u (by omega) (by omega)
    (congrArg Prod.fst h)
  have w := axis (a.2+10*(d*i)) (q.2+10*(d*j)) s v (by omega) (by omega)
    (congrArg Prod.snd h)
  have lti : i<j := Nat.lt_of_le_of_ne ord (fun eq =>
    diff.elim (fun h => h eq) (fun h => h.elim (fun a => a c.1) (fun a => a w.1)))
  apply sep a ma p mp (j-i) (by omega)
  unfold close
  simp only [Nat.mul_sub]
  omega

end GuardStrips.SquareHall.TracePlant
