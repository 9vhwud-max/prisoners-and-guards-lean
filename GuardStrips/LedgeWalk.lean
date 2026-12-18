import GuardStrips.Ledge

namespace GuardStrips.Ledge
open Band Wider

attribute [local irreducible] rounds initial advance potential
set_option maxHeartbeats 1000000

def toll (v : Bool) (a b : M) := read (potential v) a b

def Closed (v : Bool) (u : Nat → M) (t : Nat) :=
  crop v t (u t) = true ∧ fits (u t) (u (t+1)) (u (t+2)) = true

def cost (u : Nat → M) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cost u t k + pop (u (t+k))

theorem cost_add (u : Nat → M) (t m n : Nat) :
    cost u t (m+n) = cost u t m + cost u (t+m) n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [Nat.add_succ,cost,ih,cost]; simp [Nat.add_assoc]

theorem period {t : Nat} (h : t%10=0) (v : Bool) (k : Nat) (a : M) :
    crop v (t+k) a = crop v k a := by
  unfold crop base
  simp only [Nat.add_mod t k,h,Nat.zero_add,Nat.mod_mod]

private theorem lap (v : Bool) (u : Nat → M) (t : Nat) (ht : t%10=0)
    (ok : ∀ i, i < 12 → Closed v u (t+i)) (k : Nat) (hk : k ≤ 10) :
    Reaches (toll v (u t) (u (t+1)) + cost u t k)
      (read (rounds v (initial v) k) (u (t+k)) (u (t+k+1))) := by
  induction k with
  | zero =>
    rw [rounds,initial,read_tab,cost]
    exact ⟨_,_,rfl,Nat.le_refl _⟩
  | succ k ih =>
    have a (j : Nat) (hj : j < 12) : crop v j (u (t+j)) = true := by
      rw [←period ht]
      exact (ok j hj).1
    rw [rounds,cost,← Nat.add_assoc]
    have b := a (k+1) (by omega)
    have c := a (k+2) (by omega)
    rw [←Nat.add_assoc] at b c
    exact advance_le (a k (by omega)) b c (ok k (by omega)).2 (ih (by omega))

theorem ten (v : Bool) (cert : test v) (u : Nat → M) (t : Nat) (ht : t%10=0)
    (ok : ∀ i, i < 12 → Closed v u (t+i)) :
    toll v (u t) (u (t+1)) + cost u t 10 ≤
      quota v + toll v (u (t+10)) (u (t+11)) := by
  obtain ⟨z,b,eq,h⟩ := lap v u t ht ok 10 (by decide)
  unfold test at cert
  simp only [List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq] at cert
  have q := cert (u (t+10)) (u (t+11))
  rw [show t+11=t+10+1 by omega,eq] at q
  change z - quota v ≤ toll v (u (t+10)) (u (t+11)) at q
  omega

theorem telescope (v : Bool) (cert : test v) (u : Nat → M) (k : Nat)
    (ok : ∀ t, t < 10*k+2 → Closed v u t) :
    toll v (u 0) (u 1) + cost u 0 (10*k) ≤
      k*quota v + toll v (u (10*k)) (u (10*k+1)) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have e := ih (by intro t ht;exact ok t (by omega))
    have a := ten v cert u (10*k) (by omega) (by intro i hi;exact ok _ (by omega))
    rw [Nat.mul_succ,cost_add,Nat.zero_add,Nat.succ_mul k (quota v),Nat.add_assoc (10*k) 10 1]
    exact Nat.le_trans (Nat.le_refl _) (show
      toll v (u 0) (u 1) + (cost u 0 (10*k) + cost u (10*k) 10) ≤
      k*quota v + quota v + toll v (u (10*k+10)) (u (10*k+11)) from by omega)

end GuardStrips.Ledge
