import GuardStrips.DrainPath
import GuardStrips.ReliefCore
import GuardStrips.RigidCutBanks

/-! # Applying the separator theorem to the regular regions

Use every active edge for equivalence. A smaller graph, used for a
sufficient test only, retains the payment ranges proved by the two
finite transfers. Both graphs have zero loss in each separate sector. -/
namespace GuardStrips.SquareHall.DrainBoard
open Hall Hall.Drain Rings Wing Bridge RigidCut
variable {n : Nat} {f : Field} {R : Point → Point → Prop}
set_option maxHeartbeats 1200000

def outer (n : Nat) (p : Point) := delta n p ≤ -4 ∨ 9 ≤ delta n p

theorem apart (n : Nat) : Partition (Hearth.mid n) (belt n) (outer n) := by
  intro p
  unfold Hearth.mid belt outer
  omega

def trimmed (n : Nat) (f : Field) (p q : Point) :=
  Active n f p q ∧ (Hearth.mid n p → Hearth.flank n q) ∧ (belt n p → Ledge.flank n q)

theorem separate (hn : 20≤n) (ok : legal n f)
    (keep : ∀ p q, trimmed n f p q → R p q) :
    Separate (requests n f) (minus n f) R (Hearth.mid n) (belt n) (outer n) := by
  constructor
  · intro Q
    have a := active_core hn ok Q
    rw [count_select,count_select,Nat.add_zero] at a
    rw [count_select,count_select,Nat.add_zero]
    refine Nat.le_trans (count_mono ?_) (Nat.le_trans a (count_mono ?_))
    · exact fun _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
    rintro q _ ⟨g,p,m,s,u⟩
    obtain ⟨h,v,t⟩ := mem_select.mp m
    refine ⟨p,mem_select.mpr ⟨mem_select.mpr ⟨h,v⟩,t⟩,s,keep p q ⟨u,fun _ => g,?_⟩⟩
    intro b
    unfold Hearth.mid at t
    unfold belt at b
    omega
  constructor
  · intro Q
    have a := active_interface hn ok (fun p => belt n p ∧ Q p)
    rw [count_select,count_select,Nat.add_zero] at a
    rw [count_select,count_select,Nat.add_zero]
    refine Nat.le_trans (count_mono ?_) (Nat.le_trans a (count_mono ?_))
    · rintro p _ ⟨r,b,s⟩
      refine ⟨⟨r,?_⟩,b,s⟩
      have := abs_gap n p
      unfold belt at b
      unfold Ledge.mid
      split at this <;> omega
    rintro q _ ⟨g,p,m,⟨b,s⟩,u⟩
    obtain ⟨h,v,_⟩ := mem_select.mp m
    refine ⟨p,mem_select.mpr ⟨mem_select.mpr ⟨h,v⟩,b⟩,s,keep p q ⟨u,?_,fun _ => g⟩⟩
    intro t
    unfold Hearth.mid at t
    unfold belt at b
    omega
  intro Q
  have a := active_outer hn ok (fun p => outer n p ∧ Q p)
  rw [count_select,Nat.add_zero] at a
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (count_mono ?_) (Nat.le_trans a (count_mono ?_))
  · rintro p _ ⟨g,s⟩
    exact ⟨by unfold banks;unfold outer at g;omega,g,s⟩
  rintro q _ ⟨p,m,⟨g,s⟩,u⟩
  refine ⟨p,mem_select.mpr ⟨(mem_select.mp m).1,g⟩,s,keep p q ⟨u,?_,?_⟩⟩
  · intro t
    unfold Hearth.mid at t
    unfold outer at g
    omega
  · intro t
    unfold belt at t
    unfold outer at g
    omega

noncomputable abbrev alive (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  kernel (requests n f) (minus n f) R (Hearth.mid n) (belt n) (outer n)

noncomputable abbrev load (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  demand (requests n f) (minus n f) R (Hearth.mid n) (belt n) (outer n)

noncomputable abbrev budget (n : Nat) (f : Field) (R : Point → Point → Prop) :=
  cap (requests n f) (minus n f) R (Hearth.mid n) (belt n) (outer n)

theorem exact_cut (n : Nat) (f : Field) (R : Point → Point → Prop) (k d : Nat) :
    Condition (requests n f) (minus n f) R d ↔
    ∀ S, (∀ q, S q → alive n f R k q) → load n f R S ≤ count (minus n f) S + d :=
  kernel_iff (apart n) (holes_nodup _ _ _) k

theorem regular_iff (k : Nat) : RegularHall ↔
    ∀ n, 20≤n → ∀ f, legal n f → ∀ S, (∀ q, S q → alive n f (Active n f) k q) →
      load n f (Active n f) S ≤ count (minus n f) S := by
  rw [← active_iff]
  simp only [ActiveRegularHall]
  constructor
  · intro a n hn f v
    exact (exact_cut n f (Active n f) k 0).mp (a n hn f v)
  intro a n hn f v
  exact (exact_cut n f (Active n f) k 0).mpr (a n hn f v)

theorem debt_le (hn : 20≤n) (ok : legal n f)
    (keep : ∀ p q, trimmed n f p q → R p q) (edge : ∀ p q, R p q → close p q)
    (k : Nat) : debt n f ≤ budget n f R k := by
  have a := Hall.Drain.bound (apart n) (holes_nodup _ _ _) (separate hn ok keep) k
  apply defect_le_iff.mpr
  intro Q
  refine Nat.le_trans (defect_le_iff.mp a Q) (Nat.add_le_add_right (count_mono ?_) _)
  rintro q _ ⟨p,m,u,e⟩
  exact ⟨p,m,u,edge p q e⟩

theorem empty (hn : 20≤n) (ok : legal n f)
    (keep : ∀ p q, trimmed n f p q → R p q) (k : Nat)
    (e : ∀ q, ¬alive n f R k q) :
    Condition (requests n f) (minus n f) R 0 := by
  apply (exact_cut n f R k 0).mpr
  intro S s
  obtain ⟨a,b,c⟩ := separate hn ok keep
  have z : count (minus n f) S = 0 :=
    Nat.eq_zero_of_not_pos (fun t => by obtain ⟨q,_,u⟩ := count_pos.mp t;exact e q (s q u))
  have := zero_loss a S
  have := zero_loss b S
  have := zero_loss c S
  unfold load demand
  omega

end GuardStrips.SquareHall.DrainBoard
