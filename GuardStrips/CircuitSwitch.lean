import GuardStrips.CircuitSuper
import GuardStrips.CircuitSeven

/-! # A saturated tie and a single two-for-one replacement

No minimum or profit enters the definition of a switch. The two
occupied sites to be inserted must both be blocked in the tie.
Even filling a missing old site alone must be impossible there. -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Rings Hall
set_option maxHeartbeats 2000000
variable {n : Nat} {g f : Field} {q p : Point} {D : Point → Prop}

def Saturated (n : Nat) (g : Field) :=
  ∀ p, NW n p → g p.1 p.2 = 0 → ¬ legal n (fill g p)

theorem saturate (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length < (minus n f).length) : Saturated n g := by
  intro x w off ok
  by_cases a : reference n x.1 x.2 = 0
  · exact blocked c t k (p:=x) ⟨⟨w,a,off⟩,ok⟩
  have r : reference n x.1 x.2 ≤ 1 := by
    unfold NW at w
    exact bit (BandRepair.repaired_legal n c.large) (by omega) (by omega)
  have m : x ∈ minus n g := holes_mem.mpr (by unfold NW at w;omega)
  have eq : fill g x = undo n g (fun _ => False) (fun y => y=x) := by
    funext i j
    by_cases e : (i,j)=x
    · subst x; simp [fill,undo,m]
    simp [fill,undo,e]
  rw [eq] at ok
  let s := undo n g (fun _ => False) (fun y => y=x)
  have e : Edit n s := by
    refine ⟨ok,?_⟩
    intro y b
    apply t.support
    exact List.mem_append.mpr ((List.mem_append.mp b).imp
      (fun h => (undo_plus.mp h).1) (fun h => (undo_minus.mp h).1))
  have u : (plus n s).length = (plus n g).length :=
    lengths (extras_nodup _ _ _) (extras_nodup _ _ _) (by intro y; simp [s,undo_plus])
  have v : (minus n s).length = count (minus n g) (fun y => ¬y=x) :=
    lengths (holes_nodup _ _ _) (select_nodup (holes_nodup _ _ _) _)
      (by intro y; rw [mem_select]; exact undo_minus)
  have := count_complement (minus n g) (fun y => y=x)
  have : 0 < count (minus n g) (fun y => y=x) := count_pos.mpr ⟨x,m,rfl⟩
  have := size c
  have := t.balance
  have := substitution c e (by omega)
  omega

structure Switch (n : Nat) (g f : Field) (q : Point) (D : Point → Prop) : Prop where
  large : 20 ≤ n
  residue : n%20=0
  base : Tie n g
  sealed : Saturated n g
  support : 6 ≤ (minus n g).length
  next : Edit n f
  hole : q ∈ minus n f
  pair : count (plus n f) D = 2
  back : g = undo n f D (fun y => y=q)
  witnesses : ∀ p ∈ plus n f, D p → close p q ∧
    ∃ z, sees z p ∧ sees z q ∧ full n (fill g p) z ∧ (z=p ∨ Frost.Tight n g z)

theorem Switch.win (u : Switch n g f q D) : Win n f := by
  have a : (plus n g).length = count (plus n f) (fun y => ¬D y) := by
    rw [u.back]
    exact lengths (extras_nodup _ _ _) (select_nodup (extras_nodup _ _ _) _)
      (by intro y; rw [mem_select]; exact undo_plus)
  have b : (minus n g).length = count (minus n f) (fun y => ¬y=q) := by
    rw [u.back]
    exact lengths (holes_nodup _ _ _) (select_nodup (holes_nodup _ _ _) _)
      (by intro y; rw [mem_select]; exact undo_minus)
  have := count_complement (plus n f) D
  have := count_complement (minus n f) (fun y => y=q)
  have : count (minus n f) (fun y => y=q) ≤ 1 := singleton_le (holes_nodup _ _ _) q
  have := u.base.balance
  have := u.pair
  have eq : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
    balance u.next.ok (BandRepair.repaired_legal n u.large)
  exact ⟨u.next.ok,u.next.support,by omega⟩

theorem Switch.failure (u : Switch n g f q D) : ¬RegularHall :=
  fun h => Nat.not_le.mpr u.win.2.2
    (regular_iff_nw.mp h n u.large u.residue f u.next.ok u.next.support)

theorem switch_of_pair (c : Canonical n f) (m : q ∈ minus n f)
    (ok : legal n (undo n f D (fun y => y=q))) (small : count (plus n f) D ≤ 2) :
    Switch n (undo n f D (fun y => y=q)) f q D := by
  obtain ⟨num,t,k⟩ := pair_tie c m ok small
  have := Split.fifteen c
  have := size c
  refine ⟨c.large,c.residue,t,saturate c t (by omega),by omega,
    ⟨c.ok,c.support⟩,m,num,rfl,?_⟩
  intro p a b
  exact (pair_blocked c m ok small a b).2

end GuardStrips.SquareHall.RigidCut.Cost
