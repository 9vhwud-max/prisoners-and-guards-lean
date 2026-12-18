import GuardStrips.CircuitTwinModel
import GuardStrips.FoldFormula

/-! # Legality in the expanded patch

The patch is not a crop of the finite board. Near a changed cell we see
the actual board; in any window outside that margin we see the infinite
template. Both laws have the same local cap. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Twin
open Rings Hall
set_option maxHeartbeats 2200000
variable {n : Nat} {g : Field} {q : Point}

theorem binary (_hn : 20≤n) (_e : Edit n g) (q : Point) (x y : Nat) :
    actual n g q x y ≤ 1 := by
  unfold actual sample
  split
  · exact Nat.le_refl _
  split
  · exact Nat.zero_le _
  split
  · exact (Fold.Strip.template_law 0).bin _ _
  · exact Nat.zero_le _

theorem reference_bit (_hn : 20≤n) (e : Edit n g) (_m : q ∈ minus n g)
    (p : Point) (l : p.1 ≤ 12 ∧ p.2 ≤ 12)
    (h : pos q p ∈ changeSet n g (reference n)) :
    sample q p.1 p.2 = reference n (pos q p).1 (pos q p).2 := by
  have w := e.support _ h
  unfold NW at w
  rw [nw_reference (by omega) (by omega),sample,ite_eq_left l]
  rfl

theorem actual_eq (hn : 20 ≤ n) (e : Edit n g) (p : Point)
    (l : p.1 ≤ 12 ∧ p.2 ≤ 12)
    (w : (10 ≤ (pos q p).1 ∧ 2*(pos q p).1+50 ≤ n) ∧
      (10 ≤ (pos q p).2 ∧ 2*(pos q p).2+50 ≤ n)) :
    actual n g q p.1 p.2 = g (pos q p).1 (pos q p).2 := by
  simp only [actual,Prod.eta]
  split
  · exact (extras_mem.mp ‹_›).2.2.1.symm
  split
  · exact (holes_mem.mp ‹_›).2.2.2.symm
  rename_i a b
  have x := bit e.ok (show (pos q p).1<n by omega) (show (pos q p).2<n by omega)
  have y : reference n (pos q p).1 (pos q p).2 ≤ 1 := bit (BandRepair.repaired_legal n hn) (show (pos q p).1<n by omega)
    (show (pos q p).2<n by omega)
  rw [sample,ite_eq_left l]
  change template (pos q p).1 (pos q p).2 = _
  rw [← nw_reference (n:=n) (by omega) (by omega)]
  rw [extras_mem] at a
  rw [holes_mem] at b
  omega

theorem passes (hn : 20≤n) (e : Edit n g) (m : q ∈ minus n g)
    (p : Point) (lo : 2≤p.1 ∧ 2≤p.2) (hi : p.1 ≤10 ∧ p.2 ≤10) :
    Probe.pass (actual n g q) p = true := by
  have hq := e.support _ (List.mem_append.mpr (.inr m))
  unfold NW at hq
  rw [Probe.pass,List.all_eq_true]
  intro z mz
  have h := (Probe.box_iff (by omega)).mp mz
  unfold Probe.within at h
  let a := q.1+z.1-6
  let b := q.2+z.2-6
  have ab : 1≤a ∧ 1≤b ∧ a+2<n ∧ b+2<n := by unfold a b;omega
  let v := fun i j => actual n g q (z.1+i-1) (z.2+j-1)
  apply decide_eq_true
  change v 1 1 = 0 ∨ around v ≤ 4
  by_cases t : 11≤a ∧ 11≤b ∧ 2*a+52≤n ∧ 2*b+52≤n
  · have r (i j : Nat) (u : i≤2) (w : j≤2) : v i j = window g n a b i j := by
      unfold v window pad
      rw [ite_eq_right (by omega)]
      have c := actual_eq hn e (q:=q) (z.1+i-1,z.2+j-1) (by simp only;omega)
        (by simp only [pos]; unfold a b at t;omega)
      simp only [pos] at c
      rw [c,show a+i-1=q.1+(z.1+i-1)-6 by unfold a;omega,
        show b+j-1=q.2+(z.2+j-1)-6 by unfold b;omega]
    have u : around v = around (window g n a b) := by
      unfold around
      rw [r 0 0 (by decide) (by decide),
        r 1 0 (by decide) (by decide),
        r 2 0 (by decide) (by decide),
        r 0 1 (by decide) (by decide),
        r 2 1 (by decide) (by decide),
        r 0 2 (by decide) (by decide),
        r 1 2 (by decide) (by decide),
        r 2 2 (by decide) (by decide)]
    have k : v 1 1 = g a b := by
      rw [r _ _ (by decide) (by decide),window,pad,ite_eq_right (by omega)]
      rfl
    have j := e.ok a b (by omega) (by omega)
    have cap (x : Nat) : span n x ≤ 3 := by unfold span;split <;> split <;> omega
    have top := Nat.mul_le_mul (cap a) (cap b)
    omega
  let f := fun i j => template (a+i-1) (b+j-1)
  have r (i j : Nat) (u : i≤2) (w : j≤2) : v i j = f i j := by
    have out : pos q (z.1+i-1,z.2+j-1) ∉ changeSet n g (reference n) := by
      intro no
      have s := e.support _ no
      simp only [NW,pos] at s
      unfold a b at t
      omega
    rw [changeSet,List.mem_append] at out
    simp only [v,actual,ite_eq_right (not_or.mp out).1,ite_eq_right (not_or.mp out).2]
    unfold f
    rw [sample,ite_eq_left (by omega),show a+i-1=q.1+(z.1+i-1)-6 by unfold a;omega,
      show b+j-1=q.2+(z.2+j-1)-6 by unfold b;omega]
  have u : around v = around f := by
    unfold around
    rw [r 0 0 (by decide) (by decide),
        r 1 0 (by decide) (by decide),
        r 2 0 (by decide) (by decide),
        r 0 1 (by decide) (by decide),
        r 2 1 (by decide) (by decide),
        r 0 2 (by decide) (by decide),
        r 1 2 (by decide) (by decide),
        r 2 2 (by decide) (by decide)]
  have j : f 1 1 = 0 ∨ f 1 1 = 1 ∧ 2 * around f ≤ 8 :=
    (Fold.Strip.template_law 0).law a b ab.1 ab.2.1
  rw [r _ _ (by decide) (by decide),u]
  omega

end GuardStrips.SquareHall.RigidCut.Cost.Twin
