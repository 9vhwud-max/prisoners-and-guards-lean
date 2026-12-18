import GuardStrips.FoldLaw
import GuardStrips.FoldCount

/-! # Every local phase test is realized on large ordinary boards

Near any retained insertion, a reflected comparison window from the
periodic pattern dominates the entire final stack, even if the earlier
partial stacks were not legal. Away from insertions use the reference.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

private theorem axis {n N t x z : Nat} (e : Bool) (big : n+20*t+1≤N)
    (reg : 12≤x ∧ 2*x+54≤n)
    (l : z ≤ (if e then N-1-(x+10*t) else x+10*t)+1)
    (r : (if e then N-1-(x+10*t) else x+10*t) ≤ z+1) :
    0<z ∧ z+1<N ∧ ∃ a, 1≤a ∧ a+1<n ∧ x≤a+1 ∧ a≤x+1 ∧ ∀ i, i≤2 →
      let u := a+rev e i-1
      u≤x+2 ∧ x≤u+2 ∧ (if e then N-1-(u+10*t) else u+10*t) = z+i-1 := by
  refine ⟨?_,?_,(if e then N-1-z else z)-10*t,?_,?_,?_,?_,?_⟩
  · split at l <;> split at r <;> omega
  · split at l <;> split at r <;> omega
  · cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  · cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  · cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  · cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  intro i hi
  cases e <;> simp only [rev,Bool.false_eq_true,ite_true,ite_false] at * <;> omega

private theorem reflect (e s : Bool) (u : Field) :
    around (fun i j => u (rev e i) (rev s j)) = around u := by
  cases e <;> cases s <;> simp [around,rev] <;> omega

private theorem under {N x y : Nat} {g u : Field}
    (hx : 0<x ∧ x+1<N) (hy : 0<y ∧ y+1<N)
    (a : test 8 u) (e s : Bool)
    (l : ∀ i j, i≤2 → j≤2 → window g N x y i j ≤ u (rev e i) (rev s j)) :
    g x y = 0 ∨ (g x y = 1 ∧ 2*around (window g N x y) ≤ span N x * span N y - 1) := by
  have mid := l 1 1 (by decide) (by decide)
  have one (v : Bool) : rev v 1 = 1 := by cases v <;> rfl
  rw [one,one] at mid
  unfold window pad at mid
  rw [ite_eq_right (by omega)] at mid
  have mv : g x y ≤ u 1 1 := mid
  have small : around (window g N x y) ≤ around u := by
    rw [← reflect e s u]
    unfold around
    repeat' first | apply Nat.add_le_add | exact l _ _ (by decide) (by decide)
  simp only [span,ite_eq_right (show x≠0 by omega),ite_eq_right (show y≠0 by omega),
    ite_eq_left hx.2,ite_eq_left hy.2]
  unfold test at a
  omega

theorem realizes {n N k : Nat} {f : Field} {s : Point → Prop}
    (hn : 20≤n) (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) (adm : Admissible n f s) :
    legal N (stack n N k f s (4*k)) := by
  intro x y hx hy
  by_cases hit : ∃ h, h<4*k ∧ ∃ p ∈ plus n f, live n k h s p ∧ sees (x,y) (slot n N h p)
  · obtain ⟨h,lt,p,m,livep,near⟩ := hit
    have reg := supp p (List.mem_append.mpr (.inl m))
    have room : n+20*(h/4)+1≤N := by omega
    unfold slot at near
    rw [img (zone_mem (inner reg))] at near
    simp only [sees,cornerAt] at near
    obtain ⟨x0,x1,a,l,r,al,ar,A⟩ := axis (east h) room reg.1 near.1 near.2.1
    obtain ⟨y0,y1,b,u,v,bl,br,B⟩ := axis (south h) room reg.2 near.2.2.1 near.2.2.2
    have t := adm p m livep.2.2 (a,b) ⟨ar,al,br,bl⟩
    apply under ⟨x0,x1⟩ ⟨y0,y1⟩ t (east h) (south h)
    intro i j hi hj
    obtain ⟨l1,l2,l3⟩ := A i hi
    obtain ⟨u1,u2,u3⟩ := B j hj
    let q : Point := (a+rev (east h) i-1,b+rev (south h) j-1)
    have edge : close p q := ⟨l2,l1,u2,u1⟩
    have mq : q ∈ cells n := by
      unfold close at edge
      unfold NW at reg
      rw [cells_mem]; omega
    have eq := pattern_bound (s:=s) big odd supp (fun x y => binary (by omega) x y) reg edge
      livep.1 livep.2.1
    unfold slot at eq
    rw [img mq] at eq
    simp only [q,cornerAt,l3,u3] at eq
    unfold window pad
    rw [ite_eq_right (by omega)]
    exact eq
  · have bk : legal N (reference N) := BandRepair.repaired_legal N (by omega)
    apply dominated bk hx hy hx hy (Nat.le_refl _) false false
    intro i j hi hj
    simp only [window,pad,rev,Bool.false_eq_true,ite_false]
    split
    · exact Nat.le_refl _
    rcases present_or_old N f s n k (4*k) (x+i-1,y+j-1) with ⟨h,lt,p,m,u,e⟩|le
    · exact False.elim (hit ⟨h,lt,p,m,u,by rw [e];simp only [sees];omega⟩)
    exact le

end GuardStrips.SquareHall.Fold
