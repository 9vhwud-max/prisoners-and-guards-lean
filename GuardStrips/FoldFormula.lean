import GuardStrips.FoldStrip

/-! # The exact population in a ten-step diagonal period

The template gives a witness, including at small widths. The five
initial counts come from the seam masks. Each additional signed
offset contributes six cells independently of parity. -/
namespace GuardStrips.SquareHall.Fold.Strip
open Rings
set_option maxHeartbeats 2000000

private theorem translated (x y : Nat) :
    reference (2*(x+y)+100) (x+10) (y+10) = template x y := by
  rw [nw_reference (by omega) (by omega)]
  exact template_period x y 1

theorem template_law (w : Nat) : Law w template := by
  refine ⟨?_,template_period,fun _ _ _ => rfl,?_⟩
  · intro x y
    rw [← translated x y]
    exact bit (BandRepair.repaired_legal _ (by omega)) (by omega) (by omega)
  intro x y hx hy
  let n := 2*(x+y)+100
  have ok : legal n (reference n) := BandRepair.repaired_legal _ (by unfold n;omega)
  have src := ok (x+10) (y+10) (by unfold n;omega) (by unfold n;omega)
  let a := fun i j => template (x+i-1) (y+j-1)
  have e (i j : Nat) (hi : i≤2) (hj : j≤2) :
      window (reference n) n (x+10) (y+10) i j = a i j := by
    unfold window pad a
    rw [ite_eq_right (by unfold n;omega),nw_reference (by omega) (by unfold n;omega)]
    rw [show x+10+i-1=x+i-1+10 by omega,show y+10+j-1=y+j-1+10 by omega]
    exact template_period _ _ 1
  have sides : span n (x+10) * span n (y+10) - 1 = 8 := by
    simp [span,show x+10+1<n by unfold n;omega,show y+10+1<n by unfold n;omega]
  have r : around (window (reference n) n (x+10) (y+10)) = around a := by
    unfold around
    rw [e 0 0 (by decide) (by decide),e 1 0 (by decide) (by decide),
      e 2 0 (by decide) (by decide),e 0 1 (by decide) (by decide),
      e 2 1 (by decide) (by decide),e 0 2 (by decide) (by decide),
      e 1 2 (by decide) (by decide),e 2 2 (by decide) (by decide)]
  have mid : reference n (x+10) (y+10) = a 1 1 := translated x y
  rw [sides,r,mid] at src
  exact src

private def line (d : Nat) (b : Bool) : List Point :=
  (List.range 10).map (fun i =>
    if b then (i+12,i+12+d) else (i+12+d,i+12))

private def layers : Nat → List Point
  | 0 => line 0 false
  | w+1 => layers w ++ line (w+1) false ++ line (w+1) true

private theorem line_mem (p : Point) (d : Nat) (b : Bool) :
    p ∈ line d b ↔ 12 ≤ min p.1 p.2 ∧ min p.1 p.2 < 22 ∧
      (if b then p.2=p.1+d else p.1=p.2+d) := by
  rcases p with ⟨x,y⟩
  unfold line
  rw [List.mem_map]
  constructor
  · rintro ⟨i,m,e⟩
    have := List.mem_range.mp m
    cases b <;> simp at e ⊢ <;> omega
  intro h
  refine ⟨min x y-12,List.mem_range.mpr (by simp only at h;omega),?_⟩
  cases b <;> simp at h ⊢ <;> omega

private theorem layers_mem (p : Point) (w : Nat) : p ∈ layers w ↔ ring w p := by
  induction w with
  | zero =>
    rw [layers,line_mem]
    simp only [ring,Bool.false_eq_true,ite_false]
    omega
  | succ w ih =>
    rw [layers,List.mem_append,List.mem_append,line_mem,line_mem,ih]
    simp only [ring,Bool.false_eq_true,ite_false,ite_true]
    omega

private theorem line_nodup (d : Nat) (b : Bool) : (line d b).Nodup := by
  unfold line
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ List.nodup_range
  intro i j ne e
  cases b <;> simp at e <;> omega

private theorem layers_nodup (w : Nat) : (layers w).Nodup := by
  induction w with
  | zero => exact line_nodup 0 false
  | succ w ih =>
    rw [layers,List.nodup_iff_pairwise_ne,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ih,line_nodup _ _,?_⟩,line_nodup _ _,?_⟩
    · intro p m q l eq
      subst q
      simp only [line_mem,layers_mem,ring,Bool.false_eq_true,ite_false] at m l
      omega
    intro p m q l eq
    subst q
    simp only [List.mem_append,line_mem,layers_mem,ring,Bool.false_eq_true,ite_false,ite_true] at m l
    omega

private def scoreOf (u : Field) (xs : List Point) :=
  (xs.map (fun p => u p.1 p.2)).sum

private theorem counted (w : Nat) (u : Field) : population w u = scoreOf u (layers w) := by
  let take := fun p => decide (ring w p)
  have perm : ((cells (size w)).filter take).Perm (layers w) := by
    apply (List.perm_ext_iff_of_nodup ((cells_nodup _).filter _) (layers_nodup w)).mpr
    intro p
    simp only [List.mem_filter,take,decide_eq_true_eq,layers_mem]
    exact ⟨And.right,fun h => ⟨zone_mem (inner (ring_NW h)),h⟩⟩
  have same {l r : List Point} (p : l.Perm r) : scoreOf u l = scoreOf u r := by
    unfold scoreOf
    induction p with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
    | swap => simp only [List.map_cons,List.sum_cons];omega
    | trans _ _ a b => exact a.trans b
  rw [←same perm]
  unfold population scoreOf
  generalize cells (size w) = xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,take,decide_eq_true_eq] at *
    split <;> simp [ih]

private theorem arm (d : Nat) (hd : 5≤d) (b : Bool) :
    scoreOf template (line d b) = 6 := by
  have eq : scoreOf template (line d b) = scoreOf template (line (6+d%2) b) := by
    unfold scoreOf line
    rw [List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have u : ¬(i+12+d ≤ i+12+4) := by omega
    have v : ¬(i+12+(6+d%2) ≤ i+12+4) := by omega
    cases b <;> simp [template,Diagonal.corner,u,v,Diagonal.stripe] <;>
      split <;> (try split) <;> omega
  rw [eq]
  have h : d%2=0 ∨ d%2=1 := by omega
  rcases h with h|h <;> rw [h] <;> cases b <;> decide +kernel

def optimum (w : Nat) :=
  match w with
  | 0 => 6
  | 1 => 18
  | 2 => 29
  | 3 => 42
  | k+4 => 12*(k+4)+5

theorem formula (w : Nat) : population w template = optimum w := by
  rw [counted]
  induction w with
  | zero => decide +kernel
  | succ w ih =>
    by_cases small : w<4
    · have r : w=0 ∨ w=1 ∨ w=2 ∨ w=3 := by omega
      rcases r with rfl|rfl|rfl|rfl <;> decide +kernel
    have more (xs ys : List Point) : scoreOf template (xs++ys) =
        scoreOf template xs + scoreOf template ys := by simp [scoreOf]
    rw [layers,more,more,ih,arm _ (by omega),arm _ (by omega)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤w by omega)
    rw [Nat.add_comm 4 k]
    simp only [optimum]
    omega

theorem exact_period (w : Nat) : population w template = optimum w ∧
    Law w template ∧ ∀ u, Law w u → population w u ≤ optimum w := by
  refine ⟨formula w,template_law w,?_⟩
  intro u h
  exact Nat.le_trans (upper h) (Nat.le_of_eq (formula w))

end GuardStrips.SquareHall.Fold.Strip
