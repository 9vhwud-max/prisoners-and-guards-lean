import GuardStrips.TraceHall

/-! # Full diagonal lift of a finite list of edits

Every member of every deletion class is removed, not just a chosen
translation. To check all king windows it suffices to test centres with
minimum coordinate in [10,19] near the edited band. -/
namespace GuardStrips.SquareHall.RigidCut.FoldExample
open Rings
set_option maxHeartbeats 1800000

def key (p : Point) : Int × Nat := ((p.1:Int)-p.2,p.2%10)
def classes (X : List Point) := (X.map key).eraseDups

def lift (A D : List Point) : Field := fun x y =>
  if key (x,y) ∈ A.map key then 1
  else if key (x,y) ∈ D.map key then 0
  else template x y

def view (f : Field) (x y : Nat) : Field := fun i j => f (x+i-1) (y+j-1)

def Safe (A D : List Point) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → test 8 (view (lift A D) x y)

def strip (p : Point) := decide (p.1 ≤ p.2+10 ∧ p.2 ≤ p.1+10)

def checkLift (A D : List Point) :=
  (A ++ D).all strip &&
    (cells 32).all fun p => decide (test 8 (view (lift A D) p.1 p.2) ∨
      min p.1 p.2 < 10 ∨ 20 ≤ min p.1 p.2)

private theorem background {x y : Nat} (l : 1 ≤ x) (r : 1 ≤ y) :
    test 8 (view template x y) := by
  let n := 2*x + 2*y + 100
  have size : 2*x + 2*y + 100 = n := rfl
  have ok := BandRepair.repaired_legal n (by omega) (x+10) (y+10) (by omega) (by omega)
  have eq (i j : Nat) (a : i ≤ 2) (b : j ≤ 2) :
      window (reference n) n (x+10) (y+10) i j = view template x y i j := by
    unfold view window pad
    rw [ite_eq_right (by omega),nw_reference (by omega) (by omega),
      show x+10+i-1=x+i-1+10*1 by omega,show y+10+j-1=y+j-1+10*1 by omega,
      template_period]
  apply test_transfer (d':=span n (x+10)*span n (y+10)-1) (v:=window (reference n) n (x+10) (y+10))
  · simp [span,show x+10+1<n by omega,show y+10+1<n by omega]
  · exact fun _ _ a b => (eq _ _ a b).symm
  unfold test
  have h : window (reference n) n (x+10) (y+10) 1 1 = reference n (x+10) (y+10) := by
    unfold window pad
    rw [ite_eq_right (by omega)]
    rfl
  rw [h]
  exact ok

theorem periodic (A D : List Point) (x y k : Nat) :
    lift A D (x+10*k) (y+10*k) = lift A D x y := by
  have p : key (x+10*k,y+10*k) = key (x,y) := by simp only [key,Prod.ext_iff];omega
  simp only [lift,p,template_period]

theorem safe_of_check {A D : List Point} (pass : checkLift A D = true) : Safe A D := by
  simp only [checkLift,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
  intro x y hx hy
  by_cases far : x > y+12 ∨ y > x+12
  · apply test_transfer rfl _ (background hx hy)
    intro i j hi hj
    have outside (p : Point) (a : p ∈ A ++ D) : key p ≠ key (x+i-1,y+j-1) := by
      have b := pass.1 _ a
      simp only [strip,decide_eq_true_eq] at b
      intro ne
      have e := congrArg Prod.fst ne
      simp only [key] at e
      omega
    have noA : key (x+i-1,y+j-1) ∉ A.map key := by
      intro m
      obtain ⟨p,a,h⟩ := List.mem_map.mp m
      exact outside p (List.mem_append.mpr (.inl a)) h
    have noD : key (x+i-1,y+j-1) ∉ D.map key := by
      intro m
      obtain ⟨p,a,h⟩ := List.mem_map.mp m
      exact outside p (List.mem_append.mpr (.inr a)) h
    simp only [view,lift,noA,noD,ite_false]
  let k := min x y / 10
  let u := x+10-10*k
  let v := y+10-10*k
  have q : 10*k ≤ min x y ∧ min x y < 10*k+10 := by unfold k; omega
  have lo : 10 ≤ min u v ∧ min u v < 20 := by unfold u v;omega
  have mx : u < 32 ∧ v < 32 := by unfold u v;omega
  have same : x+10 = u+10*k ∧ y+10 = v+10*k := by unfold u v;omega
  have ok : test 8 (view (lift A D) u v) :=
    (pass.2 (u,v) (cells_mem.mpr mx)).resolve_right (by simp only; omega)
  apply test_transfer rfl _ ok
  intro i j hi hj
  unfold view
  rw [← periodic A D (u+i-1) (v+j-1) k,← periodic A D (x+i-1) (y+j-1) 1,
    show u+i-1+10*k=x+i-1+10*1 by omega,show v+j-1+10*k=y+j-1+10*1 by omega]

end GuardStrips.SquareHall.RigidCut.FoldExample
