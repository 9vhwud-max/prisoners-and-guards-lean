import GuardStrips.CircuitCostFill

/-! # Five colours for every vacant template site

The graph uses Chebyshev distance at most two. There is no bound on
the width of the band. A clique of five shows that four colours cannot
work on this graph. Simultaneous freeness of the clique is not claimed.
-/
namespace GuardStrips.SquareHall.RigidCut.Cost.Cloud
open Rings Hall
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

/-- Rows: offsets x-y=-4..4, left exterior (y-x)%10,
right exterior (x-y)%10. Columns: min(x,y)%10. Zero is unused. -/
def colours : List (List Nat) := [
  [0,4,0,2,0,0,5,0,0,5],
  [0,2,0,0,3,0,4,0,3,0],
  [0,3,0,1,0,0,2,0,0,2],
  [0,4,0,0,4,0,5,0,1,0],
  [0,1,0,5,0,0,1,0,0,4],
  [5,0,0,3,2,0,0,3,0,0],
  [0,2,0,0,5,0,4,5,0,3],
  [0,1,0,0,3,0,0,0,2,0],
  [3,0,4,0,2,0,1,0,0,4],
  [0,1,0,5,0,0,4,0,0,4],
  [0,4,0,0,3,0,2,0,1,0],
  [0,3,0,1,0,0,3,0,0,2],
  [0,2,0,0,5,0,4,0,3,0],
  [0,4,0,2,0,0,5,0,0,5],
  [0,3,0,0,1,0,2,0,4,0],
  [0,5,0,4,0,0,1,0,0,1],
  [0,1,0,0,3,0,5,0,3,0],
  [0,3,0,2,0,0,2,0,0,2],
  [0,5,0,0,4,0,1,0,5,0],
  [0,5,0,4,0,0,1,0,0,1],
  [0,1,0,0,2,0,4,0,5,0],
  [0,2,0,5,0,0,2,0,0,3],
  [0,3,0,0,3,0,1,0,2,0],
  [0,1,0,4,0,0,4,0,0,4],
  [0,2,0,0,5,0,3,0,1,0],
  [0,3,0,1,0,0,5,0,0,5],
  [0,5,0,0,2,0,4,0,2,0],
  [0,2,0,3,0,0,3,0,0,4],
  [0,4,0,0,1,0,5,0,3,0]]

private def row (x y : Nat) :=
  if x+5≤y then 9+(y-x)%10 else if y+5≤x then 19+(x-y)%10 else x+4-y

def colour (p : Point) :=
  (((colours[row p.1 p.2]?).getD [])[min p.1 p.2 % 10]?).getD 0

private def state (x y : Nat) := (template x y, colour (x,y))

private def good (i j : Nat) (u v : Nat × Nat) : Bool :=
  decide (u.1=0 → (1 ≤ u.2 ∧ u.2 ≤ 5) ∧ (v.1=0 → u.2=v.2 → i=2 ∧ j=2))

private def probe (x y i j : Nat) : Bool :=
  good i j (state x y) (state (x+i-2) (y+j-2))

private theorem table : ∀ a : Fin 10, ∀ b : Fin 19, ∀ i j : Fin 5,
    probe (10+a.val) (10+a.val+b.val) i.val j.val = true ∧
    probe (10+a.val+b.val) (10+a.val) i.val j.val = true := by native_decide

private theorem period (x y k : Nat) :
    state (x+10*k) (y+10*k) = state x y := by
  have e : row (x+10*k) (y+10*k) = row x y := by
    unfold row
    repeat' first | split | omega
  simp only [state,template_period,colour,e,
    show min (x+10*k) (y+10*k) % 10 = min x y % 10 by omega]

private theorem far (a b c : Nat) (h : a+5≤b) (l : a+5≤c) (e : b%10=c%10) :
    state a b = state a c ∧ state b a = state c a := by
  have sb : Diagonal.stripe a b = Diagonal.stripe a c := by
    unfold Diagonal.stripe
    split
    · rfl
    split
    · rfl
    omega
  have r : row a b = row a c ∧ row b a = row c a := by
    unfold row
    constructor <;> repeat' first | split | omega
  have w := show a ≤ b by omega
  have z := show a ≤ c by omega
  simp only [state,colour,Wing.left_stripe a b w,Wing.left_stripe a c z,
    Wing.right_stripe b a (by omega),Wing.right_stripe c a (by omega),sb,r.1,r.2,
    Nat.min_eq_left w,Nat.min_eq_left z,Nat.min_eq_right w,Nat.min_eq_right z,and_self]

private theorem pair (x d i j : Nat) (hx : 12≤x) (hi : i≤4) (hj : j≤4) :
    probe x (x+d) i j = true ∧ probe (x+d) x i j = true := by
  let a := 10+x%10
  let b := if d≤8 then d else 9+(d+1)%10
  let k := x/10-1
  have hw (u v : Nat) (hu : u≤4) (hv : v≤4) :
      state (x+u-2) (x+d+v-2) = state (a+u-2) (a+b+v-2) ∧
      state (x+d+v-2) (x+u-2) = state (a+b+v-2) (a+u-2) := by
    have e : x=a+10*k := by unfold a k;omega
    rw [show x+u-2=a+u-2+10*k by unfold a at *;omega,
      show x+d+v-2=a+d+v-2+10*k by unfold a at *;omega,period,period]
    unfold b
    split
    · exact ⟨rfl,rfl⟩
    exact far _ _ _ (by omega) (by omega) (by omega)
  have c := hw 2 2 (by decide) (by decide)
  simp only [Nat.add_sub_cancel] at c
  unfold probe
  rw [c.1,c.2,(hw i j hi hj).1,(hw j i hj hi).2]
  exact table ⟨x%10,by omega⟩ ⟨b,by unfold b;split <;> omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩

private theorem all (x y i j : Nat) (hx : 12≤x) (hy : 12≤y) (hi : i≤4) (hj : j≤4) :
    probe x y i j = true := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (pair x d i j hx hi hj).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (pair y d i j hy hi hj).2

def Vacant (p : Point) := 12 ≤ p.1 ∧ 12 ≤ p.2 ∧ template p.1 p.2 = 0

variable {p q : Point}

theorem bounds (a : Vacant p) : 1 ≤ colour p ∧ colour p ≤ 5 := by
  have u := all p.1 p.2 0 0 a.1 a.2.1 (by decide) (by decide)
  unfold probe good at u
  exact ((of_decide_eq_true u) a.2.2).1

theorem proper (a : Vacant p) (b : Vacant q) (c : close p q) (e : colour p = colour q) :
    p = q := by
  unfold close at c
  have u := all p.1 p.2 (q.1+2-p.1) (q.2+2-p.2) a.1 a.2.1 (by omega) (by omega)
  simp only [probe,good,state,decide_eq_true_eq,Prod.eta,
    show p.1+(q.1+2-p.1)-2=q.1 by omega,show p.2+(q.2+2-p.2)-2=q.2 by omega] at u
  have := (u a.2.2).2 b.2.2 e
  exact Prod.ext (by omega) (by omega)

def clique : List Point := [(13,13),(13,15),(14,13),(14,15),(15,14)]

theorem optimal (k : Nat) (f : Point → Nat)
    (range : ∀ x, Vacant x → f x < k)
    (inj : ∀ x y, Vacant x → Vacant y → close x y → f x = f y → x = y) :
    5 ≤ k := by
  have vac : ∀ x ∈ clique, Vacant x := by unfold Vacant;decide
  have adj : ∀ x ∈ clique, ∀ y ∈ clique, close x y := by unfold close;decide
  have nd : (clique.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (show clique.Nodup by decide)
    exact fun {x y} a b ne e => ne (inj x y (vac x a) (vac y b) (adj x a y b) e)
  have sub : clique.map f ⊆ List.range k := by
    intro j m
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (range x (vac x a))
  have h := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range] at h
  exact h

end GuardStrips.SquareHall.RigidCut.Cost.Cloud
