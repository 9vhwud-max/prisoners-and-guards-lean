import GuardStrips.LayerSix

/-! # Six incidences per period, not just for the first period

Potential for a directed edge. The only local conditions used are a
change of template bit, distance at most two, and an occupied midpoint
for a forward step (2,2). No finite bound on the board size is imposed.
The four-edge-block argument in LayerSix is a separate proof. -/
namespace GuardStrips.SquareHall.Layer.Wall
open Rings Hall RigidCut
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

/-- Exterior even and odd offsets, then offsets -4 through +7.
Columns indexed by min(x,y) modulo ten. -/
def charges : List (List Nat) := [
  [0,1,1,0,0,2,2,0,4,2],
  [2,2,0,4,2,0,1,1,0,0],
  [0,1,1,0,0,2,2,1,4,3],
  [2,2,0,4,2,0,2,1,0,0],
  [0,1,1,1,0,3,2,0,4,2],
  [2,2,2,4,4,0,1,1,0,0],
  [0,3,1,0,0,2,2,0,4,2],
  [2,0,4,2,0,0,2,2,0,4],
  [5,1,0,3,2,0,0,1,1,0],
  [8,4,0,6,2,1,4,0,6,2],
  [1,0,1,1,5,1,0,0,2,2],
  [2,2,0,4,2,4,0,0,0,0],
  [0,1,1,0,1,2,3,0,5,2],
  [2,2,0,4,2,0,1,2,0,0]]

private def row (x y : Nat) :=
  if x+4<y ∨ y+7<x then (x+y)%2 else x+6-y

def potential (p : Point) :=
  (((charges[row p.1 p.2]?).getD [])[min p.1 p.2 % 10]?).getD 0

private def state (x y : Nat) := (template x y, potential (x,y))

private def good (i j : Nat) (u v m : Nat × Nat) : Bool :=
  decide ((u.1=0 → u.2≤6) ∧
    (u.1 ≠ v.1 → (i=4 → j=4 → m.1=1) → 3*(i+j)+u.2 ≤ v.2+22))

private def probe (x y i j : Nat) : Bool :=
  good i j (state x y) (state (x+i-2) (y+j-2)) (state (x+1) (y+1))

private theorem table : ∀ a : Fin 10, ∀ b : Fin 14, ∀ i j : Fin 5,
    probe (10+a.val) (10+a.val+b.val) i.val j.val = true ∧
    probe (10+a.val+b.val) (10+a.val) i.val j.val = true := by native_decide

private theorem period (x y k : Nat) :
    state (x+10*k) (y+10*k) = state x y := by
  have e : row (x+10*k) (y+10*k) = row x y := by
    unfold row
    split <;> split <;> omega
  simp only [state,template_period,potential,e,
    show min (x+10*k) (y+10*k) % 10 = min x y % 10 by omega]

private theorem far (a b c : Nat) (h : a+8≤b) (l : a+8≤c) (e : b%2=c%2) :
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
    constructor <;> split <;> split <;> omega
  have w := show a ≤ b by omega
  have z := show a ≤ c by omega
  simp only [state,potential,Wing.left_stripe a b w,Wing.left_stripe a c z,
    Wing.right_stripe b a (by omega),Wing.right_stripe c a (by omega),sb,r.1,r.2,
    Nat.min_eq_left w,Nat.min_eq_left z,Nat.min_eq_right w,Nat.min_eq_right z,and_self]

private theorem pair (x d i j : Nat) (hx : 12≤x) (hi : i≤4) (hj : j≤4) :
    probe x (x+d) i j = true ∧ probe (x+d) x i j = true := by
  let a := 10+x%10
  let b := if d≤11 then d else 12+d%2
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
  have m := hw 3 3 (by decide) (by decide)
  have back (u : Nat) : u+3-2=u+1 := by omega
  simp only [Nat.add_sub_cancel,back] at c m
  unfold probe
  rw [c.1,c.2,m.1,m.2,(hw i j hi hj).1,(hw j i hj hi).2]
  exact table ⟨x%10,by omega⟩ ⟨b,by unfold b;split <;> omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩

private theorem all (x y i j : Nat) (hx : 12≤x) (hy : 12≤y) (hi : i≤4) (hj : j≤4) :
    probe x y i j = true := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (pair x d i j hx hi hj).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (pair y d i j hy hi hj).2

variable {n k t : Nat} {f : Field} {p q : Point}

private theorem add_bit (a : NW n p) (m : p ∈ plus n f) : template p.1 p.2 = 0 := by
  unfold NW at a
  rw [← nw_reference (n:=n) (by omega) (by omega)]
  exact (extras_mem.mp m).2.2.2

private theorem del_bit (a : NW n p) (m : p ∈ minus n f) : template p.1 p.2 = 1 := by
  unfold NW at a
  rw [← nw_reference (n:=n) (by omega) (by omega)]
  exact (holes_mem.mp m).2.2.1

theorem potential_bound (a : NW n p) (m : p ∈ plus n f) : potential p ≤ 6 := by
  have u := all p.1 p.2 0 0 a.1.1 a.2.1 (by decide) (by decide)
  simp only [probe,good,decide_eq_true_eq] at u
  exact u.1 (add_bit a m)

private theorem midpoint (a : NW n p) (e : Active n f p q ∨ Active n f q p)
    (h : q.1+2-p.1=4) (l : q.2+2-p.2=4) : template (p.1+1) (p.2+1) = 1 := by
  have ex : ∃ z, sees z p ∧ sees z q ∧ (reference n z.1 z.2=1 ∨ z=p ∨ z=q) := by
    rcases e with ⟨z,_,u,v,d,_⟩|⟨z,_,v,u,d,_⟩
    · exact ⟨z,u,v,d.imp_right Or.inl⟩
    exact ⟨z,u,v,d.imp_right Or.inr⟩
  obtain ⟨z,u,v,d⟩ := ex
  unfold sees at u v
  unfold NW at a
  rw [← nw_reference (n:=n) (by omega) (by omega),
    show p.1+1=z.1 by omega,show p.2+1=z.2 by omega]
  rcases d with d|rfl|rfl
  · exact d
  · omega
  omega

private theorem step (a : NW n p) (e : Active n f p q ∨ Active n f q p)
    (diff : template p.1 p.2 ≠ template q.1 q.2) :
    3*(q.1+q.2)+potential p ≤ 3*(p.1+p.2)+potential q+10 := by
  have c : close p q := e.elim active_close (fun h => close_comm.mp (active_close h))
  unfold close at c
  have u := all p.1 p.2 (q.1+2-p.1) (q.2+2-p.2) a.1.1 a.2.1 (by omega) (by omega)
  simp only [probe,good,decide_eq_true_eq,state,Prod.eta,
    show p.1+(q.1+2-p.1)-2=q.1 by omega,show p.2+(q.2+2-p.2)-2=q.2 by omega] at u
  have := u.2 diff (midpoint a e)
  omega

/-- A four-unit diagonal step is allowed only when it spends enough
potential. This inequality also controls arbitrary reversals. -/
theorem Walk.charge (a : Walk n f p q k)
    (supp : ∀ r ∈ changeSet n f (reference n), NW n r) :
    3*(q.1+q.2)+potential p ≤ 3*(p.1+p.2)+potential q+10*k := by
  induction a with
  | here => omega
  | add _ ma mq e ih =>
    have sa := supp _ (List.mem_append.mpr (.inr ma))
    have sq := supp _ (List.mem_append.mpr (.inl mq))
    have := step sa (.inr e) (by rw [del_bit sa ma,add_bit sq mq];decide)
    omega
  | del _ ma mq e ih =>
    have sa := supp _ (List.mem_append.mpr (.inl ma))
    have sq := supp _ (List.mem_append.mpr (.inr mq))
    have := step sa (.inl e) (by rw [add_bit sa ma,del_bit sq mq];decide)
    omega

/-- The bound holds for every active walk between these requests,
not just for a shortest walk or the particular pair returned below. -/
theorem Walk.six_per_period (a : Walk n f p q k)
    (supp : ∀ r ∈ changeSet n f (reference n), NW n r)
    (mp : p ∈ plus n f) (mq : q ∈ plus n f)
    (c : close q (p.1+10*t,p.2+10*t)) : 6*t ≤ k := by
  have := a.charge supp
  have := potential_bound (supp _ (List.mem_append.mpr (.inl mq))) mq
  have := (a.parity mp).1 mq
  simp only [close] at c
  omega

theorem obstruction_periods (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (no : ¬ ∃ bs, Split (plus n f) (minus n f) bs) :
    ∃ p ∈ plus n f, ∃ q ∈ plus n f, ∃ t k : Nat, 0<t ∧
      close q (p.1+10*t,p.2+10*t) ∧ Walk n f p q k ∧
      (∀ j, Walk n f p q j → k ≤ j) ∧
      6*t ≤ k ∧ 3*t+1 ≤ count (plus n f) (Linked n f p) := by
  obtain ⟨p,mp,q,mq,t,k,ht,c,w,_⟩ := obstruction hn ok supp no
  obtain ⟨l,a,m⟩ := w.shortest
  have len := a.six_per_period supp mp mq c
  have := a.population mp mq m
  exact ⟨p,mp,q,mq,t,l,ht,c,a,m,len,by omega⟩

end GuardStrips.SquareHall.Layer.Wall
