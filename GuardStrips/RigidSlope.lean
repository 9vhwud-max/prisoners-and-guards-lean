import GuardStrips.RigidLoop
import GuardStrips.RigidPad

/-!
# Exact correspondence between the strip slope and cylinder ratios

Take *any* eventual translation certificate. Its gain per step equals
the largest population per column of a cylinder, not only a supremum.
The argument uses a repeated pair on an aligned grid of cut positions;
in particular it does not rely on a claimed period or on a numerical
maximum-cycle-mean routine.
-/
namespace GuardStrips.Rigid

def Tail (h a p d : Nat) := ∀ n, a≤n →
  ∃ s u, Result h n s u ∧ Result h (n+p) (s+d) u

variable {h a p d n s t L : Nat} {u v : Bool} {f : Grid}

private theorem same_value (b : Result h n s u) (c : Result h n t v) : s=t := by
  have ⟨x, hx, ex, _⟩ := b.2
  have ⟨y, hy, ey, _⟩ := c.2
  have l := b.1 _ hy
  have r := c.1 _ hx
  omega

theorem Tail.jump (tail : Tail h a p d) (lo : a≤n)
    (base : Result h n s u) (k : Nat) :
    ∃ v, Result h (n+k*p) (s+k*d) v := by
  induction k with
  | zero => simpa using (show ∃ v, Result h n s v from ⟨u,base⟩)
  | succ k ih =>
    obtain ⟨v, r⟩ := ih
    obtain ⟨z,b,q,next⟩ := tail (n+k*p) (by omega)
    rw [same_value q r] at next
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨b,next⟩

/-- Repeated copies of a cylinder can be used at any multiple of its period. -/
theorem repeated (cy : Cylinder f h L) (k : Nat) :
    Cylinder f h (k*L) ∧ total h (k*L) f = k*total h L f := by
  have px (m : Nat) : PX f (m*L) := by
    induction m with
    | zero => simp [PX]
    | succ m ih =>
      intro i j
      rw [Nat.succ_mul,← Nat.add_assoc,cy.px,ih]
  refine ⟨⟨cy.bin,px k,cy.top,cy.body,cy.bottom⟩,?_⟩
  have cycle (i j n : Nat) : sum (n*L+j) (f i) =
      sum (n*L) (f i) + sum j (f i) := by
    induction j with
    | zero => simp [sum]
    | succ j ih =>
      rw [← Nat.add_assoc, sum_step, ih, Nat.add_comm (n*L) j,px n,
        sum_step j,Nat.add_assoc]
  induction k with
  | zero =>
    have z (m : Nat) : sum m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ n ih => rw [sum_step,ih]
    rw [Nat.zero_mul,Nat.zero_mul]
    exact z h
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← ih]
    simp only [total,cycle,sum_add]

/-- Any cylinder has at most the eventual strip slope. -/
theorem Tail.dominates (tail : Tail h a p d) (hh : 2≤h)
    (hw : 3≤L) (cy : Cylinder f h L) :
    p * total h L f ≤ L*d := by
  have l : a ≤ a*L+2 := by
    have t := Nat.mul_le_mul_left a (by omega : 1≤L)
    omega
  obtain ⟨b,v,base,_⟩ := tail _ l
  let k := b+1
  obtain ⟨_,opt⟩ := tail.jump l base (k*L)
  obtain ⟨c,same⟩ := repeated cy (a+k*p)
  obtain ⟨x,valid,count⟩ := pad_cylinder hh c
  rw [show (a+k*p)*L+2=a*L+2+k*L*p by rw [Nat.add_mul,Nat.mul_right_comm k];omega] at valid
  have upper := opt.1 x valid
  rw [count,same,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at upper
  apply Classical.byContradiction
  intro bad
  have q := Nat.mul_le_mul_left k (show L*d+1 ≤ p*total h L f by omega)
  rw [Nat.mul_add,Nat.mul_one] at q
  have kb : b<k := by unfold k; omega
  omega

private theorem pair_dup (h r : Nat) (x : Board h) :
    ∃ i j, i<j ∧ j≤(2^h)^2 ∧
      column x (i*r)=column x (j*r) ∧ column x (i*r+1)=column x (j*r+1) := by
  let f := fun n b : Nat => (column x (n*r+b)).val
  obtain ⟨i,j,ij,lim,same⟩ := duplicate_of_bounded [0,1] f (2^h)
    (fun n b => (column x (n*r+b)).isLt)
  exact ⟨i,j,ij,lim,Fin.ext (same 0 (by simp)),Fin.ext (same 1 (by simp))⟩

/-- A repeat in one sufficiently long optimal board gives a cylinder
attaining at least the slope. No compactness or limiting assumption. -/
theorem Tail.attains (tail : Tail h a p d) (hh : 2≤h) (ha : 3≤a) (hp : 0<p) :
    ∃ f : Grid, ∃ L, 3≤L ∧ L≤(2^h)^2*(3*p) ∧ Cylinder f h L ∧
      p * total h L f = L*d := by
  let r := 3*p
  let m := (2^h)^2
  let N := a+m*r
  obtain ⟨S,v,res,_⟩ := tail N (by unfold N; omega)
  obtain ⟨x,hx,sc,_⟩ := res.2
  obtain ⟨i,j,ij,lim,first,second⟩ := pair_dup h r x
  let k := (j-i)*3
  let L := k*p
  have e : i*r+L=j*r := by
    unfold L k r
    rw [Nat.mul_assoc (j-i), ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt ij)]
  have hr : 3 ≤ L := by
    have t := Nat.mul_le_mul_right 3 (by omega : 1≤j-i)
    have q := Nat.mul_le_mul_left k (show 1≤p by omega)
    unfold L
    unfold k at q ⊢
    omega
  have b : j*r ≤ m*r := Nat.mul_le_mul_right _ lim
  have l : x.length = a+m*r := hx.1
  have room : i*r+L+1 < x.length := by omega
  rw [← e] at first second
  obtain ⟨cy,wrapsc⟩ := wrap hh x (i*r) L hr hx.2 room first second
  let g := decode (ringCol x (i*r) L)
  change Cylinder g h L at cy
  change score x = score (cut x (i*r) L)+total h L g at wrapsc
  have small : GuardStrips.Valid (N-L) (cut x (i*r) L) := by
    refine ⟨?_,(cut_ok x (i*r) L _ hx.2 room first second).1⟩
    have z := hx.1
    simp only [cut,List.length_append,List.length_take,List.length_drop]
    omega
  have lo : a≤N-L := by unfold N; omega
  obtain ⟨s,u,base,_⟩ := tail _ lo
  obtain ⟨_,big⟩ := tail.jump lo base k
  rw [show N-L+k*p=N by change N-L+L=N; omega] at big
  have vv := same_value res big
  have ub := base.1 _ small
  have low : k*d ≤ total h L g := by omega
  have hi := tail.dominates hh hr cy
  refine ⟨g,L,hr,?_,cy,Nat.le_antisymm hi ?_⟩
  · change L≤m*r
    omega
  · apply Nat.le_trans _ (Nat.mul_le_mul_left p low)
    unfold L
    rw [← Nat.mul_assoc p,Nat.mul_comm p k]
    exact Nat.le_refl _

end GuardStrips.Rigid