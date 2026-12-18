import GuardStrips.RigidCutProbe

/-! Transfer of the finite probes. Each checked window stays in the
safe template region by using the margin of its own request. No
assumption is made about the outer corners of the 13 by 13 box. -/
namespace GuardStrips.SquareHall.RigidCut.Probe
open Rings Hall Wing
set_option maxHeartbeats 1400000
variable {n k : Nat} {f : Field} {p q : Point}

def within (p q : Point) (d : Nat) :=
  p.1 ≤ q.1+d ∧ q.1 ≤ p.1+d ∧ p.2 ≤ q.2+d ∧ q.2 ≤ p.2+d

theorem box_iff {d : Nat} (lo : d≤p.1 ∧ d≤p.2) : q ∈ box p d ↔ within p q d := by
  rw [box,List.mem_map]
  simp only [cells_mem,Prod.ext_iff,within]
  constructor
  · rintro ⟨a,h,e⟩
    omega
  · intro a
    exact ⟨(q.1+d-p.1,q.2+d-p.2),by simp only;omega⟩

theorem normalize (nw : NW n p) (mark : Bridge.marked n p) :
    ∃ (i : Fin 12) (j : Fin 10) (k : Nat), exception ((i.val:Int)-3) j.val ∧
      Wing.step (sample i j) k = p := by
  have m : p ∈ cells n := cells_mem.mpr (by unfold NW at nw;omega)
  unfold Bridge.marked at mark
  rw [phase_eq m] at mark
  unfold NW at nw
  have t : origin n (Normal.high n p.1) (Normal.high n p.2) = 0 := by
    simp [origin,Normal.high,show ¬n≤2*p.1 by omega,show ¬n≤2*p.2 by omega]
  have x : level n p.1 = p.1 := by unfold level;omega
  have y : level n p.2 = p.2 := by unfold level;omega
  rw [delta,x,y,t,Nat.add_zero] at mark
  have d := mark.1
  have u := mark.2.1
  let i : Fin 12 := ⟨p.1+3-p.2,by omega⟩
  let j : Fin 10 := ⟨min p.1 p.2 % 10,by omega⟩
  have e : (i.val:Int)-3=(p.1:Int)-p.2 := by simp only [i];omega
  refine ⟨i,j,min p.1 p.2 / 10 - 1,by rw [e];exact mark,?_⟩
  simp only [Wing.step,sample,i,j,Prod.ext_iff]
  omega

theorem find {d : Nat} (lo : d≤p.1 ∧ d≤p.2) (h : within (Wing.step p k) q d) :
    ∃ b ∈ box p d, Wing.step b k = q := by
  simp only [Wing.step,within] at h
  refine ⟨(q.1-10*k,q.2-10*k),(box_iff lo).mpr ?_,?_⟩ <;>
    simp only [Wing.step,within,Prod.ext_iff] <;> omega

structure Supported (n : Nat) (f : Field) : Prop where
  large : 20 ≤ n
  ok : legal n f
  support : ∀ p ∈ changeSet n f (reference n), NW n p

variable (c : Supported n f)
include c

theorem on_plus (m : Wing.step p k ∈ plus n f) : template p.1 p.2 = 0 := by
  have a := c.support _ (List.mem_append.mpr (.inl m))
  obtain ⟨_,_,_,h⟩ := extras_mem.mp m
  simp only [NW,Wing.step] at a
  rw [nw_reference (by simp only [Wing.step];omega) (by simp only [Wing.step];omega)] at h
  simpa only [Wing.step,template_period] using h

theorem on_minus (m : Wing.step p k ∈ minus n f) : template p.1 p.2 = 1 := by
  have a := c.support _ (List.mem_append.mpr (.inr m))
  obtain ⟨_,_,h,_⟩ := holes_mem.mp m
  simp only [NW,Wing.step] at a
  change reference n _ _ = 1 at h
  rw [nw_reference (by simp only [Wing.step];omega) (by simp only [Wing.step];omega)] at h
  simpa only [Wing.step,template_period] using h

theorem probe {z w r s v : Point}
    (hp : Wing.step p k ∈ plus n f) (hz : Wing.step z k ∈ plus n f) (hw : Wing.step w k ∈ plus n f)
    (hv : Wing.step v k ∈ plus n f) (lo : 2 ≤ v.1 ∧ 2 ≤ v.2)
    (cover : ∀ a ∈ minus n f, close (Wing.step v k) a →
      a=Wing.step q k ∨ a=Wing.step r k ∨ a=Wing.step s k) :
    pass (edit p z w q r s) v = true := by
  let g := edit p z w q r s
  have nv := c.support _ (List.mem_append.mpr (.inl hv))
  simp only [NW,Wing.step] at nv
  have small (u : Point) (h : close v u) :
      g u.1 u.2 ≤ f (u.1+10*k) (u.2+10*k) := by
    unfold g edit
    split
    · rename_i d
      rw [show f (u.1+10*k) (u.2+10*k) = 1 from
        (extras_mem.mp (show Wing.step u k ∈ plus n f by
          change u=p ∨ u=z ∨ u=w at d
          rcases d with h|h|h <;> subst u <;> assumption)).2.2.1]
      omega
    split
    · omega
    rename_i no
    change ¬(u=q ∨ u=r ∨ u=s) at no
    unfold close at h
    have a := BandRepair.repaired_legal n c.large
    have b : reference n (u.1+10*k) (u.2+10*k) ≤ 1 := bit a (by omega) (by omega)
    have ag : reference n (u.1+10*k) (u.2+10*k) = template u.1 u.2 :=
      (nw_reference (by omega) (by omega)).trans (template_period _ _ _)
    rw [← ag]
    apply Nat.le_of_not_gt
    intro gt
    have m : Wing.step u k ∈ minus n f := by
      apply holes_mem.mpr
      simp only [Wing.step]
      exact ⟨by omega,by omega,by omega,by omega⟩
    have t := cover _ m (by simp only [Wing.step,close];omega)
    simp only [Wing.step,Prod.ext_iff,Nat.add_left_inj] at t
    exact no (by simpa only [Prod.ext_iff] using t)
  rw [pass,List.all_eq_true]
  intro a ha
  have vclose := (box_iff (by omega)).mp ha
  unfold within at vclose
  have pop := small a (by unfold close;omega)
  have bound := c.ok (a.1+10*k) (a.2+10*k) (by omega) (by omega)
  have cap (x : Nat) : span n x ≤ 3 := by unfold span;split <;> split <;> omega
  have top := Nat.mul_le_mul (cap (a.1+10*k)) (cap (a.2+10*k))
  have win (i j : Nat) (hi : i≤2) (hj : j≤2) :
      g (a.1+i-1) (a.2+j-1) ≤ window f n (a.1+10*k) (a.2+10*k) i j := by
    unfold window pad
    rw [ite_eq_right (by omega),show a.1+10*k+i-1=a.1+i-1+10*k by omega,
      show a.2+10*k+j-1=a.2+j-1+10*k by omega]
    exact small (a.1+i-1,a.2+j-1) (by simp only [close];omega)
  have l : around (fun i j => g (a.1+i-1) (a.2+j-1)) ≤
      around (window f n (a.1+10*k) (a.2+10*k)) := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact win _ _ (by decide) (by decide)
  apply decide_eq_true
  change g a.1 a.2 = 0 ∨ around (fun i j => g (a.1+i-1) (a.2+j-1)) ≤ 4
  omega

end GuardStrips.SquareHall.RigidCut.Probe
