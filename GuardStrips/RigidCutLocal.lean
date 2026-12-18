import GuardStrips.RigidCutGeometry

/-! # Two indispensable neighbouring deletions and local obstruction -/
namespace GuardStrips.SquareHall.RigidCut.Probe
open Rings Hall Wing
set_option maxHeartbeats 1500000

variable {n k : Nat} {f : Field} {p q r s : Point}
  {i : Fin 12} {j : Fin 10}

private theorem data (e : exception ((i.val:Int)-3) j.val) (h : q ∈ holesAt (sample i j) 2) :
    let u := sample i j
    pass (edit u u u q q q) u = false ∧
    ∀ b ∈ holesAt u 2, ∀ a ∈ holesAt u 6, block u q b a = true := by
  have t := certified i j
  simp only [check,e,ite_true,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at t
  exact t q h

private theorem occupied : ∀ i j, 0 < (holesAt (sample i j) 2).length := by decide +kernel

variable (c : Supported n f)
include c

theorem first_two (m : p ∈ plus n f) (a : Bridge.marked n p) :
    ∃ q ∈ minus n f, ∃ r ∈ minus n f, close p q ∧ close p r ∧ q≠r := by
  obtain ⟨i,j,l,e,rfl⟩ := normalize (c.support p (List.mem_append.mpr (.inl m))) a
  have lo : 2 ≤ (sample i j).1 ∧ 2 ≤ (sample i j).2 := by simp only [sample];omega
  have other (w : Point) (h : w ∈ holesAt (sample i j) 2) :
      ∃ u ∈ minus n f, close (Wing.step (sample i j) l) u ∧ Wing.step w l ≠ u := by
    apply Classical.byContradiction
    intro no
    have v := probe c (q:=w) (r:=w) (s:=w) m m m m lo (by
      intro b k d
      exact .inl (Classical.byContradiction fun t => no ⟨b,k,d,Ne.symm t⟩))
    exact Bool.false_ne_true ((data e h).1.symm.trans v)
  obtain ⟨w,h⟩ := List.length_pos_iff_exists_mem.mp (occupied i j)
  obtain ⟨b,k,d,_⟩ := other w h
  obtain ⟨q,mq,rfl⟩ := find lo (q:=b) (k:=l) d
  have ok : q ∈ holesAt (sample i j) 2 :=
    List.mem_filter.mpr ⟨mq,decide_eq_true (on_minus c k)⟩
  obtain ⟨r,mr,t,ne⟩ := other q ok
  exact ⟨_,k,r,mr,d,t,ne⟩

theorem local_exclusion {z w : Point}
    (e : exception ((i.val:Int)-3) j.val)
    (mq : q ∈ holesAt (sample i j) 2)
    (mr : r ∈ holesAt (sample i j) 2)
    (ms : s ∈ holesAt (sample i j) 6)
    (hp : Wing.step (sample i j) k ∈ plus n f)
    (mz : z ∈ box (sample i j) 4) (hz : Wing.step z k ∈ plus n f)
    (mw : w ∈ box (sample i j) 4) (hw : Wing.step w k ∈ plus n f)
    (nz : z≠sample i j) (nw : w≠sample i j) (ne : z≠w)
    (covers : ∀ a ∈ minus n f, within (Wing.step (sample i j) k) a 6 →
      a=Wing.step q k ∨ a=Wing.step r k ∨ a=Wing.step s k) : False := by
  let u := sample i j
  have lo : 4 ≤ u.1 ∧ 4 ≤ u.2 := by simp only [u,sample];omega
  have valid (x y v : Point)
      (hx : Wing.step x k ∈ plus n f) (hy : Wing.step y k ∈ plus n f)
      (hv : Wing.step v k ∈ plus n f) (m : v ∈ box u 4) :
      pass (edit u x y q r s) v = true := by
    have b := (box_iff lo).mp m
    have ui : 10 ≤ u.1 ∧ 10 ≤ u.2 := by simp only [u,sample]; omega
    unfold within at b
    apply probe c hp hx hy hv (by omega)
    intro a k d
    exact covers a k (by simp only [u,Wing.step,close,within] at b d ⊢;omega)
  have self : u ∈ box u 4 := (box_iff lo).mpr (by unfold within;omega)
  have member (x : Point) (hx : Wing.step x k ∈ plus n f)
      (m : x ∈ box u 4) (d : x≠u) : x ∈ peers u q r s := by
    apply List.mem_filter.mpr
    exact ⟨m,by simp only [Bool.and_eq_true,decide_eq_true_eq]
                exact ⟨⟨⟨d,on_plus c hx⟩,valid x x x hx hx hx m⟩,valid x x u hx hx hp self⟩⟩
  have b : block u q r s = true := (data e mq).2 r mr s ms
  simp only [block,valid u u u hp hp hp self,ite_true,List.all_eq_true] at b
  have a := b z (member z hz mz nz) w (member w hw mw nw)
  simp only [valid z w u hz hw hp self,valid z w z hz hw hz mz,valid z w w hz hw hw mw,
    ne,decide_false,Bool.and_self,Bool.not_true,Bool.or_self,Bool.false_eq_true] at a

end GuardStrips.SquareHall.RigidCut.Probe
