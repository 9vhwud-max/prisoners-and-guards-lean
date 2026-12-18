import GuardStrips.LayerHall
import GuardStrips.LayerWindingPrice
import GuardStrips.LayerTwist

/-! # Six demands and a sharp obstruction to both certificates

All sheets and denominators, even with deletions freely chosen from
the whole template, cost at least ten. A two-sheet plan attains it
using only the nine input locations, one twice. -/
namespace GuardStrips.SquareHall.Layer.Winding
open Rings Hall RigidCut Wing Normal
set_option maxHeartbeats 2600000

private theorem stableHeavy : Stable A (fun p => p ∈ heavy) := by
  have e : A.all (fun p => A.all fun q =>
      decide (Fold.phase p = Fold.phase q → p ∈ heavy → q ∈ heavy)) = true := by decide
  simpa only [Layer.Stable,List.all_eq_true,decide_eq_true_eq] using e

theorem lower {D : List Point} {k : Nat} {bs : List Sheet} (s : Schedule A D k bs) :
    10*k ≤ (bs.flatMap Sheet.del).length := by
  have aux (fs : List Sheet) (ok : ∀ b ∈ fs, b.add ⊆ A ∧ Sound b) :
      (fs.flatMap Sheet.add).length + count (fs.flatMap Sheet.add) (fun p => p ∈ heavy)
        ≤ (fs.flatMap Sheet.del).length := by
    induction fs with
    | nil => exact Nat.le_refl _
    | cons b fs ih =>
      have v := ok b (by simp)
      have := free_price b v.1 v.2
      have := ih (fun a m => ok a (List.mem_cons_of_mem _ m))
      simp only [List.flatMap_cons,List.length_append,Layer.cat]
      omega
  have v := aux bs (fun b m => ⟨(s.fits b m).1,s.safe b m⟩)
  have a := s.inputs
  have e := s.demand _ stableHeavy
  have four : count A (fun p => p ∈ heavy) = 4 := by
    unfold A
    simp only [count_cons,count_nil]
    decide
  rw [four] at e
  rw [show A.length = 6 from rfl] at a
  omega

private instance (z : Point) (g : Field) : Decidable (Fold.check g z) := by
  unfold Fold.check
  infer_instance

private def good (X : List Point) (b : Sheet) : Bool :=
  decide ((b.add.map Fold.phase).Nodup) &&
    (b.add.all fun p => decide (p ∈ A ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) &&
      ((Probe.box p 1).all fun z => decide (Fold.check (image b) z))) &&
    b.del.all fun q => decide (q ∈ X)

private def plan (X S : List Point) : List Sheet :=
  [⟨A.take 5,X.take 8⟩,⟨A.drop 5,S⟩]

private theorem make {X S : List Point} (h : (plan X S).all (good X) = true)
    (l : ((plan X S).flatMap Sheet.del).length = 10) :
    ∃ bs, Schedule A X 1 bs ∧ (bs.flatMap Sheet.del).length = 10 := by
  have ok (b : Sheet) (m : b ∈ plan X S) : Uses A X b ∧ Sound b := by
    have v := List.all_eq_true.mp h b m
    simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    exact ⟨⟨fun _ u => (v.1.2 _ u).1.1,fun _ u => v.2 _ u⟩,v.1.1,by
      intro p u z s
      have w := v.1.2 p u
      apply w.2
      exact (Probe.box_iff w.1.2).mpr (by unfold Probe.within; unfold Fold.sees at s; omega)⟩
  exact ⟨plan X S,Schedule.of_perm (List.Perm.refl _)
    (fun b m => (ok b m).1) (fun b m => (ok b m).2),l⟩

theorem achieve :
    ∃ bs, Schedule A H 1 bs ∧ (bs.flatMap Sheet.del).length = 10 :=
  make (S:=[(29,28),(30,27)]) (by decide +kernel) rfl

theorem twist_achieve :
    ∃ bs, Schedule A Twist.H 1 bs ∧ (bs.flatMap Sheet.del).length = 10 :=
  make (S:=[(39,38),(38,35)]) (by decide +kernel) rfl

theorem room : Room A H := by
  have r := room_of_support (by decide) original.nw
  rwa [original.add,original.del] at r

theorem exact_ten (d : Nat) : Funded A d ↔ 10 ≤ d := by
  constructor
  · rintro ⟨_,k,_,_,s,l⟩
    have v := Nat.le_trans (lower s) l
    rw [Nat.mul_comm 10] at v
    exact Nat.le_of_mul_le_mul_left v s.pos
  intro v
  obtain ⟨bs,s,l⟩ := achieve
  exact ⟨_,_,_,room,s,by omega⟩

theorem scaled {m : Nat} {E D : List Point} (p : 0 < m)
    (r : Room E D) (scale : Scaled A E m) (d : Nat) :
    Funded E d ↔ 10*m ≤ d := by
  constructor
  · rintro ⟨_,k,_,_,s,l⟩
    have v := Nat.le_trans (scale.tariff p room.far r.far lower s) l
    rw [Nat.mul_comm (10*m)] at v
    exact Nat.le_of_mul_le_mul_left v s.pos
  intro v
  obtain ⟨C,k,bs,g,s,l⟩ := (scale.funding p room r).mpr ((exact_ten 10).mpr (by decide))
  rw [Nat.mul_comm] at v
  exact ⟨C,k,bs,g,s,Nat.le_trans l (Nat.mul_le_mul_left k v)⟩

theorem full_price {X : List Point} {g : Field} (src : Certificate X g) (d : Nat) :
    Funded (demand 140 g (fun _ => True)) d ↔ 10 ≤ d := by
  have sc := full_scale (by decide) src.legal src.nw (src.req.trans src.add.symm)
  rw [src.add] at sc
  have r := room_of_support (by unfold side;omega)
    (packed_support (by decide) (pruned_interior (by decide) src.legal (fun _ => True)))
  simpa only [Nat.mul_one] using scaled (by decide) r sc d

private theorem not_single :
    ¬ FoldHall.Covered 140 Twist.f (fun _ => True) 0 := by
  rintro ⟨s,u,_,l⟩
  have o := Twist.original
  let g := FoldHall.edit 140 Twist.f (fun _ => True)
  let N := side 140
  have hole {x : Point} (m : x ∈ minus N g) :
      ∃ p ∈ Twist.H, FoldExample.shift p = x := by
    obtain ⟨q,t,rfl⟩ := Ledge.remove_source m
    have k := (prune_minus.mp t).1
    exact ⟨q,o.del ▸ k,(FoldExample.nw_shift (o.nw _ (List.mem_append.mpr (.inr k)))).symm⟩
  have zero : Fold.savings N g = 0 := by
    have no (x : Point) (m : x ∈ minus N g) : ¬Fold.credit N g x := by
      rintro ⟨y,v,e⟩
      obtain ⟨p,w,rfl⟩ := hole m
      obtain ⟨q,t,rfl⟩ := hole v
      have a := Fold.phase_iff.mpr (.inr (.inl e))
      rw [FoldExample.shift_phase,FoldExample.shift_phase] at a
      have eq := phase_injective Twist.distinct t w a
      subst q
      obtain ⟨_,_,_,_⟩ := e
      omega
    rw [Fold.savings,count_congr (q:=fun _ => False) (fun x m => iff_false_intro (no x m)),count_false]
  change Fold.loss N g s ≤ Fold.savings N g + 0 at l
  have keep (p : Point) (m : p ∈ A) : FoldExample.shift p ∈ plus N g ∧ s (FoldExample.shift p) := by
    have a : p ∈ plus 140 Twist.f := by rw [o.add];exact m
    have v : FoldExample.shift p ∈ plus N g := by
      rw [← FoldExample.nw_shift (o.nw _ (List.mem_append.mpr (.inl a)))]
      exact to_pack (by decide) (pruned_interior (by decide) o.legal (fun _ => True))
        (prune_plus.mpr ⟨by rw [o.req];exact m,trivial⟩)
    refine ⟨v,Classical.byContradiction fun e => ?_⟩
    have pos : 0 < Fold.loss N g s := count_pos.mpr ⟨_,v,e⟩
    omega
  have a := keep (29,27) (by decide)
  have b := keep (39,37) (by decide)
  exact u _ b.1 b.2 _ a.1 a.2 ⟨1,by decide,rfl,rfl⟩

/-- The mixed test can fail on a matched cut, even after packing. -/
theorem both_fail : ¬ Certified 140 Twist.f (fun _ => True) 0 := by
  have o := Twist.original
  rintro (h|h)
  · exact not_single h
  have v := (full_price o _).mp h
  have e : funds 140 Twist.f (fun _ => True) = 9 := Twist.counts.2.2
  omega

end GuardStrips.SquareHall.Layer.Winding
