import GuardStrips.LayerWinding

/-! # The same six requests without any repeated deletion

A second legal W₁₄₀ board keeps the winding request set but removes
the credit used by Winding.retained. Thus the NW single-fold budget
fails, even though all six requests have an active matching. -/
namespace GuardStrips.SquareHall.Layer.Twist
open Rings Hall Wing RigidCut
set_option maxHeartbeats 1600000

def H : List Point :=
  [(30,27),(28,28),(30,28),(32,29),(35,31),(34,32),(37,33),(38,35),(39,38)]

def f : Field := fun x y =>
  if (x,y) ∈ Winding.A then 1 else if (x,y) ∈ H then 0 else reference 140 x y

def partners : List Point := [(28,28),(30,28),(34,32),(37,33),(38,35),(39,38)]

abbrev Source := Winding.Certificate H f

theorem original : Source :=
  Winding.certifies (M:=partners) (by native_decide)

theorem counts : (requests 140 f).length = 6 ∧
    count (requests 140 f) (Bridge.marked 140) = 6 ∧
    count (minus 140 f) (near (requests 140 f) (Active 140 f) (fun _ => True)) = 9 := by
  rw [original.req,original.del,count_congr (q:=fun _ => True)
    (fun p m => iff_true_intro (original.marks p m)),count_true,
    count_congr (q:=fun _ => True)
    (fun q m => iff_true_intro (original.active q m)),count_true]
  exact ⟨rfl,rfl,rfl⟩

theorem distinct : (H.map Fold.phase).Nodup := by decide

theorem no_credit : Fold.savings 140 f = 0 := by
  have check : H.all (fun p => H.all (fun q =>
      decide (Fold.phase p = Fold.phase q → p=q))) = true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at check
  have no (p : Point) (m : p ∈ H) : ¬ Fold.credit 140 f p := by
    rintro ⟨q,u,t,h,l,r⟩
    rw [original.del] at u
    have := check q u p m (Fold.phase_iff.mpr (.inr (.inl ⟨t,h,l,r⟩)))
    subst q
    omega
  rw [Fold.savings,original.del,count_congr (q:=fun _ => False)
    (fun p m => iff_false_intro (no p m)),count_false]

theorem forced_drop {s : Point → Prop} (u : Fold.Unique 140 f s) :
    1 ≤ Fold.loss 140 f s := by
  have a : (29,27) ∈ plus 140 f := by rw [original.add]; decide
  have b : (39,37) ∈ plus 140 f := by rw [original.add]; decide
  apply count_pos.mpr
  by_cases m : s (39,37)
  · exact ⟨(29,27),a,fun v => u _ b m _ a v ⟨1,by decide,rfl,rfl⟩⟩
  exact ⟨(39,37),b,m⟩

theorem not_covered :
    ¬ ∃ s, Fold.Unique 140 f s ∧ Fold.Admissible 140 f s ∧
      Fold.loss 140 f s ≤ Fold.savings 140 f := by
  rintro ⟨_,u,_,v⟩
  rw [no_credit] at v
  have := forced_drop u
  omega

end GuardStrips.SquareHall.Layer.Twist
