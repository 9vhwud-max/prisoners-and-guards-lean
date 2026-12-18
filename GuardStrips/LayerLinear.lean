import GuardStrips.LayerRepeatActive
import GuardStrips.LayerGap

/-! # A linear price gap on matched cuts

Separated ordinary copies reproduce exactly the phase multiplicities,
even though a new plan may pool demands across every copy at once.
The price conclusion is for full-demand schedules, not single-fold
certificates allowed to omit demands. -/
namespace GuardStrips.SquareHall.Layer.Winding
open Rings Hall Wing Normal RigidCut Arms
set_option maxHeartbeats 2000000

def order (m : Nat) := 140+20*(140*m)
noncomputable def family (m : Nat) := copies 140 (order m) Twist.f m

structure Properties (m : Nat) (n : Nat) (g : Field) : Prop where
  big : 20 ≤ n
  legal : Rings.legal n g
  nw : ∀ p ∈ changeSet n g (reference n), NW n p
  requests_eq : (requests n g).length = 6*m
  holes_eq : (minus n g).length = 9*m
  active_eq : funds n g (fun _ => True) = 9*m
  matched : Nonempty (Matching (requests n g) (minus n g) (Active n g) 0)
  direct : ∀ d, Funded (plus n g) d ↔ 10*m ≤ d
  packed : ∀ d, Funded (demand n g (fun _ => True)) d ↔ 10*m ≤ d
  any_plan : ∀ {D k bs}, Schedule (demand n g (fun _ => True)) D k bs →
    10*m*k ≤ (bs.flatMap Sheet.del).length

theorem linear (m : Nat) (p : 0 < m) : Properties m (order m) (family m) := by
  let n := order m
  let g := family m
  have o := Twist.original
  obtain ⟨hn,ok,w,neg,pos⟩ := repeat_phases (by decide) o.legal o.nw m
  obtain ⟨act,mat⟩ := repeat_active (by decide) o.legal o.nw
    (by rw [o.add,o.del]; exact o.active)
    (by rw [← all_requests o.legal o.nw]; exact o.matched) m
  have all : requests n g = plus n g := all_requests ok w
  have ph : Scaled A (plus n g) m := by
    intro P
    have h := pos P
    rw [o.add] at h
    exact h
  have a : (plus n g).length = 6*m := by
    have h := ph (fun _ => True)
    rw [count_true,count_true,show A.length = 6 from rfl,Nat.mul_comm] at h
    exact h
  have b : (minus n g).length = 9*m := by
    have h := neg (fun _ => True)
    rw [count_true,count_true,o.del,show Twist.H.length = 9 from rfl,Nat.mul_comm m 9] at h
    exact h
  have r : Room (plus n g) (minus n g) := room_of_support hn w
  have sc := full_scale hn ok w all
  have v := room_of_support (by unfold side;omega)
    (packed_support hn (pruned_interior hn ok (fun _ => True)))
  have comp : Scaled A (demand n g (fun _ => True)) m := by
    intro P
    exact (sc P).trans ((Nat.one_mul _).trans (ph P))
  refine ⟨hn,ok,w,all ▸ a,b,?_,?_,scaled p r ph,scaled p v comp,?_⟩
  · change funds n g (fun _ => True) = 9*m
    change ∀ q ∈ minus n g, near (plus n g) (Active n g) (fun _ => True) q at act
    unfold funds
    rw [all,count_congr (q:=fun _ => True)
      (fun q u => iff_true_intro (act q u)),count_true,b]
  · change Nonempty (Matching (requests n g) (minus n g) (Active n g) 0)
    rw [all]
    exact mat
  intro D k bs s
  exact comp.tariff p room.far v.far lower s

theorem extra_iff (m : Nat) (p : 0 < m) (d : Nat) :
    Funded (demand (order m) (family m) (fun _ => True))
      (funds (order m) (family m) (fun _ => True) + d) ↔ m ≤ d := by
  have h := linear m p
  rw [h.active_eq,h.packed]
  omega

/-- Even restricting attention to already matched, NW-supported full
cuts, no uniform sublinear allowance makes full-demand plans universal. -/
theorem not_sublinear (b : Nat → Nat) (small : Small b) :
    ∃ n, 20 ≤ n ∧ ∃ g, Rings.legal n g ∧
      (∀ q ∈ changeSet n g (reference n), NW n q) ∧
      Nonempty (Matching (requests n g) (minus n g) (Active n g) 0) ∧
      ¬ Funded (demand n g (fun _ => True)) (funds n g (fun _ => True) + b n) := by
  obtain ⟨L,h⟩ := small 2801
  let m := L+141
  have p : 0 < m := by unfold m;omega
  have a := linear m p
  refine ⟨_,a.big,_,a.legal,a.nw,a.matched,?_⟩
  intro y
  have := (extra_iff m p _).mp y
  have := h (order m) (by unfold order m;omega)
  unfold order m at *
  omega

end GuardStrips.SquareHall.Layer.Winding
