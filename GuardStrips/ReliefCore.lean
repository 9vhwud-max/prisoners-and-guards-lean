import GuardStrips.HearthHall
import GuardStrips.RigidCutLift

/-! The seven central offsets are independently payable even after
discarding every inactive edge of the conflict graph. -/
namespace GuardStrips.SquareHall.RigidCut
open Rings Hall Wing
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field}

theorem active_core (hn : 20≤n) (ok : legal n f) :
    Condition (Hearth.asks n f) (Hearth.pays n f) (Active n f) 0 := by
  intro Q
  rw [count_select,count_select,Nat.add_zero]
  have e : count (plus n f) (fun p => Hearth.active n p ∧ Q p) =
      count (requests n f) (fun p => Hearth.mid n p ∧ Q p) := by
    rw [count_select]
    exact count_congr (fun _ _ => and_assoc)
  rw [e]
  refine Nat.le_trans (lift_cut hn ok _ (Hearth.flank n) ?_) (count_mono ?_)
  · intro g v h
    have b := Hearth.core_hall hn v (fun _ => True)
    rw [count_true,Nat.add_zero] at b
    refine Nat.le_trans ?_ (Nat.le_trans b (count_le _ _))
    apply (extras_nodup _ _ _).length_le_of_subset
    intro p m
    obtain ⟨k,x,_⟩ := h p m
    exact mem_select.mpr ⟨m,(mem_select.mp k).2,x⟩
  rintro q _ ⟨m,p,hp,⟨s,v⟩,e⟩
  obtain ⟨a,b⟩ := mem_select.mp hp
  exact ⟨m,p,mem_select.mpr ⟨a,b,s⟩,v,e⟩

theorem active_core_matching (hn : 20≤n) (ok : legal n f) :
    Nonempty (Matching (Hearth.asks n f) (Hearth.pays n f) (Active n f) 0) :=
  hall (select_nodup (extras_nodup _ _ _) _) (select_nodup (holes_nodup _ _ _) _)
    (active_core hn ok)

end GuardStrips.SquareHall.RigidCut
