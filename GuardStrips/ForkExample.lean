import GuardStrips.ForkRate

/-! # Two unavoidable shared holes, but no Hall defect

A finite obstruction to resolving a fixed cut by assigning all holes.
In this example even allowing every other hole to stay missing, neither
shared hole can be restored on either shore. -/
namespace GuardStrips.SquareHall.ForkExample
open Rings Hall Wing RigidCut
set_option maxHeartbeats 1200000

abbrev p : Point := (24,16)
abbrev r : Point := (26,16)
abbrev q : Point := (25,15)
abbrev t : Point := (25,17)

def f : Field := fun x y =>
  if (x,y) ∈ [p,r] then 1 else
  if (x,y) ∈ [(22,14),q,(27,15),(22,17),t,(27,17)] then 0 else reference 120 x y

theorem extra : plus 120 f = [p,r] := by native_decide
theorem holes : minus 120 f = [(22,14),q,(27,15),(22,17),t,(27,17)] := by native_decide

theorem ok : legal 120 f := by
  have check : ((cells 120).all fun u => decide (f u.1 u.2 = 0 ∨ (f u.1 u.2 = 1 ∧
      2 * around (window f 120 u.1 u.2) ≤ Rings.span 120 u.1 * Rings.span 120 u.2 - 1))) = true :=
    by native_decide
  intro x y hx hy
  exact of_decide_eq_true (List.all_eq_true.mp check (x,y) (cells_mem.mpr ⟨hx,hy⟩))

theorem req : requests 120 f = [p,r] := by
  unfold requests
  rw [extra]
  apply List.filter_eq_self.mpr
  intro z hz
  apply @decide_eq_true _ (Classical.propDecidable _)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|rfl <;> unfold regular <;> decide

theorem paid : Condition (requests 120 f) (minus 120 f) (Active 120 f) 0 := by
  intro Q
  rw [Nat.add_zero]
  exact Cluster.small_cut (by decide) ok (Nat.le_trans (count_le _ _) (by rw [req];decide))

def floor (w s : Point) : Field := fun x y =>
  if (x,y) = w then 0 else if (x,y) = s then 1 else f x y

theorem five : around (window (floor p q) 120 q.1 q.2) = 5 ∧
    around (window (floor p t) 120 t.1 t.2) = 5 ∧
    around (window (floor r q) 120 q.1 q.2) = 5 ∧
    around (window (floor r t) 120 t.1 t.2) = 5 := by native_decide

variable {s : Point}

theorem heavy (h : s=q ∨ s=t) {w : Point} (hw : w=p ∨ w=r) {g : Field}
    (m : ∀ x ∈ cells 120, x ≠ w → f x.1 x.2 ≤ g x.1 x.2)
    (o : g s.1 s.2 = 1) : full 120 g s := by
  have val : around (window (floor w s) 120 s.1 s.2) = 5 := by
    rcases hw with rfl|rfl <;> rcases h with rfl|rfl <;>
      first | exact five.1 | exact five.2.1 | exact five.2.2.1 | exact five.2.2.2
  have b : around (window (floor w s) 120 s.1 s.2) ≤ around (window g 120 s.1 s.2) := by
    apply around_le
    intro x hx _
    unfold floor
    split
    · omega
    split
    · rename_i e
      change x = s at e
      subst x;omega
    exact m x hx (by assumption)
  have u : s ∈ cells 120 ∧ Rings.span 120 s.1 * Rings.span 120 s.2 = 9 := by
    rcases h with rfl|rfl <;> rw [cells_mem] <;> decide
  exact ⟨u.1,o,by omega⟩

theorem rise (h : s=q ∨ s=t) {g : Field}
    (m : ∀ x ∈ cells 120, x ≠ p → f x.1 x.2 ≤ g x.1 x.2)
    (o : g s.1 s.2 = 1) : full 120 g s := heavy h (.inl rfl) m o

theorem jam (h : s=q ∨ s=t) {D F : Point → Prop} (one : ¬D p ∨ ¬D r) (back : F s) :
    full 120 (undo 120 f D F) s := by
  have u : s ∈ minus 120 f ∧ s ∉ plus 120 f := by
    rw [extra,holes]
    rcases h with rfl|rfl <;> decide
  have v : undo 120 f D F s.1 s.2 = 1 := by simp [undo,u.1,u.2,back]
  have m (x : Point) (hx : x ∈ cells 120) (no : ¬(x ∈ plus 120 f ∧ D x)) :
      f x.1 x.2 ≤ undo 120 f D F x.1 x.2 := by
    have := bit ok (cells_mem.mp hx).1 (cells_mem.mp hx).2
    unfold undo
    rw [ite_eq_right no]
    split <;> omega
  rcases one with d|d
  · apply heavy h (w:=r) (.inr rfl) _ v
    intro x hx a
    apply m x hx
    rw [extra]
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    grind
  apply rise h _ v
  intro x hx a
  apply m x hx
  rw [extra]
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  grind

theorem live (h : s=q ∨ s=t) : Active 120 f p s ∧ Active 120 f r s := by
  have u : reference 120 s.1 s.2 = 1 := by
    rcases h with rfl|rfl
    · native_decide
    · native_decide
  have v : full 120 (unionBoard 120 f) s := by
    apply rise h (fun _ _ _ => Nat.le_max_left _ _)
    have k : f s.1 s.2 = 0 := by rcases h with rfl|rfl <;> decide
    simp [unionBoard,k,u]
  have z : sees s p ∧ sees s r ∧ sees s s := by
    rcases h with rfl|rfl <;> unfold sees <;> decide
  exact ⟨⟨s,v,z.1,z.2.2,.inl u,.inr rfl⟩,⟨s,v,z.2.1,z.2.2,.inl u,.inr rfl⟩⟩

end GuardStrips.SquareHall.ForkExample
