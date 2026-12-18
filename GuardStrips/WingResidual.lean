import GuardStrips.WingJoint

/-! # The 33 surviving signed-offset / phase types

A violation needs at least as many requests of these types as its
shortfall. This is a *necessary* condition, not a claim that all the
remaining types can occur in a violation.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Normal Hall

/-- Offsets −2 through 7 in order. Bit t is the phase of the nearer side. -/
def exceptionMasks : List Nat := [72,80,72,153,722,274,597,338,586,258]

def exception (d : Int) (t : Nat) :=
  -2 ≤ d ∧ d ≤ 7 ∧ t < 10 ∧
    ((exceptionMasks[(d+2).toNat]?).getD 0).testBit t = true

instance (d : Int) (t : Nat) : Decidable (exception d t) := by unfold exception; infer_instance

theorem exception_count :
    (((List.finRange 10).flatMap fun i => (List.finRange 10).filter fun j =>
      decide (exception ((i.val:Int)-2) j.val)).length) = 33 := by decide +kernel

private theorem types : ∀ i : Fin 12, ∀ j : Fin 10,
    (blank i j ∧ ¬routed ((i.val:Int)-3) j.val ↔ exception ((i.val:Int)-3) j.val) := by
  decide +kernel

variable {n : Nat} {f : Field} {p : Point}

theorem phase_blank (m : p ∈ plus n f) (r : regular n p)
    (i : Fin 12) (j : Fin 10) (d : delta n p = (i.val:Int)-3) (t : phase n p = j.val) :
    blank i j := by
  have h : p ∈ cells n := change_mem (List.mem_append.mpr (.inl m))
  have e := delta_eq h
  have bigger : 20 ≤ offset n p := by unfold offset start; omega
  have x : 20 ≤ (pack n p).1 := by rw [pack_eq h]; simp only; omega
  have y : 20 ≤ (pack n p).2 := by rw [pack_eq h]; simp only; omega
  let k := min (pack n p).1 (pack n p).2 / 10 - 1
  have eq : pack n p = step (sample i j) k := by
    unfold phase at t
    apply Prod.ext <;> simp only [step,sample,k] <;> omega
  have z := phase_zero m r
  rw [eq] at z
  simp only [step,template_period] at z
  exact z

theorem exception_iff (m : p ∈ plus n f) (r : regular n p) :
    ¬chosen n p ↔ exception (delta n p) (phase n p) := by
  simp only [chosen,r,true_and]
  by_cases e : -3 ≤ delta n p ∧ delta n p ≤ 8
  · let i : Fin 12 := ⟨(delta n p+3).toNat,by omega⟩
    let j : Fin 10 := ⟨phase n p,by unfold phase;omega⟩
    have d : delta n p = (i.val:Int)-3 := by unfold i; simp only; omega
    have t : phase n p = j.val := rfl
    rw [d,t,← types]
    exact ⟨fun e => ⟨phase_blank m r i j d t,e⟩,And.right⟩
  · unfold exception routed leftRule rightRule
    omega

theorem joint_cut (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop) :
    count (requests n f) A ≤ count (minus n f) (near (requests n f) close A) +
      count (requests n f) (fun p => exception (delta n p) (phase n p) ∧ A p) := by
  obtain ⟨J,a,i⟩ := joint hn ok
  rw [← count_split (requests n f) (chosen n) A,count_select (requests n f) (chosen n),
    count_select (requests n f) (fun p => ¬chosen n p)]
  apply Nat.add_le_add
  · apply inject_count (select_nodup (extras_nodup _ _ _) _) J
    · intro p h b
      have g := a p (mem_select.mp h).1 b.1
      exact ⟨g.1,p,h,b.2,g.2.1⟩
    · exact fun p h b q u v => i p (mem_select.mp h).1 b.1 q (mem_select.mp u).1 v.1
  · apply count_mono
    intro p h e
    obtain ⟨m,r⟩ := mem_select.mp h
    exact ⟨(exception_iff m r).mp e.1,e.2⟩

theorem joint_defect (hn : 20 ≤ n) (ok : legal n f) :
    defect (requests n f) (minus n f) close ≤
      count (requests n f) (fun p => exception (delta n p) (phase n p)) := by
  apply defect_le_iff.mpr
  intro A
  exact Nat.le_trans (joint_cut hn ok A)
    (Nat.add_le_add_left (count_mono (fun _ _ t => t.1)) _)

theorem joint_hits (hn : 20 ≤ n) (ok : legal n f) (A : Point → Prop)
    (bad : count (minus n f) (near (requests n f) close A) < count (requests n f) A) :
    ∃ p ∈ requests n f, A p ∧ exception (delta n p) (phase n p) := by
  have := joint_cut hn ok A
  obtain ⟨p,m,e,a⟩ := count_pos.mp (show 0 < count (requests n f)
    (fun p => exception (delta n p) (phase n p) ∧ A p) by omega)
  exact ⟨p,m,a,e⟩

/-- A common form for combining the wing injection with other Hall
tests. It suffices that every selected regular point has a routed type. -/
theorem joint_condition (hn : 20 ≤ n) (ok : legal n f) (B : Point → Prop)
    (inside : ∀ p ∈ requests n f, B p → routed (delta n p) (phase n p)) :
    Condition (select (requests n f) B) (minus n f) close 0 := by
  obtain ⟨J,a,i⟩ := joint hn ok
  intro A
  rw [Nat.add_zero]
  have hit {p} (h : p ∈ select (requests n f) B) : p ∈ plus n f ∧ chosen n p := by
    obtain ⟨m,b⟩ := mem_select.mp h
    exact ⟨(mem_select.mp m).1,(mem_select.mp m).2,inside _ m b⟩
  apply inject_count (select_nodup (select_nodup (extras_nodup _ _ _) _) _) J
  · intro p h b
    have g := a p (hit h).1 (hit h).2
    exact ⟨g.1,p,h,b,g.2.1⟩
  · exact fun p h _ q e _ => i p (hit h).1 (hit h).2 q (hit e).1 (hit e).2

theorem outer_condition (hn : 20 ≤ n) (ok : legal n f) :
    Condition (select (requests n f) (fun p => delta n p ≤ -3 ∨ 9 ≤ delta n p))
      (minus n f) close 0 := by
  apply joint_condition hn ok
  rintro p _ (l|r)
  · exact .inl (.inl l)
  · exact .inr ⟨by omega,.inl (by omega)⟩

end GuardStrips.SquareHall.Wing
