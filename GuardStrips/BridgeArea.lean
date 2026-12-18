import GuardStrips.BridgePrice

/-! Sum all shell inequalities before taking the square root. The
result is unconditional; unlike V8 no stability axiom is needed.
Only added sites beyond offset 17 enter the area term. -/
namespace GuardStrips.SquareHall.Bridge
open Rings Wing Hall Arms
variable {n : Nat} {f : Field}
set_option maxHeartbeats 1200000

noncomputable def exterior (n : Nat) (f : Field) :=
  count (plus n f) (fun p => ¬inner n 17 p)

theorem cut_payment (hn : 20 ≤ n) (ok : legal n f) (r : Nat) :
    total n (cut n f r) ≤ total n (reference n) + debt n f + 624*r+312 := by
  have h := defect_condition (requests n f) (minus n f) close (inner n r)
  rw [count_select] at h
  have t := count_split (plus n f) (regular n) (inner n r)
  rw [count_select,count_select (plus n f) (fun x => ¬regular n x)] at t
  have y : count (minus n f) (near (requests n f) close (inner n r)) ≤
      count (minus n f) (near (plus n f) close (inner n r)) := by
    apply count_mono
    rintro q _ ⟨p,hp,b,c⟩
    exact ⟨p,(mem_select.mp hp).1,b,c⟩
  have a : count (plus n f) (fun p => ¬regular n p ∧ inner n r p) ≤ 624*r+312 := by
    refine Nat.le_trans ?_ (crop_size n r)
    apply inject_count (extras_nodup _ _ _) id
    · intro p hp b
      exact ⟨change_mem (show p ∈ changeSet n f (reference n) from List.mem_append.mpr (.inl hp)),
        b.2,b.1⟩
    · exact fun _ _ _ _ _ _ e => e
  have c := cut_score hn ok r
  unfold debt
  omega

private theorem single (hn : 20≤n) (ok : legal n f) (r : Nat) (hr : 17≤r) :
    total n f + count (plus n f) (inner n r) ≤
      total n (reference n) + debt n f + 624*r + 312 + count (plus n f) (inner n (r+8)) := by
  obtain ⟨i,k,h⟩ := squeeze_cut hn ok r 1 hr (by decide)
  have e : i=0 := by omega
  subst i
  simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.mul_one] at h
  have := cut_payment hn ok r
  omega

/-- Squared drop over one stride. -/
private theorem square_drop (x : Nat) : x^2 ≤ (x-4992)^2 + 9984*x := by
  by_cases h : x≤4992
  · rw [Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_right x (show x≤9984 by omega)) (Nat.le_add_left _ _)
  obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le (show 4992 ≤ x by omega)
  subst x
  rw [Nat.add_sub_cancel_left,Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,
    Nat.mul_add,Nat.mul_comm y 4992]
  omega

/-- The cost at any shell, including the unused part of the triangle. -/
theorem integrated (hn : 20≤n) (ok : legal n f) (k : Nat) :
    let D := total n f - (total n (reference n) + debt n f + 10920)
    D^2 + 9984*count (plus n f) (inner n 17) ≤
      (D-4992*k)^2 + 9984*count (plus n f) (inner n (17+8*k)) := by
  intro D
  induction k with
  | zero => simp
  | succ k ih =>
    have h := single hn ok (17+8*k) (by omega)
    have a : D-4992*k + count (plus n f) (inner n (17+8*k)) ≤
        count (plus n f) (inner n (17+8*k+8)) := by
      have inc : count (plus n f) (inner n (17+8*k)) ≤
          count (plus n f) (inner n (17+8*k+8)) :=
        count_mono (by intro p _ z;unfold inner at *;omega)
      unfold D;omega
    have b := square_drop (D-4992*k)
    rw [show 17+8*(k+1)=17+8*k+8 by omega,
      show D-4992*(k+1)=D-4992*k-4992 by omega]
    omega

theorem area (hn : 20≤n) (ok : legal n f) :
    (total n f - (total n (reference n)+debt n f+10920))^2 ≤ 9984*exterior n f := by
  have h := integrated hn ok (total n f)
  dsimp only at h
  rw [Nat.sub_eq_zero_of_le (show total n f - _ ≤ 4992*total n f from by omega),
    show (0:Nat)^2=0 by decide] at h
  have a := count_le (plus n f) (inner n (17+8*total n f))
  have b := count_complement (plus n f) (inner n 17)
  unfold exterior;omega

theorem local_area (hn : 20≤n) (ok : legal n f) :
    (total n f - (total n (reference n)+price n f+10920))^2 ≤ 9984*exterior n f := by
  have := debt_le hn ok
  refine Nat.le_trans ?_ (area hn ok)
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end GuardStrips.SquareHall.Bridge
