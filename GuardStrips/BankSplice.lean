import GuardStrips.BankTile
import GuardStrips.CylinderHallCondition

/-! Converting an arbitrary tight set of the reverse cylinder Hall
inequality to an optimal anchored cylinder on each of the four arms. -/
namespace GuardStrips.Arms.Exchange.Bank
open Rings Band Hall Rigid Rigid.Bank

variable {n : Nat} {f : Field} {p : Plan} {v h : Bool} {t x : Nat} {Q : Site → Prop}
set_option maxHeartbeats 800000

open Classical in
noncomputable def reject (Q : Site → Prop) : Mask :=
  fun v h t x => decide (¬Q (v,h,t,x))

abbrev nb (n : Nat) (f : Field) (p : Plan) (Q : Site → Prop) :=
  near (surplus n f p) conflict Q

noncomputable def edit (n : Nat) (f : Field) (p : Plan) (Q : Site → Prop) :=
  splice n f p (reject (nb n f p Q)) (reject Q)

theorem reject_true {Q : Site → Prop} {v h : Bool} {t x : Nat} :
    reject Q v h t x = true ↔ ¬Q (v,h,t,x) := by simp [reject]

private theorem rejected (xs : List Site) (Q : Site → Prop) :
    (xs.filter (selected (reject Q))).length = count xs (fun x => ¬ Q x) := by
  have a : xs.filter (selected (reject Q)) = select xs (fun x => ¬ Q x) := by
    unfold select
    apply List.filter_congr
    rintro ⟨w,l,t,x⟩ _
    exact Bool.eq_iff_iff.mpr (by simp [selected,reject])
  rw [a]; rfl

theorem cover (n : Nat) (f : Field) (p : Plan) (Q : Site → Prop) :
    Covers n f p (reject (nb n f p Q)) (reject Q) := by
  classical
  intro v h t x u y _ r a b c d inc live
  simp only [gain,reject,decide_eq_true_eq] at inc ⊢
  intro cut
  have z : nb n f p Q (v,h,t,x) :=
    ⟨(v,h,u,y),surplus_mem.mpr ⟨r,live⟩,cut,rfl,rfl,b,a,d,c⟩
  rw [ite_eq_right (by exact not_not_intro z)] at inc
  omega

def TightCut (n : Nat) (f : Field) (p : Plan) (Q : Site → Prop) :=
  count (holes n f p) (nb n f p Q) ≤ count (surplus n f p) Q

theorem optimal (hn : 20≤n) (ok : legal n f) (e : TightCut n f p Q) (v h : Bool) :
    Opt (edit n f p Q v h) (5*blocks n+3) (2*n) := by
  have cy := splice_cylinder hn ok (cover n f p Q)
  have side (w k : Bool) :
      sum (5*blocks n) (line n (gain n f p (reject (nb n f p Q))) w k) ≤
      sum (5*blocks n) (line n (loss n f p (reject Q)) w k) + credit n f p w k ∧
      (sum (5*blocks n) (line n (gain n f p (reject (nb n f p Q))) w k) =
        sum (5*blocks n) (line n (loss n f p (reject Q)) w k) + credit n f p w k →
       AtBound (edit n f p Q w k) (5*blocks n+3) (2*n)) := by
    have t := (cylinder_bound (by omega : 2 ≤ 5*blocks n+3) (by omega : 3 ≤ 2*n)
      (cy w k)).1
    unfold AtBound edit
    rw [show 3*(5*blocks n+3)+1 = 5*(3*blocks n+2) by omega, Nat.mul_assoc] at t ⊢
    have := splice_count n hn f p (reject (nb n f p Q)) (reject Q) w k
    have := hybrid_bound n hn f ok p w k
    unfold credit
    omega
  have full : amount n (gain n f p (reject (nb n f p Q))) ≥
      amount n (loss n f p (reject Q)) + credits n f p := by
    rw [← holes_count n f,← surplus_count n hn f ok]
    rw [rejected,rejected]
    have := count_complement (surplus n f p) Q
    have := count_complement (holes n f p) (nb n f p Q)
    have := full_size n hn f ok p
    unfold TightCut at e
    omega
  rw [amount_sides,amount_sides] at full
  unfold credits at full
  refine ⟨by omega,by omega,cy v h,(side v h).2 ?_⟩
  have := (side false false).1
  have := (side false true).1
  have := (side true false).1
  have := (side true true).1
  cases v <;> cases h <;> omega

theorem anchor (n : Nat) (f : Field) (p : Plan) (Q : Site → Prop) (v h : Bool) (t : Nat) :
    edit n f p Q v h t 0 = target p v h t 0 := by
  have z : ¬zone n t 0 := by unfold zone; omega
  simp [edit,splice,hybrid,change,graft,z]

theorem increase (_hn : 20≤n) (_l : t<5*blocks n) (r : x<n)
    (a : target p v h t x < edit n f p Q v h t x) :
    (v,h,t,x) ∈ surplus n f p ∧ Q (v,h,t,x) := by
  rw [surplus_mem]
  simp only [edit,splice,hybrid,change,Nat.mod_eq_of_lt (by omega : x<2*n)] at a
  simp only [gain,loss] at a
  by_cases z : zone n t x
  · simp only [ite_eq_left z] at a
    refine ⟨⟨z,?_⟩,?_⟩
    · split at a <;> split at a <;> omega
    · apply Classical.byContradiction
      intro d
      rw [ite_eq_left (reject_true.mpr d)] at a
      split at a <;> omega
  · simp only [ite_eq_right z,graft,Nat.add_zero,Nat.sub_zero] at a
    omega

theorem erase (hn : 20≤n) (a : (v,h,t,x) ∈ holes n f p) (b : nb n f p Q (v,h,t,x)) :
    edit n f p Q v h t x = 0 ∧ target p v h t x = 1 := by
  obtain ⟨m,c⟩ := holes_mem.mp a
  have d := m
  unfold zone at d
  have small : target p v h t x ≤ 1 := by unfold target Diagonal.stripe;split <;> first | omega | split <;> omega
  simp only [edit,splice,hybrid,change,Nat.mod_eq_of_lt (by omega : x<2*n)]
  simp only [gain,loss,ite_eq_left m]
  have d : ¬reject (nb n f p Q) v h t x = true := fun l => reject_true.mp l b
  rw [ite_eq_right d]
  omega

end GuardStrips.Arms.Exchange.Bank
