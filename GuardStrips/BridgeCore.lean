import GuardStrips.Bridge
import GuardStrips.WingResidual
import GuardStrips.RimObstruction

/-! Pruning the search for a finite violation. Before any optimization
over board sizes we can keep a minimal deficient subset and install
only that set and its conflicts. -/
namespace GuardStrips.SquareHall.Bridge
open Rings Hall Wing
variable {n : Nat} {f : Field} {Q : Point → Prop}
set_option maxHeartbeats 900000

def marked (n : Nat) (p : Point) := exception (delta n p) (phase n p)

def touch (n : Nat) (f : Field) (Q : Point → Prop) :=
  (∃ p ∈ requests n f, Q p ∧ interfaceSite n p) ∨
  (∃ q ∈ minus n f, near (requests n f) close Q q ∧ interfaceSite n q)

noncomputable def install (n : Nat) (f : Field) (Q : Point → Prop) : Field :=
  splice n (reference n) f (fun p => regular n p ∧ Q p)

theorem install_one (hn : 20≤n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) close Q) :
    legal n (install n f Q) ∧ total n (install n f Q) = total n (reference n) + 1 := by
  let A := fun p => regular n p ∧ Q p
  refine ⟨splice_legal (BandRepair.repaired_legal n hn) ok _,?_⟩
  have b : total n (install n f Q) + count (minus n f) (near (plus n f) close A) =
      total n (reference n) + count (plus n f) A :=
    splice_count (BandRepair.repaired_legal n hn) ok A
  have e : count (minus n f) (near (plus n f) close A) =
      count (minus n f) (near (requests n f) close Q) := by
    apply count_congr
    intro q _
    constructor
    · rintro ⟨p,h,⟨r,t⟩,d⟩
      exact ⟨p,mem_select.mpr ⟨h,r⟩,t,d⟩
    · rintro ⟨p,h,t,d⟩
      obtain ⟨m,r⟩ := mem_select.mp h
      exact ⟨p,m,⟨r,t⟩,d⟩
  rw [e,← show count (requests n f) Q = count (plus n f) A from count_select _ _ _,
    c.balance] at b
  omega

theorem must_touch (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q) :
    touch n f Q := by
  apply Classical.byContradiction
  intro no
  have e : ∀ p ∈ requests n f, Q p → protectedExtra n f p := by
    intro p m u
    refine ⟨(mem_select.mp m).2,fun d => no (.inl ⟨p,m,u,d⟩),?_⟩
    intro q h d t
    exact no (.inr ⟨q,h,⟨p,m,u,d⟩,t⟩)
  have a := protected_hall hn ok Q
  rw [Nat.add_zero] at a
  apply Nat.not_le.mpr bad
  refine Nat.le_trans ?_ (Nat.le_trans a ?_)
  · rw [count_select,count_select]
    exact count_mono (fun p hp h => ⟨e _ (mem_select.mpr ⟨hp,h.1⟩) h.2,h.2⟩)
  apply count_mono
  rintro q _ ⟨p,m,t,c⟩
  obtain ⟨h,r⟩ := mem_select.mp m
  exact ⟨p,mem_select.mpr ⟨h,r.1⟩,t,c⟩

theorem bank_or_core (cert : ∀ v, Ledge.test v = true) (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q) :
    (∃ p ∈ requests n f, Q p ∧ core n p) ∨ ∃ q ∈ minus n f, Bridge.joint n f Q q := by
  have x := bound (n:=n) (f:=f) (outer_condition hn ok) (Ledge.reduction cert hn ok) Q
  by_cases d : 0 < count (requests n f) (fun p => core n p ∧ Q p)
  · obtain ⟨p,m,r,s⟩ := count_pos.mp d
    exact .inl ⟨p,m,s,r⟩
  exact .inr (count_pos.mp (by omega))

structure Obstruction (n : Nat) (f : Field) (Q : Point → Prop) : Prop where
  large : 20 ≤ n
  residue : n % 20 = 0
  valid : legal n f
  nw : ∀ p ∈ changeSet n f (reference n), NW n p
  minimal : Circuit (requests n f) (minus n f) close Q
  phase : ∃ p ∈ requests n f, Q p ∧ marked n p
  rim : touch n f Q
  price : (∃ p ∈ requests n f, Q p ∧ core n p) ∨ ∃ q ∈ minus n f, Bridge.joint n f Q q
  gain : legal n (install n f Q) ∧ total n (install n f Q) = total n (reference n) + 1

theorem extract (cert : ∀ v, Ledge.test v = true) :
    ¬RegularHall ↔ ∃ n f Q, Obstruction n f Q := by
  constructor
  · intro bad
    have neg := mt regular_iff_nw.mpr bad
    unfold NWStable at neg
    obtain ⟨n,h⟩ := Classical.not_forall.mp neg
    have hn := Classical.byContradiction (fun a => h (fun u => (a u).elim))
    have h1 := mt (fun s _ => s) h
    have res := Classical.byContradiction (fun a => h1 (fun u => (a u).elim))
    have h2 := mt (fun t _ => t) h1
    obtain ⟨f,err⟩ := Classical.not_forall.mp h2
    have ok := Classical.byContradiction (fun a => err (fun u => (a u).elim))
    have support := Classical.byContradiction (fun a => err (fun _ u => (a u).elim))
    have high : total n (reference n) < total n f :=
      Nat.lt_of_not_ge (fun u => err (fun _ _ => u))
    have badCut : ¬ Condition (requests n f) (minus n f) close 0 := by
      intro hall
      have h := hall (fun _ => True)
      rw [count_true,Nat.add_zero] at h
      have i := Normal.NW_interior ok support
      have z : (requests n f).length = (plus n f).length := by
        change count (plus n f) (regular n) = _
        rw [count_congr (q:=fun _ => True) (fun p m => iff_true_intro (i.add p m)),count_true]
      have b : total n f + (minus n f).length = total n (reference n) + (plus n f).length :=
        balance ok (BandRepair.repaired_legal n hn)
      have g := Nat.le_trans h (count_le _ _)
      omega
    obtain ⟨Q,c⟩ := circuit (select_nodup (extras_nodup _ _ _) _) badCut
    have d := Nat.lt_of_succ_le (Nat.le_of_eq c.balance.symm)
    exact ⟨n,f,Q,hn,res,ok,support,c,joint_hits hn ok Q d,must_touch hn ok d,
      bank_or_core cert hn ok d,install_one hn ok c⟩
  rintro ⟨n,f,Q,g⟩ reg
  exact g.minimal.witness (reg n g.large f g.valid)

end GuardStrips.SquareHall.Bridge
