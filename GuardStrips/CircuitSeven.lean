import GuardStrips.CircuitSevenCut
import GuardStrips.CircuitSevenTest

/-! # Seven simultaneous payments and the three-radius square budget -/
namespace GuardStrips.SquareHall.RigidCut.Split
open Hall Rings Wing Probe Cluster
set_option maxHeartbeats 1500000
variable {n : Nat} {f : Field} {p : Point} {Q : Point → Prop}

theorem seven_local (hn : 20 ≤ n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p) :
    7 ≤ count (minus n f) (fun q => Neighbours n f Q q ∧ within p q 18) :=
  seventh Split.checked hn ok c mp qp mark

theorem match_seven (hn : 20≤n) (ok : legal n f)
    (small : count (requests n f) Q ≤ 7) :
    Nonempty (Matching (select (requests n f) Q) (minus n f) (Active n f) 0) :=
  seven_matching Split.checked hn ok small

theorem eight (hn : 20≤n) (ok : legal n f)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) < count (requests n f) Q) :
    7 ≤ count (minus n f) (near (requests n f) (Active n f) Q) ∧
      8 ≤ count (requests n f) Q := next_size Split.checked hn ok bad

theorem fifteen (c : Canonical n f) :
    15 ≤ (plus n f).length + (minus n f).length := by
  obtain ⟨a,b⟩ := Split.large Split.checked c.large c.ok c.active_circuit
  have := Nat.le_trans a (count_le _ _)
  rw [count_true,c.regular_all] at b
  omega

def dense (n : Nat) (f : Field) (p : Point) :=
  Cluster.dense n f p ∧ 7 ≤ count (minus n f) (fun q => within p q 18)

noncomputable def charge (n : Nat) (f : Field) := count (requests n f) (dense n f)

theorem sparse_cut (hn : 20≤n) (ok : legal n f)
    (l : ∀ v ∈ requests n f, Q v → ¬dense n f v) :
    count (requests n f) Q ≤ count (minus n f) (Neighbours n f Q) := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨A,sub,c⟩ := circuit_inside (xs:=requests n f) (select_nodup (extras_nodup _ _ _) _) bad
  have u := active_unmarked hn ok (Q:=A) (by
    intro v m t mark
    exact l v m (sub v m t) ⟨⟨Cluster.circuit_hot hn ok c m t mark,
      Nat.le_trans (Cluster.six_local hn ok c m t mark) (count_mono (fun _ _ h => h.2))⟩,
      Nat.le_trans (seven_local hn ok c m t mark) (count_mono (fun _ _ h => h.2))⟩)
  have d : count (requests n f) A = count (minus n f) (Neighbours n f A)+1 := c.balance
  omega

theorem cost_bound (hn : 20≤n) (ok : legal n f) :
    Bridge.debt n f ≤ charge n f ∧ charge n f ≤ Cluster.charge n f := by
  refine ⟨defect_le_iff.mpr ?_,count_mono (fun _ _ h => h.1)⟩
  intro A
  rw [← count_split (requests n f) (dense n f) A,count_select,
    count_select (requests n f) (fun x => ¬dense n f x),Nat.add_comm]
  refine Nat.add_le_add (Nat.le_trans (sparse_cut hn ok (fun _ _ h => h.1))
    (count_mono ?_)) (count_mono (fun _ _ h => h.1))
  rintro q _ ⟨v,m,t,e⟩
  exact ⟨v,m,t.2,active_close e⟩

noncomputable def price (k n : Nat) (f : Field) := min (charge n f) (DrainBoard.price k n f)

theorem area_price (hn : 20≤n) (ok : legal n f) (k : Nat) :
    (total n f - (total n (reference n) + price k n f + 10920))^2 ≤ 9984*Bridge.exterior n f := by
  have := (cost_bound hn ok).1
  have := (DrainBoard.sandwich hn ok k).1
  unfold price
  refine Nat.le_trans ?_ (Bridge.area hn ok)
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end GuardStrips.SquareHall.RigidCut.Split
