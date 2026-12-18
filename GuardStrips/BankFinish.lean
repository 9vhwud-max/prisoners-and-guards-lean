import GuardStrips.BankSharp

/-! Combining two disjoint savings. Given that belt requests need not
charge either of the two exceptional phases, only the other bridges are
at risk of double counting, and one of those is always avoidable. -/
namespace GuardStrips.SquareHall.Bank
open Rings Hall Wing Bridge
variable {n : Nat} {f : Field} {Q : Point → Prop} {q : Point}

def ordinary (n : Nat) (f : Field) (Q : Point → Prop) (q : Point) :=
  Bridge.joint n f Q q ∧ ¬rare n q

def Fee (n : Nat) (f : Field) :=
  ∀ Q : Point → Prop, count (requests n f) (fun p => Bridge.belt n p ∧ Q p) ≤
    count (minus n f) (fun q => Bridge.beltH n f Q q ∧ ¬rare n q)

theorem combine (fee : Fee n f) (keep : Point → Prop)
    (l : count (requests n f) (fun p => banks n p ∧ Q p) ≤
      count (minus n f) (fun z => bankH n f Q z ∧ keep z)) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
        count (minus n f) (fun z => ordinary n f Q z ∧ keep z) := by
  have a := fee Q
  have u : count (minus n f) (fun z => bankH n f Q z ∧ keep z) +
      count (minus n f) (fun z => beltH n f Q z ∧ ¬rare n z) ≤
      count (minus n f) (near (requests n f) close Q) +
      count (minus n f) (fun z => ordinary n f Q z ∧ keep z) := by
    apply overlap
    · rintro z ⟨⟨p,m,⟨_,v⟩,e⟩,_⟩
      exact ⟨p,m,v,e⟩
    · rintro z ⟨⟨_,p,m,⟨_,v⟩,e⟩,_⟩
      exact ⟨p,m,v,e⟩
    · exact fun _ h1 h2 => ⟨⟨joint_iff.mpr ⟨h1.1,h2.1⟩,h2.2⟩,h1.2⟩
  have x := count_split (requests n f) (banks n) Q
  rw [count_select,count_select (requests n f) (fun x => ¬banks n x)] at x
  have y := count_split (requests n f) (belt n) (fun p => ¬banks n p ∧ Q p)
  rw [count_select,count_select (requests n f) (fun x => ¬belt n x)] at y
  have b := count_mono (xs:=requests n f) (p:=fun p => belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => belt n p ∧ Q p) (fun _ _ h => ⟨h.1,h.2.2⟩)
  have c := count_mono (xs:=requests n f) (p:=fun p => ¬belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => core n p ∧ Q p) (by
      rintro p _ ⟨m,k,s⟩
      refine ⟨?_,s⟩
      unfold core;unfold belt at m;unfold banks at k;omega)
  omega

theorem rebate (hn : 20≤n) (ok : legal n f) (fee : Fee n f) (Q : Point → Prop) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
        (count (minus n f) (ordinary n f Q) - 1) := by
  by_cases e : 0 < count (minus n f) (ordinary n f Q)
  · obtain ⟨q,m,a⟩ := count_pos.mp e
    have no : ¬Twin n f (east n Q) q :=
      fun t => a.2 ((span (fun _ _ k => k.1) m t).2 a.1.2.1)
    have b := combine fee (fun z => z≠q) (banks_cut hn ok no a.1.1)
    have d := count_split (minus n f) (fun z => z=q) (ordinary n f Q)
    rw [count_select,count_select] at d
    have l : 0<count (minus n f) (fun z => z=q ∧ ordinary n f Q z) :=
      count_pos.mpr ⟨q,m,rfl,a⟩
    have u : count (minus n f) (fun z => ordinary n f Q z ∧ z≠q) ≤
        count (minus n f) (fun z => ¬z=q ∧ ordinary n f Q z) :=
      count_mono (fun _ _ k => ⟨k.2,k.1⟩)
    omega
  have b := combine (Q:=Q) fee (fun _ => True)
    (Nat.le_trans (bank_bound (outer_condition hn ok) Q) (count_mono (fun _ _ z => ⟨z,trivial⟩)))
  simp only [and_true] at b
  change count (requests n f) Q ≤ count (minus n f) (near (requests n f) close Q) +
      count (requests n f) (fun p => core n p ∧ Q p) + count (minus n f) (ordinary n f Q) at b
  omega

noncomputable def price (n : Nat) (f : Field) :=
  min (count (requests n f) (marked n))
    (count (requests n f) (core n) + (count (minus n f) (ordinary n f (fun _ => True)) - 1))

theorem debt_bound (hn : 20≤n) (ok : legal n f) (fee : Fee n f) :
    Bridge.debt n f ≤ price n f := by
  refine Nat.le_min.mpr ⟨joint_defect hn ok,defect_le_iff.mpr ?_⟩
  intro Q
  have b := rebate hn ok fee Q
  have u : count (requests n f) (fun p => core n p ∧ Q p) ≤ count (requests n f) (core n) :=
    count_mono (fun _ _ t => t.1)
  have v : count (minus n f) (ordinary n f Q) ≤
      count (minus n f) (ordinary n f (fun _ => True)) := by
    apply count_mono
    rintro q _ ⟨⟨a,b,⟨p,m,⟨t,_⟩,e⟩,s,k,⟨l,_⟩,d⟩,w⟩
    exact ⟨⟨a,b,⟨p,m,⟨t,trivial⟩,e⟩,s,k,⟨l,trivial⟩,d⟩,w⟩
  omega

theorem improves (n : Nat) (f : Field) : price n f ≤ Bridge.price n f := by
  have a : count (minus n f) (ordinary n f (fun _ => True)) ≤
      count (minus n f) (Bridge.joint n f (fun _ => True)) :=
    count_mono (fun _ _ d => d.1)
  unfold price Bridge.price
  omega

theorem one_bridge (hn : 20≤n) (ok : legal n f) (fee : Fee n f)
    (empty : ∀ p ∈ requests n f, ¬core n p)
    (one : count (minus n f) (ordinary n f (fun _ => True)) ≤ 1) :
    Condition (requests n f) (minus n f) close 0 := by
  have z : count (requests n f) (core n) = 0 := Nat.eq_zero_of_not_pos
    (fun h => by obtain ⟨p,m,t⟩ := count_pos.mp h; exact empty p m t)
  have b := debt_bound hn ok fee
  unfold price Bridge.debt at b
  exact defect_le_iff.mp (by omega)

theorem two_ordinary (hn : 20≤n) (ok : legal n f) (fee : Fee n f)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q)
    (empty : ∀ p ∈ requests n f, Q p → ¬core n p) :
    2 ≤ count (minus n f) (ordinary n f Q) := by
  have z : count (requests n f) (fun p => core n p ∧ Q p) = 0 := Nat.eq_zero_of_not_pos
    (fun h => by obtain ⟨p,m,t,s⟩ := count_pos.mp h; exact empty p m s t)
  have := rebate hn ok fee Q
  omega

end GuardStrips.SquareHall.Bank
