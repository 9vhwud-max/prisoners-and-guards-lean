import GuardStrips.CircuitBlockSound
import GuardStrips.CircuitBlockTable

/-! # A sharp strict expansion bound and one-hole separators

Every cut with at most four requests, at least one of them marked,
has a spare active neighbour. The sharpness example is a legal board,
not merely a graph. The robust matching consequence requires that
the unmarked subcuts can also cope with the nominated failure. -/
namespace GuardStrips.SquareHall.RigidCut.CircuitBlock
open Hall Rings Wing
set_option maxHeartbeats 1800000
variable {n : Nat} {f : Field} {p : Point} {Q : Point → Prop}

theorem strict_four (hn : 20≤n) (ok : legal n f)
    (mp : p ∈ requests n f) (qp : Q p) (mark : Bridge.marked n p)
    (small : count (requests n f) Q ≤ 4) :
    count (requests n f) Q < count (minus n f) (Neighbours n f Q) :=
  strict hn ok mp qp mark small (by decide) table

/-- On a small cut, resilience to a nominated hole failure is determined
entirely by subcuts of the unmarked requests. -/
theorem restore_marked (hn : 20≤n) (ok : legal n f) (q : Point)
    (small : count (requests n f) Q ≤ 4)
    (cold : ∀ B : Point → Prop, (∀ p ∈ requests n f, B p → Q p ∧ ¬Bridge.marked n p) →
      count (requests n f) B ≤ count (select (minus n f) (fun z => z ≠ q)) (Neighbours n f B)) :
    Nonempty (Matching (select (requests n f) Q)
      (select (minus n f) (fun z => z ≠ q)) (Active n f) 0) := by
  apply hall (select_nodup (select_nodup (extras_nodup _ _ _) _) _)
    (select_nodup (holes_nodup _ _ _) _)
  intro P
  rw [count_select,Nat.add_zero]
  let B := fun p => Q p ∧ P p
  refine Nat.le_trans (m:=count (select (minus n f) (fun z => z≠q)) (Neighbours n f B)) ?_
    (count_mono ?_)
  · by_cases h : ∃ p ∈ requests n f, B p ∧ Bridge.marked n p
    · obtain ⟨p,m,b,a⟩ := h
      have s : count (requests n f) B ≤ 4 :=
        Nat.le_trans (count_mono (fun _ _ t => t.1)) small
      have t := strict_four hn ok m b a s
      have u := count_split (minus n f) (fun z => z=q) (Neighbours n f B)
      have l : count (select (minus n f) (fun z => z=q)) (Neighbours n f B) ≤ 1 :=
        Nat.le_trans (count_le _ _) (singleton_le (holes_nodup _ _ _) _)
      change count (requests n f) B ≤ count (select (minus n f) (fun z => ¬z=q)) (Neighbours n f B)
      omega
    exact cold B (fun p m b => ⟨b.1,fun a => h ⟨p,m,b,a⟩⟩)
  rintro z _ ⟨p,m,⟨a,b⟩,e⟩
  exact ⟨p,mem_select.mpr ⟨m,a⟩,b,e⟩

theorem avoid_one (hn : 20≤n) (ok : legal n f) (q : Point)
    (small : count (requests n f) Q ≤ 4)
    (marked : ∀ p ∈ requests n f, Q p → Bridge.marked n p) :
    Nonempty (Matching (select (requests n f) Q)
      (select (minus n f) (fun z => z ≠ q)) (Active n f) 0) := by
  apply restore_marked hn ok q small
  intro B h
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨p,m,b⟩ := count_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) bad)
  exact (h p m b).2 (marked p m (h p m b).1)

/-- A nonempty marked side of at most four requests has at least two
distinct holes shared with its complement in every active circuit. -/
theorem two_ports (hn : 20≤n) (ok : legal n f)
    (c : Circuit (requests n f) (minus n f) (Active n f) Q)
    (A : Point → Prop) (sub : ∀ x ∈ requests n f, A x → Q x)
    (mp : p ∈ requests n f) (ap : A p) (mark : Bridge.marked n p)
    (small : count (requests n f) A ≤ 4) :
    2 ≤ count (minus n f) (fun q => Neighbours n f A q ∧
      Neighbours n f (fun x => ¬A x ∧ Q x) q) := by
  let B := fun x => ¬A x ∧ Q x
  have strict := strict_four hn ok mp ap mark small
  have paid : count (requests n f) B ≤ count (minus n f) (Neighbours n f B) :=
    c.below B (fun _ _ b => b.2) ⟨p,mp,sub _ mp ap,fun b => b.1 ap⟩
  have l := count_split (requests n f) A Q
  rw [count_select (requests n f) A Q,count_select (requests n f) (fun x => ¬A x) Q,
    count_congr (p:=fun x => A x ∧ Q x) (q:=A) (fun x m => ⟨And.left,fun a => ⟨a,sub x m a⟩⟩)] at l
  change count (requests n f) A + count (requests n f) B = _ at l
  have r := count_split (minus n f) (Neighbours n f A) (Neighbours n f Q)
  have h := count_split (minus n f) (Neighbours n f A) (Neighbours n f B)
  rw [count_select,count_select] at h r
  have ha : count (minus n f) (Neighbours n f A) ≤
      count (minus n f) (fun q => Neighbours n f A q ∧ Neighbours n f Q q) := by
    apply count_mono
    rintro q _ ⟨x,m,a,u⟩
    exact ⟨⟨x,m,a,u⟩,x,m,sub x m a,u⟩
  have hb : count (minus n f) (fun q => ¬Neighbours n f A q ∧ Neighbours n f B q) ≤
      count (minus n f) (fun q => ¬Neighbours n f A q ∧ Neighbours n f Q q) := by
    apply count_mono
    rintro q _ ⟨x,y,m,b,u⟩
    exact ⟨x,y,m,b.2,u⟩
  have eq : count (requests n f) Q = count (minus n f) (Neighbours n f Q) + 1 := c.balance
  change 2 ≤ count (minus n f) (fun q => Neighbours n f A q ∧ Neighbours n f B q)
  omega

def five : List Point := [(39,31),(41,31),(38,34),(39,34),(38,36)]
def holes5 : List Point := [(40,30),(40,32),(38,33),(38,35),(39,35)]

def example5 : Field := fun x y =>
  if (x,y) ∈ five then 1 else if (x,y) ∈ holes5 then 0 else reference 140 x y

private theorem valid :
    ((cells 140).all fun p =>
      decide (test (span 140 p.1 * span 140 p.2 - 1) (window example5 140 p.1 p.2))) = true ∧
    plus 140 example5 = five ∧ minus 140 example5 = holes5 ∧
    ((five ++ holes5).all fun p =>
      decide ((12 ≤ p.1 ∧ 2*p.1+54 ≤ 140) ∧ (12 ≤ p.2 ∧ 2*p.2+54 ≤ 140))) = true ∧
    (five.filter fun p => decide (exception (delta 140 p) (phase 140 p))).length = 3 := by
  native_decide

theorem sharp :
    legal 140 example5 ∧ (∀ p ∈ changeSet 140 example5 (reference 140), NW 140 p) ∧
    requests 140 example5 = five ∧ minus 140 example5 = holes5 ∧
    (requests 140 example5).length = 5 ∧
    count (requests 140 example5) (Bridge.marked 140) = 3 ∧
    count (minus 140 example5) (Neighbours 140 example5 (fun _ => True)) = 5 := by
  obtain ⟨v,a,d,w,h⟩ := valid
  have ok : legal 140 example5 := by
    intro x y hx hy
    have z := of_decide_eq_true (List.all_eq_true.mp v (x,y) (cells_mem.mpr ⟨hx,hy⟩))
    have e : window example5 140 x y 1 1 = example5 x y := by
      unfold window pad
      rw [ite_eq_right (by omega)]
      rfl
    simpa only [test,e] using z
  have s : ∀ p ∈ changeSet 140 example5 (reference 140), NW 140 p := by
    change ∀ p ∈ plus 140 example5 ++ minus 140 example5, NW 140 p
    rw [a,d]
    simp only [List.all_eq_true,decide_eq_true_eq] at w
    exact w
  have r := (Layer.all_requests ok s).trans a
  have l : (requests 140 example5).length = 5 := by rw [r];rfl
  refine ⟨ok,s,r,d,l,?_,?_⟩
  · classical
    rw [r]
    unfold count select
    rw [← h]
    apply congrArg List.length
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    rfl
  have u := Cluster.six_cut Cluster.certified_six (by decide) ok (Q:=fun _ => True)
    (by rw [count_true,l];decide)
  rw [count_true,l] at u
  exact Nat.le_antisymm (Nat.le_trans (count_le _ _) (by rw [d];decide)) u

end GuardStrips.SquareHall.RigidCut.CircuitBlock
