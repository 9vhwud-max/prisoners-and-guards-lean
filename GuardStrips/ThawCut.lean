import GuardStrips.ThawRoute

/-! # Residual charge after simultaneous legal restorations

Neither restoration needs to be optimal.  The remaining charge is
the untouched ordinary overlap, minus one representative per active
component of the bank-only comparison board.
-/
namespace GuardStrips.SquareHall.Thaw
open Rings Hall Wing Bridge RigidCut
set_option maxHeartbeats 1200000
variable {n : Nat} {f : Field} {Q U V : Point → Prop} {qs : List Point}

private theorem start {A : Point → Prop} :
    count (requests n f) (fun p => A p ∧ Q p) ≤
      (select (requests n (shore n f (fun p => A p ∧ Q p) U)) A).length := by
  apply (select_nodup (select_nodup (extras_nodup _ _ _) _) _).length_le_of_subset
  intro p m
  exact mem_select.mpr ⟨ask.mpr (mem_select.mp m),(mem_select.mp m).2.1⟩

private theorem bank_pay (hn : 20≤n) (h : Pair n f Q U V)
    (use : ∀ q ∈ qs, left n f Q U V q)
    (sep : ∀ q ∈ qs, ∀ z ∈ qs, Reach n (banksOnly n f Q U) q z → q=z) :
    count (requests n f) (fun p => banks n p ∧ Q p) ≤
      count (minus n f) (fun q => activeBank n f Q q ∧ ¬U q ∧ q ∉ qs) := by
  have a := saved hn h.bank (qs:=qs) (by
    intro q m
    obtain ⟨⟨_,e,t⟩,_⟩ := use q m
    have d := joint_sub e
    exact ⟨d.1,d.2.1,t⟩) sep (fun _ => True)
  rw [count_true] at a
  refine Nat.le_trans start (Nat.le_trans a ?_)
  apply (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
  intro p m
  obtain ⟨k,_,s⟩ := mem_select.mp m
  obtain ⟨t,b,e⟩ := pay.mp k
  exact mem_select.mpr ⟨t,b,e,s⟩

private theorem belt_pay (hn : 20≤n) (cert : Twin.Certificate n) (h : Pair n f Q U V) :
    count (requests n f) (fun p => belt n p ∧ Q p) ≤
      count (minus n f) (fun q => activeBelt n f Q q ∧ ¬Bank.rare n q ∧ ¬V q) := by
  have a := Twin.active_belt cert hn h.belt (fun _ => True)
  rw [count_true,Nat.add_zero] at a
  refine Nat.le_trans start (Nat.le_trans a (Nat.le_trans (count_le _ _) ?_))
  apply (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
  intro p m
  obtain ⟨k,d,s⟩ := mem_select.mp m
  obtain ⟨t,b,e⟩ := pay.mp k
  exact mem_select.mpr ⟨t,⟨d,b⟩,s,e⟩

theorem price (hn : 20≤n) (cert : Twin.Certificate n) (h : Pair n f Q U V)
    (use : ∀ q ∈ qs, left n f Q U V q)
    (sep : ∀ q ∈ qs, ∀ z ∈ qs, Reach n (banksOnly n f Q U) q z → q=z) :
    count (requests n f) Q ≤ count (minus n f) (near (requests n f) (Active n f) Q) +
      count (requests n f) (fun p => core n p ∧ Q p) +
      count (minus n f) (fun z => left n f Q U V z ∧ z ∉ qs) := by
  have l := bank_pay hn h use sep
  have r := belt_pay hn cert h
  have b : count (minus n f) (fun q => activeBank n f Q q ∧ ¬U q ∧ q ∉ qs) +
      count (minus n f) (fun q => activeBelt n f Q q ∧ ¬Bank.rare n q ∧ ¬V q) ≤
      count (minus n f) (near (requests n f) (Active n f) Q) +
      count (minus n f) (fun z => left n f Q U V z ∧ z ∉ qs) := by
    refine Nat.le_trans (overlap
      (u:=near (requests n f) (Active n f) Q)
      (j:=fun z => activeJoint n f Q z ∧ ¬Bank.rare n z ∧ ¬U z ∧ ¬V z ∧ z ∉ qs)
      ?_ ?_ ?_) (Nat.add_le_add_left (count_mono ?_) _)
    · rintro q ⟨⟨p,m,⟨_,v⟩,e⟩,_⟩
      exact ⟨p,m,v,e⟩
    · rintro q ⟨⟨_,p,m,⟨_,v⟩,e⟩,_⟩
      exact ⟨p,m,v,e⟩
    · exact fun _ a t => ⟨⟨a.1,t.1⟩,t.2.1,a.2.1,t.2.2,a.2.2⟩
    exact fun _ m t => ⟨⟨⟨m,t.1,t.2.1⟩,t.2.2.1,t.2.2.2.1⟩,t.2.2.2.2⟩
  have x := count_split (requests n f) (banks n) Q
  rw [count_select,count_select (requests n f) (fun x => ¬banks n x)] at x
  have y := count_split (requests n f) (belt n) (fun p => ¬banks n p ∧ Q p)
  rw [count_select,count_select (requests n f) (fun x => ¬belt n x)] at y
  have z := count_mono (xs:=requests n f) (p:=fun p => belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => belt n p ∧ Q p) (fun _ _ t => ⟨t.1,t.2.2⟩)
  have d := count_mono (xs:=requests n f) (p:=fun p => ¬belt n p ∧ ¬banks n p ∧ Q p)
    (q:=fun p => core n p ∧ Q p) (by
      rintro p _ ⟨m,k,q⟩
      refine ⟨?_,q⟩
      unfold core; unfold belt at m; unfold banks at k; omega)
  omega

theorem linked (hn : 20≤n) (cert : Twin.Certificate n) (h : Pair n f Q U V)
    (bad : count (minus n f) (near (requests n f) (Active n f) Q) +
      count (requests n f) (fun p => core n p ∧ Q p) < count (requests n f) Q) :
    ∃ q z, left n f Q U V q ∧ left n f Q U V z ∧ q ≠ z ∧
      Reach n (banksOnly n f Q U) q z := by
  apply Classical.byContradiction
  intro no
  let L := select (minus n f) (left n f Q U V)
  have b := price hn cert h (qs:=L) (fun _ m => (mem_select.mp m).2)
    (fun q m z k r => Classical.byContradiction fun e =>
      no ⟨q,z,(mem_select.mp m).2,(mem_select.mp k).2,e,r⟩)
  obtain ⟨q,m,t,u⟩ := count_pos.mp
    (show 0 < count (minus n f) (fun q => left n f Q U V q ∧ q ∉ L) by omega)
  exact u (mem_select.mpr ⟨m,t⟩)

end GuardStrips.SquareHall.Thaw
