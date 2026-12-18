import GuardStrips.FoldCredit
import GuardStrips.CornerNormalTemplate

/-! # Test the actual superposition, not a distance graph

A phase consists of the signed diagonal and the residue along it.
The test is local: only nine centres per retained insertion. Every
deletion in the orbit is applied, even if that particular source
insertion is not retained.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

def phase (p : Point) : Int × Nat := ((p.1:Int)-p.2, p.2%10)

def erases (n : Nat) (f : Field) (q : Point) : Prop :=
  ∃ a ∈ minus n f, phase a = phase q

def inserts (n : Nat) (f : Field) (s : Point → Prop) (q : Point) : Prop :=
  ∃ a ∈ plus n f, s a ∧ phase a = phase q

open Classical in
noncomputable def pattern (n : Nat) (f : Field) (s : Point → Prop) : Field := fun x y =>
  if erases n f (x,y) then 0 else if inserts n f s (x,y) then 1 else template x y

def sees (a p : Point) : Prop :=
  a.1 ≤ p.1+1 ∧ p.1 ≤ a.1+1 ∧ a.2 ≤ p.2+1 ∧ p.2 ≤ a.2+1

def check (g : Field) (z : Point) := test 8 (fun u v => g (z.1+u-1) (z.2+v-1))

def Admissible (n : Nat) (f : Field) (s : Point → Prop) : Prop :=
  ∀ p ∈ plus n f, s p → ∀ z, sees z p → check (pattern n f s) z

noncomputable def loss (n : Nat) (f : Field) (s : Point → Prop) :=
  count (plus n f) (fun p => ¬s p)
noncomputable def savings (n : Nat) (f : Field) := count (minus n f) (credit n f)

variable {n N k i : Nat} {p q : Point} {f : Field} {s : Point → Prop}

theorem phase_iff : phase p = phase q ↔ p=q ∨ later p q ∨ later q p := by
  simp only [phase,Prod.mk.injEq]
  constructor
  · intro h
    rcases Nat.lt_trichotomy p.2 q.2 with a|a|a
    · exact .inr (.inr ⟨q.2/10-p.2/10,by omega,by omega,by omega⟩)
    · exact .inl (Prod.ext (by omega) a)
    exact .inr (.inl ⟨p.2/10-q.2/10,by omega,by omega,by omega⟩)
  rintro (rfl|⟨t,h,a,b⟩|⟨t,h,a,b⟩) <;> omega

theorem template_phase (h : phase p = phase q) : template p.1 p.2 = template q.1 q.2 := by
  rcases phase_iff.mp h with rfl|⟨t,_,l,r⟩|⟨t,_,l,r⟩
  · rfl
  · rw [l,r,template_period]
  · rw [l,r,template_period]

theorem present_or_old (N : Nat) (f : Field) (s : Point → Prop) (n k j : Nat) (w : Point) :
    (∃ h, h<j ∧ ∃ a ∈ plus n f, live n k h s a ∧ slot n N h a = w) ∨
      stack n N k f s j w.1 w.2 ≤ reference N w.1 w.2 := by
  induction j with
  | zero => exact .inr (Nat.le_refl _)
  | succ j ih =>
    rw [stack]
    simp only [overlay,Prod.eta]
    split
    · rename_i d
      obtain ⟨a,h,eq⟩ := List.mem_map.mp d
      exact .inl ⟨j,by omega,a,(mem_select.mp h).1,(mem_select.mp h).2,eq⟩
    split
    · exact .inr (Nat.zero_le _)
    rcases ih with ⟨h,v,b,u⟩|le
    · exact .inl ⟨h,by omega,b,u⟩
    exact .inr le

/-- An interior placement sees every translated hole, including ones
lying in the two deletion-only collars. -/
theorem covered (mq : q ∈ cells n) (mid : n ≤ i/4) (fin : i/4+n < k)
    (h : erases n f q) : ∃ j, j<4*k ∧ ∃ a ∈ minus n f, slot n N j a = slot n N i q := by
  obtain ⟨a,m,v⟩ := h
  have ca : a ∈ cells n := cells_mem.mpr ⟨(holes_mem.mp m).1,(holes_mem.mp m).2.1⟩
  have ax := (cells_mem.mp ca).1
  have qx := (cells_mem.mp mq).1
  have h : ∃ u, u < k ∧ a.1+10*u=q.1+10*(i/4) ∧ a.2+10*u=q.2+10*(i/4) := by
    rcases phase_iff.mp v with rfl|⟨t,_,l,r⟩|⟨t,_,l,r⟩
    · exact ⟨i/4,by omega,by omega,by omega⟩
    · exact ⟨i/4-t,by omega,by omega,by omega⟩
    exact ⟨i/4+t,by omega,by omega,by omega⟩
  obtain ⟨u,lt,x,y⟩ := h
  refine ⟨4*u+i%4,by omega,a,m,slot_eq ca mq ?_ ?_ (by omega) (by omega)⟩
  · simp only [east,decide_eq_decide]; omega
  simp only [south,decide_eq_decide]; omega

theorem pattern_bound (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (bin : ∀ x y, x<N → y<N → stack n N k f s (4*k) x y ≤ 1)
    (hp : NW n p) (near : close p q) (mid : n ≤ i/4) (fin : i/4+n < k) :
    stack n N k f s (4*k) (slot n N i q).1 (slot n N i q).2 ≤ pattern n f s q.1 q.2 := by
  have zoneq : zone n q := by unfold zone;unfold NW at hp;unfold close at near;omega
  have a : slot n N i q ∈ cells N ∧
      reference N (slot n N i q).1 (slot n N i q).2 = reference n q.1 q.2 :=
    agreed (by omega) odd hp near
  have ref : reference n q.1 q.2 = template q.1 q.2 :=
    nw_reference ⟨zoneq.1.1,zoneq.2.1⟩ ⟨zoneq.1.2,zoneq.2.2⟩
  simp only [pattern,Prod.eta]
  split
  · rename_i h
    obtain ⟨j,l,b,u,e⟩ := covered (N:=N) (zone_mem zoneq) mid fin h
    rw [← e,empty big odd supp l u]
    exact Nat.zero_le _
  split
  · exact bin _ _ (cells_mem.mp a.1).1 (cells_mem.mp a.1).2
  rename_i h
  rcases present_or_old N f s n k (4*k) (slot n N i q) with ⟨j,l,b,u,v,e⟩|le
  · have c := overlap big l (by omega) (inner (supp b (List.mem_append.mpr (.inl u)))) zoneq e
    apply False.elim
    apply h
    exact ⟨b,u,v.2.2,by simp only [phase,Prod.mk.injEq];omega⟩
  exact Nat.le_trans le (Nat.le_of_eq (a.2.trans ref))

end GuardStrips.SquareHall.Fold
