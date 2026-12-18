import GuardStrips.LayerPrice

/-! # Deletion transport outside the original support

A new catalogue may use any occupied phases of the periodic template.
To invoke the quotient theorem we realize both colours at once as
subsets of an auxiliary finite edit. Its legality is not assumed. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

open Normal

def Room (E D : List Point) : Prop :=
  ∃ m : Nat, 20 ≤ m ∧
    (∀ p ∈ E, NW m p ∧ template p.1 p.2 = 0) ∧
    (∀ p ∈ D, NW m p ∧ template p.1 p.2 = 1)

def Funded (E : List Point) (budget : Nat) : Prop :=
  ∃ D k bs, Room E D ∧ Schedule E D k bs ∧ (bs.flatMap Sheet.del).length ≤ k * budget

variable {E D : List Point} {n k d : Nat} {f : Field} {bs : List Sheet}

private theorem old_eq {p : Point} (h : NW n p) :
    reference n p.1 p.2 = template p.1 p.2 := by
  unfold NW at h
  exact nw_reference (by omega) (by omega)

theorem room_of_support (hn : 20 ≤ n)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) : Room (plus n f) (minus n f) := by
  refine ⟨n,hn,?_,?_⟩
  · intro p m
    have v := supp p (List.mem_append.mpr (.inl m))
    exact ⟨v,(old_eq v).symm.trans (extras_mem.mp m).2.2.2⟩
  intro p m
  have v := supp p (List.mem_append.mpr (.inr m))
  exact ⟨v,(old_eq v).symm.trans (holes_mem.mp m).2.2.1⟩

open Classical in
private noncomputable def invert (m : Nat) : Field := fun x y =>
  if NW m (x,y) then 1 - reference m x y else reference m x y

theorem transport (room : Room E D) (s : Schedule E D k bs) :
    k * E.length ≤ (bs.flatMap Sheet.del).length := by
  obtain ⟨m,hm,a,d⟩ := room
  have supp : ∀ p ∈ changeSet m (invert m) (reference m), NW m p := by
    intro p h
    by_cases w : NW m p
    · exact w
    have e : invert m p.1 p.2 = reference m p.1 p.2 := by
      simp only [invert,Prod.eta,w,ite_false]
    rcases List.mem_append.mp h with l|l
    · have := extras_mem.mp l; omega
    have := holes_mem.mp l; omega
  have ea : E ⊆ plus m (invert m) := by
    intro p u
    obtain ⟨v,x⟩ := a p u
    have y := (old_eq v).trans x
    rw [extras_mem]
    simp only [invert,Prod.eta,v,ite_true,y]
    unfold NW at v
    exact ⟨by omega,by omega,by decide,by decide⟩
  have ed : D ⊆ minus m (invert m) := by
    intro p u
    obtain ⟨v,x⟩ := d p u
    have y := (old_eq v).trans x
    rw [holes_mem]
    simp only [invert,Prod.eta,v,ite_true,y]
    unfold NW at v
    exact ⟨by omega,by omega,by decide,by decide⟩
  have h := s.toll (Q:=fun _ => True) (whole E) (by
    intro b u q
    rw [count_true,count_true]
    exact cost hm supp b ⟨List.Subset.trans u.1 ea,List.Subset.trans u.2 ed⟩ q)
  simpa only [count_true] using h

theorem Funded.bound (h : Funded E d) : E.length ≤ d := by
  obtain ⟨_,_,_,r,s,t⟩ := h
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (transport r s) t) s.pos

theorem Allocation.funded (r : Room E D) (h : Allocation E D k bs) :
    Funded E D.length := ⟨D,k,bs,r,h.toSchedule,h.outputs⟩

theorem Split.funded (r : Room E D) (h : Split E D bs) :
    Funded E D.length := h.alloc.funded r

end GuardStrips.SquareHall.Layer
