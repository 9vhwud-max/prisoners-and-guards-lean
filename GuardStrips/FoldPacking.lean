import GuardStrips.FoldRate
import GuardStrips.FoldCover

/-! # A disjoint packing of translated clashes

The endpoints of a maximal matching cover all clashes. Keeping
everything else meets the geometric fold test, so even the smallest
vertex cover must pay not just for a gain but also for every repeated
deletion. The matching lives on the original requests, not on their
phases. -/
namespace GuardStrips.SquareHall.Fold
open Rings Hall
set_option maxHeartbeats 1200000

def Drift (a p : Point) := ∃ t : Nat, 0<t ∧ close a (p.1+10*t,p.2+10*t)

def Clash (a p : Point) := Drift a p ∨ Drift p a

def Cover (n : Nat) (f : Field) (c : Point → Prop) :=
  ∀ a ∈ plus n f, ∀ p ∈ plus n f, Clash a p → c a ∨ c p

def ends (M : List (Point × Point)) : List Point :=
  M.flatMap fun e => [e.1,e.2]

structure Packing (n : Nat) (f : Field) (M : List (Point × Point)) : Prop where
  proper : ∀ e ∈ M, e.1 ∈ plus n f ∧ e.2 ∈ plus n f ∧ Clash e.1 e.2
  disjoint : (ends M).Nodup

variable {n : Nat} {f : Field} {c : Point → Prop} {M : List (Point × Point)}

theorem cover_iff : Cover n f c ↔ Apart n f (fun a => ¬c a) := by
  constructor
  · intro h a ma ca p mp cp t ht e
    exact (h a ma p mp (.inl ⟨t,ht,e⟩)).elim ca cp
  intro h a ma p mp e
  by_cases ca : c a
  · exact .inl ca
  right
  apply Classical.byContradiction
  intro cp
  rcases e with ⟨t,u,v⟩|⟨t,u,v⟩
  · exact h a ma ca p mp cp t u v
  exact h p mp cp a ma ca t u v

theorem cover_price (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) (cov : Cover n f c) :
    total n f + savings n f ≤ total n (reference n) + count (plus n f) c := by
  have a := cover_iff.mp cov
  have t := price hn ok supp (apart_unique a) (apart_admissible hn ok supp a)
  simpa only [loss,Classical.not_not] using t

theorem cover_lower (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (win : total n (reference n) < total n f) (cov : Cover n f c) :
    total n f - total n (reference n) + savings n f ≤ count (plus n f) c := by
  have := cover_price hn ok supp cov
  omega

theorem ends_length (M : List (Point × Point)) : (ends M).length = 2*M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    change (e.1 :: e.2 :: ends M).length = _
    rw [List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem Packing.subset (p : Packing n f M) : ends M ⊆ plus n f := by
  intro a m
  obtain ⟨e,me,u⟩ := List.mem_flatMap.mp m
  obtain ⟨l,r,_⟩ := p.proper e me
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl
  · exact l
  exact r

theorem Packing.size (p : Packing n f M) : 2*M.length ≤ (plus n f).length := by
  rw [← ends_length]
  exact p.disjoint.length_le_of_subset p.subset

theorem Packing.extend {a b : Point} (p : Packing n f M)
    (ma : a ∈ plus n f) (mb : b ∈ plus n f) (e : Clash a b)
    (x : a ∉ ends M) (y : b ∉ ends M) : Packing n f ((a,b)::M) := by
  have ne : a ≠ b := by
    intro eq
    subst b
    rcases e with ⟨t,u,v⟩|⟨t,u,v⟩ <;> simp only [close] at v <;> omega
  constructor
  · intro z m
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨ma,mb,e⟩
    exact p.proper z h
  change (a::b::ends M).Nodup
  exact List.nodup_cons.mpr ⟨by simp [ne,x],List.nodup_cons.mpr ⟨y,p.disjoint⟩⟩

/-- In fact any prescribed disjoint list of clashes can be kept. -/
theorem Packing.complete (p : Packing n f M) :
    ∃ L, Packing n f L ∧ M ⊆ L ∧ Cover n f (fun a => a ∈ ends L) := by
  generalize t : (plus n f).length - 2*M.length = k
  induction k using Nat.strongRecOn generalizing M with
  | ind k ih =>
    by_cases h : Cover n f (fun a => a ∈ ends M)
    · exact ⟨M,p,fun _ u => u,h⟩
    unfold Cover at h
    simp only [Classical.not_forall,not_or] at h
    obtain ⟨a,ma,b,mb,e,x,y⟩ := h
    have v := p.extend ma mb e x y
    have size := v.size
    rw [List.length_cons] at size
    obtain ⟨L,u,s,c⟩ := ih _ (show (plus n f).length - 2*((a,b)::M).length < k by
      rw [List.length_cons];omega) v rfl
    exact ⟨L,u,fun _ m => s (List.mem_cons_of_mem _ m),c⟩

theorem packing_lower (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (win : total n (reference n) < total n f)
    (cov : Cover n f (fun a => a ∈ ends M)) :
    total n f - total n (reference n) + savings n f ≤ 2*M.length := by
  rw [← ends_length]
  refine Nat.le_trans (cover_lower hn ok supp win cov) ?_
  apply (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
  exact fun _ m => (mem_select.mp m).2

theorem disjoint_clashes (hn : 20≤n) (ok : legal n f)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (win : total n (reference n) < total n f) :
    ∃ M, Packing n f M ∧ Cover n f (fun a => a ∈ ends M) ∧
      total n f - total n (reference n) + savings n f ≤ 2*M.length := by
  have empty : Packing n f [] := ⟨by simp,List.nodup_nil⟩
  obtain ⟨M,p,_,cov⟩ := empty.complete
  exact ⟨M,p,cov,packing_lower hn ok supp win cov⟩

end GuardStrips.SquareHall.Fold
