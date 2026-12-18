import GuardStrips.LayerFund
import GuardStrips.LayerDual
import GuardStrips.LayerNine

/-! # A sharp one-unit trade between transport and total cost

The support-restricted charge exceeds the unrestricted charge only
at the last request. One unit outside the old support can save at
most one deletion. Both extremes are attained. -/
namespace GuardStrips.SquareHall.Layer.Chain
open Rings Hall RigidCut RigidCut.FoldExample
set_option maxHeartbeats 2400000

def fresh (q : Point) := Fold.phase q ∉ H.map Fold.phase

def swapped : List Point := H.replace (17,17) (17,16)

def repair : Sheet := ⟨A,swapped⟩

private instance (z : Point) (g : Field) : Decidable (Fold.check g z) := by
  unfold Fold.check
  infer_instance

theorem exchange :
    fresh (17,16) ∧ swapped.length = 9 ∧ count swapped fresh = 1 ∧
    Room A swapped ∧ Split A swapped [repair] := by
  have h : ∀ p ∈ A, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      ∀ z ∈ Probe.box p 1, Fold.check (image repair) z := by
    decide +kernel
  refine ⟨by unfold fresh; decide,by decide,?_,?_,?_⟩
  · have hs : swapped =
        [(19,16),(17,16),(22,18),(20,19),(22,19),(22,22),(24,22),(27,23),(25,25)] := by decide
    rw [hs]
    unfold fresh
    simp only [count_cons,count_nil]
    decide
  · refine ⟨120,by decide,?_,?_⟩ <;> unfold NW <;> decide
  refine ⟨by simp [repair],by simp [repair],?_⟩
  intro b m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨by decide,?_⟩
  intro p u z v
  obtain ⟨x,y,r⟩ := h p u
  exact r z ((Probe.box_iff ⟨x,y⟩).mpr (by unfold Probe.within; unfold Fold.sees at v; omega))

variable {k : Nat} {D : List Point} {bs : List Sheet}

/-- The lower bound is independent of the deletion catalogue. -/
theorem free_lower (s : Schedule A D k bs) : 9*k ≤ (bs.flatMap Sheet.del).length := by
  have one : count A (fun p => p = (21,18)) = 1 := by
    unfold A
    simp only [count_cons,count_nil]
    decide
  have v := expenses (fun p => p = (21,18)) s (by
    intro b u h
    have := free_price b u.1 h
    omega)
  rw [one,sizes.1] at v
  omega

theorem exact_nine (d : Nat) : Funded A d ↔ 9 ≤ d := by
  constructor
  · rintro ⟨_,_,_,_,s,l⟩
    have := Nat.le_trans (free_lower s) l
    rw [Nat.mul_comm 9] at this
    exact Nat.le_of_mul_le_mul_left this s.pos
  intro e
  obtain ⟨_,l,_,r,t⟩ := exchange
  refine ⟨_,1,_,r,t.alloc.toSchedule,?_⟩
  have := t.outputs.length_eq
  omega

private theorem relabel (L : List Point) (h : ∀ p ∈ L, ¬fresh p) :
    ∃ M : List Point, M ⊆ H ∧ M.length = L.length ∧ M.map Fold.phase = L.map Fold.phase := by
  induction L with
  | nil => exact ⟨[],by simp,rfl,rfl⟩
  | cons p L ih =>
    obtain ⟨M,m,l,e⟩ := ih (fun a u => h a (List.mem_cons_of_mem _ u))
    have u : Fold.phase p ∈ H.map Fold.phase := Classical.not_not.mp (h _ List.mem_cons_self)
    obtain ⟨q,w,v⟩ := List.mem_map.mp u
    refine ⟨q::M,?_,by simp [l],by simp [v,e]⟩
    intro a o
    rcases List.mem_cons.mp o with rfl|g
    · exact w
    exact m g

theorem surcharge (b : Sheet) (m : b.add ⊆ A) (ok : Sound b) :
    b.add.length + count b.add (fun p => p ∈ middle) + b.add.length ≤
      b.del.length + count b.del fresh := by
  by_cases paid : ∃ q ∈ b.del, fresh q
  · obtain ⟨q,v,u⟩ := paid
    have one : 1 ≤ count b.del fresh :=
      List.length_pos_of_mem (mem_select.mpr ⟨v,u⟩)
    have nd : b.add.Nodup :=
      (List.pairwise_map.mp ok.1).imp (fun ne e => ne (congrArg Fold.phase e))
    have le : count b.add (fun p => p ∈ middle) ≤
        (select b.add (fun p => p = (21,18)) ++ [(26,24)]).length := by
      apply (select_nodup nd _).length_le_of_subset
      intro p v
      obtain ⟨w,g⟩ := mem_select.mp v
      rcases List.mem_cons.mp g with e|e
      · exact List.mem_append.mpr (.inl (mem_select.mpr ⟨w,e⟩))
      exact List.mem_append.mpr (.inr e)
    rw [List.length_append,← count,List.length_singleton] at le
    have := free_price b m ok
    omega
  obtain ⟨M,r,l,e⟩ := relabel b.del (fun p v u => paid ⟨p,v,u⟩)
  let b' : Sheet := ⟨b.add,M⟩
  have eq : image b' = image b := by funext x y; simp only [image,b',e]
  have o : Sound b' := ⟨ok.1,by rw [eq];exact ok.2⟩
  have p := pooled b' ⟨m,r⟩ o
  change b.add.length + count b.add (fun q => q ∈ middle) + b.add.length ≤ M.length at p
  omega

theorem trade (s : Schedule A D k bs) :
    10*k ≤ (bs.flatMap Sheet.del).length + count (bs.flatMap Sheet.del) fresh := by
  have aux (fs : List Sheet) (ok : ∀ b ∈ fs, b.add ⊆ A ∧ Sound b) :
      (fs.flatMap Sheet.add).length + count (fs.flatMap Sheet.add) (fun p => p ∈ middle) +
        (fs.flatMap Sheet.add).length ≤
        (fs.flatMap Sheet.del).length + count (fs.flatMap Sheet.del) fresh := by
    induction fs with
    | nil => exact Nat.le_refl _
    | cons b fs ih =>
      have v := ok b (by simp)
      have := surcharge b v.1 v.2
      have := ih (fun a m => ok a (List.mem_cons_of_mem _ m))
      simp only [List.flatMap_cons,List.length_append,Layer.cat]
      omega
  have v := aux bs (fun b m => ⟨(s.fits b m).1,s.safe b m⟩)
  have t := s.demand _ (stableA (fun p => p ∈ middle))
  have a := s.inputs
  have two : count A (fun p => p ∈ middle) = 2 := by
    unfold A
    simp only [count_cons,count_nil]
    decide
  rw [two] at t
  rw [sizes.1] at a
  omega

theorem one_required (s : Schedule A D k bs)
    (pay : (bs.flatMap Sheet.del).length ≤ k * H.length) :
    k ≤ count (bs.flatMap Sheet.del) fresh := by
  have := trade s
  rw [show H.length = 9 from rfl] at pay
  omega

end GuardStrips.SquareHall.Layer.Chain
