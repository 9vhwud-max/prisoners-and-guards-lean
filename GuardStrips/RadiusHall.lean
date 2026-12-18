import GuardStrips.CylinderHall
import GuardStrips.HallDefect
import GuardStrips.ExchangeCollar

/-!
# A hierarchy of local Hall certificates

At radius r, only template holes at distance at most r from the
diagonal are requested. All surplus sites are offered, but the
distance-two conflict rule only reads them out to radius r+4.
-/
namespace GuardStrips.Arms.Exchange
open Rings Hall

def gap (n : Nat) (a : Site) : Nat :=
  min (a.2.2.2 - a.2.2.1) (n-1-a.2.2.2-a.2.2.1)

def localHoles (n : Nat) (f : Field) (p : Plan) (r : Nat) :=
  (holes n f p).filter (fun a => decide (gap n a ≤ r))

noncomputable def localDefect (n : Nat) (f : Field) (p : Plan) (r : Nat) :=
  defect (localHoles n f p r) (surplus n f p) conflict

theorem localHoles_mem {a : Site} {n r : Nat} {f : Field} {p : Plan} :
    a ∈ localHoles n f p r ↔ a ∈ holes n f p ∧ gap n a ≤ r := by
  simp [localHoles]

theorem localHoles_nodup (n : Nat) (f : Field) (p : Plan) (r : Nat) :
    (localHoles n f p r).Nodup := (holes_nodup n f p).filter _

theorem radius_count (n : Nat) (f : Field) (p : Plan) (r : Nat) :
    (localHoles n f p r).length =
      amount n (gain n f p (fun _ _ t x => decide (x ≤ t+r ∨ n ≤ x+t+(r+1)))) := by
  rw [← holes_count,localHoles]
  apply congrArg List.length
  apply congrArg (fun g => (holes n f p).filter g)
  funext a
  simp only [selected]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  unfold gap
  omega

theorem radius_lower (n : Nat) (f : Field) (p : Plan) (r : Nat) :
    (localHoles n f p r).length ≤ (surplus n f p).length + localDefect n f p r := by
  have h := defect_condition (localHoles n f p r) (surplus n f p) conflict (fun _ => True)
  rw [count_true] at h
  exact Nat.le_trans h (Nat.add_le_add_right (count_le _ _) _)

theorem radius_matching (n : Nat) (f : Field) (p : Plan) (r : Nat) :
    ∃ m : Matching (localHoles n f p r) (surplus n f p) conflict (localDefect n f p r),
      m.missed = localDefect n f p r :=
  least_missed (localHoles_nodup n f p r) (surplus_nodup n f p) conflict

private theorem defect_subset {xs zs ys : List Site} (hx : xs.Nodup) (sub : xs ⊆ zs) :
    defect xs ys conflict ≤ defect zs ys conflict := by
  apply defect_le_iff.mpr
  intro q
  let P := fun x => x ∈ xs ∧ q x
  have c : count xs q ≤ count zs P := by
    apply (select_nodup hx q).length_le_of_subset
    intro x h
    have h' := mem_select.mp h
    exact mem_select.mpr ⟨sub h'.1,h'⟩
  refine Nat.le_trans c (Nat.le_trans (defect_condition zs ys conflict P)
    (Nat.add_le_add_right ?_ _))
  apply count_mono
  rintro y _ ⟨x,_,⟨hx,qx⟩,adj⟩
  exact ⟨x,hx,qx,adj⟩

theorem radius_mono (n : Nat) (f : Field) (p : Plan) {r s : Nat} (h : r ≤ s) :
    localDefect n f p r ≤ localDefect n f p s := by
  apply defect_subset (localHoles_nodup n f p r)
  intro a ha
  have h' := localHoles_mem.mp ha
  exact localHoles_mem.mpr ⟨h'.1,Nat.le_trans h'.2 h⟩

theorem radius_upper (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : Nat) : localDefect n f p r ≤ credits n f p := by
  refine Nat.le_trans (defect_subset (zs:=holes n f p) (localHoles_nodup n f p r)
    (fun _ h => (localHoles_mem.mp h).1)) ?_
  exact defect_le_iff.mpr ((deficiency n hn f ok p _).mpr (Nat.le_refl _))

theorem radius_all (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : Nat) (hr : n ≤ 2*r+2) : localDefect n f p r = credits n f p := by
  apply Nat.le_antisymm (radius_upper n hn f ok p r)
  have e : localHoles n f p r = holes n f p := by
    apply List.filter_eq_self.mpr
    intro a _
    change decide (gap n a ≤ r) = true
    rw [decide_eq_true_eq]
    unfold gap
    omega
  rw [localDefect,e]
  exact (deficiency n hn f ok p _).mp (defect_condition _ _ _)

/-- Conflict can increase the offset by at most four. -/
theorem gap_bound (n : Nat) {a b : Site} (adj : conflict a b) : gap n b ≤ gap n a + 4 := by
  unfold gap
  unfold conflict at adj
  omega

def localSurplus (n : Nat) (f : Field) (p : Plan) (s : Nat) :=
  (surplus n f p).filter (fun a => decide (gap n a ≤ s))

theorem localSurplus_mem {a : Site} {n r : Nat} {f : Field} {p : Plan} :
    a ∈ localSurplus n f p r ↔ a ∈ surplus n f p ∧ gap n a ≤ r := by
  simp [localSurplus]

theorem localSurplus_count (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (s : Nat) :
    (localSurplus n f p s).length =
      amount n (loss n f p (fun _ _ t x => decide (x ≤ t+s ∨ n ≤ x+t+(s+1)))) := by
  rw [← surplus_count n hn f ok,localSurplus]
  apply congrArg List.length
  apply congrArg (fun g => (surplus n f p).filter g)
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [selected]
  rw [decide_eq_true_eq,decide_eq_true_eq]
  unfold gap
  omega

/-- The ostensibly global right shore can be truncated exactly.
This equality needs neither legality nor a lower bound on the side. -/
theorem radius_local (n : Nat) (f : Field) (p : Plan) (r : Nat) :
    localDefect n f p r =
      defect (localHoles n f p r) (localSurplus n f p (r+4)) conflict := by
  have e (P : Site → Prop) :
      count (surplus n f p) (near (localHoles n f p r) conflict P) =
      count (localSurplus n f p (r+4)) (near (localHoles n f p r) conflict P) := by
    unfold count select localSurplus
    rw [List.filter_filter]
    apply congrArg List.length
    apply congrArg (fun g => (surplus n f p).filter g)
    funext b
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨h,?_⟩
      obtain ⟨a,ha,_,adj⟩ := h
      have := (localHoles_mem.mp ha).2
      have := gap_bound n adj
      omega
    · exact fun h => h.1
  apply Nat.le_antisymm
  · apply defect_le_iff.mpr
    intro P
    rw [e]
    exact defect_condition _ _ _ P
  · apply defect_le_iff.mpr
    intro P
    rw [← e]
    exact defect_condition _ _ _ P

theorem radius_collar (n : Nat) (f : Field) (p : Plan) (r : Nat) :
    (localHoles n f p r).length ≤
      (localSurplus n f p (r+4)).length + localDefect n f p r := by
  have h := defect_condition (localHoles n f p r) (localSurplus n f p (r+4))
    conflict (fun _ => True)
  rw [count_true,← radius_local] at h
  exact Nat.le_trans h (Nat.add_le_add_right (count_le _ _) _)

theorem rebate_le_radius (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (r : Nat) (hr : 8 ≤ r) : rebate n f p ≤ localDefect n f p r := by
  apply Nat.le_trans _ (radius_mono n f p hr)
  have h := radius_collar n f p 8
  rw [radius_count,localSurplus_count n hn f ok] at h
  change amount n (gain n f p (face n)) ≤
    amount n (loss n f p (shield n)) + localDefect n f p 8 at h
  have a : amount n (missing n f p) ≤ amount n (gain n f p (face n)) := by
    apply exchange_mono
    intro v h t x z
    simp only [missing,gain,face,decide_eq_true_eq,graft,z,ite_true]
    split <;> first | omega | split <;> omega
  have b : amount n (loss n f p (shield n)) ≤ amount n (shoulder n f p) :=
    exchange_mono _ _ _ fun v h t x z => Nat.le_of_eq (shoulder_eq n f p v h t x z)
  unfold rebate
  omega

end GuardStrips.Arms.Exchange
