import GuardStrips.CircuitBlock
import GuardStrips.CircuitTwinWindow

/-! # A neutral five-site edit with no affordable proper reversal

All 32 restoration prices are computed against the full occupancy law,
not just against a conflict graph. The Boolean table gives both a
witness at each stated cost and a refutation of every cheaper move. -/
namespace GuardStrips.SquareHall.RigidCut.Cost.Five
open Hall Rings CircuitBlock
set_option maxHeartbeats 2400000

def price (J : List Point) : Nat :=
  match J.length with
  | 0 => 0
  | 1 => if (40,32) ∈ J ∨ (38,33) ∈ J then 3 else 2
  | 2 => if ((40,30) ∈ J ∧ (40,32) ∈ J) ∨ ((38,35) ∈ J ∧ (39,35) ∈ J)
      then 3 else 4
  | 3 => if ((40,30) ∈ J ∧ (40,32) ∈ J) ∨ ((40,30) ∉ J ∧ (40,32) ∉ J)
      then 4 else 5
  | _ => 5

def after (D J : List Point) : Field := fun x y =>
  if (x,y) ∈ D then 0 else if (x,y) ∈ J then 1 else example5 x y

def fits (D J : List Point) := J.all (Probe.pass (after D J))

private theorem scan :
    ((Front.parts holes5).all fun J =>
      decide (0 < J.length → J.length < 5 → J.length < price J) &&
      ((Front.parts five).all fun D => !fits D J || decide (price J ≤ D.length)) &&
      ((Front.parts five).any fun D => decide (D.length = price J) && fits D J)) = true := by
  native_decide

theorem source : legal 140 example5 ∧ plus 140 example5 = five ∧ minus 140 example5 = holes5 :=
  ⟨sharp.1,(Layer.all_requests sharp.1 sharp.2.1).symm.trans sharp.2.2.1,sharp.2.2.2.1⟩

variable {D J : Point → Prop}

private theorem eq_after :
    after (select five D) (select holes5 J) = undo 140 example5 D J := by
  funext x y
  simp only [after,undo,source.2.1,source.2.2,mem_select]
  congr <;> simp [source.2.1,source.2.2]

private theorem local_iff :
    fits (select five D) (select holes5 J) = true ↔ legal 140 (undo 140 example5 D J) := by
  rw [fits,eq_after,List.all_eq_true]
  have margin (q : Point) (m : q ∈ holes5) : NW 140 q := by
    apply sharp.2.1
    change q ∈ plus 140 example5 ++ minus 140 example5
    rw [source.2.2]
    exact List.mem_append.mpr (.inr m)
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨z,l⟩ := failure source.1 bad
    obtain ⟨_,_,q,m,_,t,_,_,s⟩ := influence (by decide) source.1 l
    rw [source.2.2] at m
    have w := margin q m
    unfold NW at w
    unfold sees at s
    have u := h q (mem_select.mpr ⟨m,t⟩)
    rw [Probe.pass,List.all_eq_true] at u
    have v := of_decide_eq_true (u z ((Probe.box_iff (by omega)).mpr
      (by unfold Probe.within; omega)))
    obtain ⟨_,one,high⟩ := l
    have cap (x : Nat) (a : 1≤x) (b : x+1<140) : span 140 x = 3 := by
      simp [span,show x≠0 by omega,b]
    rw [cap z.1 (by omega) (by omega),cap z.2 (by omega) (by omega)] at high
    let f := undo 140 example5 D J
    have r (i j : Nat) (a : i≤2) (b : j≤2) :
        window f 140 z.1 z.2 i j = f (z.1+i-1) (z.2+j-1) := by
      unfold window pad
      rw [ite_eq_right (by omega)]
    change 8 < 2 * around (window f 140 z.1 z.2) at high
    unfold around at high
    rw [r 0 0 (by decide) (by decide),
        r 1 0 (by decide) (by decide),
        r 2 0 (by decide) (by decide),
        r 0 1 (by decide) (by decide),
        r 2 1 (by decide) (by decide),
        r 0 2 (by decide) (by decide),
        r 1 2 (by decide) (by decide),
        r 2 2 (by decide) (by decide)] at high
    unfold f at high
    simp only [around] at v
    omega
  · intro ok q a
    have w := margin q (mem_select.mp a).1
    apply Twin.below (c:=(0,0)) (q:=(0,0)) ok
    · simpa [Twin.shift] using w
    · unfold NW at w; omega
    · decide
    · intro t _
      simp [Twin.shift]

private theorem exact_list {xs L : List Point} (nd : xs.Nodup) (h : L ∈ Front.parts xs) :
    select xs (fun x => x ∈ L) = L := by
  induction xs generalizing L with
  | nil => simp [Front.parts] at h; simp [h,select]
  | cons p ps ih =>
    obtain ⟨np,n⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp h with m|m
    · have no : p ∉ L := fun t => np (Front.part_sub m t)
      have r := ih n m
      simpa [select,no] using r
    · obtain ⟨M,a,rfl⟩ := List.mem_map.mp m
      have u : select ps (fun x => x ∈ p::M) = select ps (fun x => x ∈ M) := by
        unfold select
        apply List.filter_congr
        intro x hx
        simp [show x ≠ p from fun e => np (e ▸ hx)]
      have l := u.trans (ih n a)
      simpa [select] using l

theorem prices (J : Point → Prop) :
    (∀ D, legal 140 (undo 140 example5 D J) → price (select holes5 J) ≤ count five D) ∧
    (∃ D, legal 140 (undo 140 example5 D J) ∧ count five D = price (select holes5 J)) ∧
    (0 < count holes5 J → count holes5 J < 5 → count holes5 J < price (select holes5 J)) := by
  have s := List.all_eq_true.mp scan (select holes5 J) (Front.part_filter _ _)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,Bool.not_eq_true'] at s
  obtain ⟨⟨gt,low⟩,D,m,p,h⟩ := s
  refine ⟨?_,?_,gt⟩
  · intro E ok
    exact (low (select five E) (Front.part_filter _ _)).resolve_left
      (by rw [local_iff.mpr ok];decide)
  · refine ⟨fun x => x ∈ D,local_iff.mp ?_,?_⟩
    · rwa [exact_list (by decide) m]
    · rwa [count,exact_list (by decide) m]

theorem locked {D J : Point → Prop}
    (ok : legal 140 (undo 140 example5 D J)) (lo : 0 < count holes5 J)
    (hi : count holes5 J < 5) : count holes5 J < count five D :=
  Nat.lt_of_lt_of_le ((prices J).2.2 lo hi) ((prices J).1 D ok)

end GuardStrips.SquareHall.RigidCut.Cost.Five
