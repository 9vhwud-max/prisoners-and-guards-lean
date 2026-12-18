import GuardStrips.ReliefCore
import GuardStrips.ReliefColor
import GuardStrips.RigidCutBanks

/-! # Three independent active assignments and the wing comparison

Colours 0, 1, 2 mean, respectively: exterior banks, seven central
offsets, positive interface. A comparison assignment is fixed before
computing any terminal charges; it can be reused for different terminal
matchings. All its edges are active.
-/
namespace GuardStrips.SquareHall.PathCharge
open Rings Hall Hall.Relief Wing RigidCut
variable {n : Nat} {f : Field} {p q : Point}
set_option maxHeartbeats 1200000

def sector (n : Nat) (p : Point) : Nat :=
  if delta n p ≤ -4 ∨ 9 ≤ delta n p then 0 else if delta n p ≤ 3 then 1 else 2

theorem color (n : Nat) (p : Point) :
    (sector n p = 0 ∧ (delta n p ≤ -4 ∨ 9 ≤ delta n p)) ∨
    (sector n p = 1 ∧ -3 ≤ delta n p ∧ delta n p ≤ 3) ∨
    (sector n p = 2 ∧ 4 ≤ delta n p ∧ delta n p ≤ 8) := by
  unfold sector; split <;> (try split) <;> omega

/-- The *certified* hole support, not the whole conflict neighbourhood. -/
def band (i : Nat) (d : Int) : Prop :=
  (i=0 ∧ (d ≤ 0 ∨ 5 ≤ d)) ∨ (i=1 ∧ -4 ≤ d ∧ d ≤ 5) ∨ (i=2 ∧ 2 ≤ d ∧ d ≤ 10)

def scope (i : Nat) (d : Int) : Prop :=
  (i=0 ∧ (d ≤ 0 ∨ 5 ≤ d)) ∨ (i=1 ∧ -7 ≤ d ∧ d ≤ 7) ∨ (i=2 ∧ 0 ≤ d ∧ d ≤ 12)

theorem close_scope (n : Nat) (h : close p q) : scope (sector n p) (delta n q) := by
  have := delta_step (n:=n) h
  have := color n p
  unfold scope; omega

structure Plan (n : Nat) (f : Field) (G : Point → Point) : Prop where
  maps : Palette (requests n f) (minus n f) (Active n f) (sector n) G
  range : ∀ p ∈ requests n f, band (sector n p) (delta n (G p))

theorem plan (hn : 20≤n) (ok : legal n f) : ∃ G, Plan n f G := by
  obtain ⟨A,a,u⟩ := perfect (select_nodup (select_nodup (extras_nodup _ _ _) _) _)
    (holes_nodup _ _ _) (active_outer hn ok)
  obtain ⟨m⟩ := active_core_matching hn ok
  obtain ⟨K,k,v⟩ := m.full
  obtain ⟨b⟩ := active_matching hn ok
  obtain ⟨B,i,w⟩ := b.full
  let G := fun p => if sector n p=0 then A p else if sector n p=1 then K p else B p
  have a0 {p} (mp : p ∈ requests n f) (e : sector n p=0) :
      p ∈ select (requests n f) (Bridge.banks n) := by
    refine mem_select.mpr ⟨mp,?_⟩
    have := color n p
    unfold Bridge.banks; omega
  have k1 {p} (mp : p ∈ requests n f) (e : sector n p=1) : p ∈ Hearth.asks n f := by
    obtain ⟨h,r⟩ := mem_select.mp mp
    refine mem_select.mpr ⟨h,r,?_⟩
    have := color n p
    unfold Hearth.mid; omega
  have b2 {p} (mp : p ∈ requests n f) (e : sector n p=2) : p ∈ Ledge.asks n f := by
    obtain ⟨h,r⟩ := mem_select.mp mp
    refine mem_select.mpr ⟨h,r,?_⟩
    have := color n p
    have := Bridge.abs_gap n p
    unfold Ledge.mid; omega
  have covered (p) (mp : p ∈ requests n f) :
      (G p ∈ minus n f ∧ Active n f p (G p)) ∧ band (sector n p) (delta n (G p)) := by
    rcases color n p with ⟨e,_⟩|⟨e,_⟩|⟨e,d⟩
    · obtain ⟨my,t⟩ := a p (a0 mp e)
      have s := close_scope n (active_close t)
      have eq : G p = A p := by simp [G,e]
      rw [eq]
      exact ⟨⟨my,t⟩,Or.inl ⟨e,by unfold scope at s; omega⟩⟩
    · obtain ⟨my,t⟩ := k p (k1 mp e)
      obtain ⟨h,r⟩ := mem_select.mp my
      have eq : G p = K p := by simp [G,e]
      rw [eq]
      exact ⟨⟨h,t⟩,Or.inr (.inl ⟨e,r⟩)⟩
    · obtain ⟨my,t⟩ := i p (b2 mp e)
      obtain ⟨h,r⟩ := mem_select.mp my
      have eq : G p = B p := by simp [G,e]
      rw [eq]
      refine ⟨⟨h,t⟩,Or.inr (.inr ⟨e,?_⟩)⟩
      have := delta_step (n:=n) (active_close t)
      have := Bridge.abs_gap n (B p)
      unfold Ledge.flank at r
      omega
  refine ⟨G,⟨fun p h => (covered p h).1,?_⟩,fun p h => (covered p h).2⟩
  intro x mx y my eq d
  rcases color n x with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · exact u _ (a0 mx e) _ (a0 my (d.symm.trans e)) (by simpa [G,←d,e] using eq)
  · exact v _ (k1 mx e) _ (k1 my (d.symm.trans e)) (by simpa [G,←d,e] using eq)
  · exact w _ (b2 mx e) _ (b2 my (d.symm.trans e)) (by simpa [G,←d,e] using eq)

theorem wings (hn : 20≤n) (ok : legal n f) :
    ∃ J, Route (requests n f) (minus n f) (Active n f) (fun x => ¬Bridge.marked n x) J := by
  have h : Condition (select (requests n f) (fun x => ¬Bridge.marked n x))
      (select (minus n f) (fun _ => True)) (Active n f) 0 := by
    apply lift_condition hn ok
    intro g v
    rw [show select (minus n g) (fun _ => True) = minus n g by simp [select]]
    apply joint_condition hn v
    intro p mp e
    obtain ⟨m,r⟩ := mem_select.mp mp
    exact (Classical.byContradiction (fun a => e ((exception_iff m r).mp a)) :
      chosen n p).2
  rw [show select (minus n f) (fun _ => True) = minus n f by simp [select]] at h
  exact start (select_nodup (extras_nodup _ _ _) _) (holes_nodup _ _ _) h

end GuardStrips.SquareHall.PathCharge
