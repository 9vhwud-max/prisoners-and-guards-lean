import GuardStrips.CircuitSlope
import GuardStrips.CircuitVacancies
import GuardStrips.CircuitCloud
import GuardStrips.CircuitPrices
import GuardStrips.CircuitTreeBlock
import GuardStrips.CircuitBlockDegree
import GuardStrips.CircuitCostMove
import GuardStrips.CircuitRadius

/-! # From the two-centre law to rigidity at the first gain -/
namespace GuardStrips.SquareHall.RigidCut.Cost
open Rings Hall Wing CircuitBlock
set_option maxHeartbeats 1800000
variable {n : Nat} {f g : Field} {p : Point}

theorem cap (c : Canonical n f) : CloudCap n f :=
  fun _ e k => (critical c e k).1

theorem critical_cloud (c : Canonical n f) (e : Edit n g)
    (k : (minus n g).length = (minus n f).length) :
    count (cells n) (Free n g) ≤ 5 * (total n (reference n) + 1 - total n g) :=
  cloud_total (cap c) e k

theorem cloud (c : Canonical n f) (t : Tie n g)
    (k : (minus n g).length = (minus n f).length) :
    count (cells n) (Free n g) ≤ 5 ∧ ∀ p q, Free n g p → Free n g q → close p q := by
  have a : ∀ p q, Free n g p → Free n g q → close p q :=
    fun _ _ u v => Tie.close_free c (cap c) t k u v
  refine ⟨five_blanks (n:=n) (g:=g) (select_nodup (cells_nodup n) _) ?_ ?_,a⟩
  · exact fun _ m => (mem_select.mp m).2.toBlank
  exact fun x m y w => a x y (mem_select.mp m).2 (mem_select.mp w).2

/-- A whole family of drop-and-replace alternatives, specific to each
single request. The old request itself is always an option. -/
theorem alternatives (c : Canonical n f) (m : p ∈ plus n f) :
    Free n (drop n f p) p ∧ count (cells n) (Free n (drop n f p)) ≤ 5 ∧
      ∀ q, Free n (drop n f p) q → close p q ∧ Canonical n (fill (drop n f p) q) := by
  have a := drop_tie c m
  have b := drop_free c m
  obtain ⟨v,s⟩ := cloud c a (drop_del n f p)
  exact ⟨b,v,fun q x => ⟨s _ _ b x,Free.canonical c a (drop_del n f p) x⟩⟩

/-- Below the critical deletion budget no edit wins; above it, each
extra hole buys at most one more unit of gain. -/
theorem beyond (c : Canonical n f) (e : Edit n g) :
    total n g ≤ total n (reference n) + ((minus n g).length + 1 - (minus n f).length) := by
  by_cases b : (minus n f).length ≤ (minus n g).length
  · obtain ⟨v,u,_,_,m,l⟩ := slope c.large e b
    have := cap c v u m
    omega
  by_cases w : total n (reference n) < total n g
  · exact False.elim (b (lower c (g:=g) ⟨e.ok,e.support,w⟩).2)
  omega

/-- In the five-point example every nonempty *proper* active cut
has surplus, in spite of equality on the full set. -/
theorem Five.proper (Q : Point → Prop) (lo : 0 < count five Q) (hi : count five Q < 5) :
    count five Q < count holes5 (Neighbours 140 example5 Q) := by
  let N := Neighbours 140 example5 Q
  have r : requests 140 example5 = five := sharp.2.2.1
  have ok : legal 140 (undo 140 example5 (fun x => ¬Q x) (fun y => ¬N y)) := by
    apply safe_undo (by decide) Five.source.1
    intro x m y _ keep no edge
    exact no ⟨x,r.symm ▸ (Five.source.2.1 ▸ m),Classical.not_not.mp keep,edge⟩
  have pos : 0 < count holes5 N := by
    obtain ⟨x,m,t⟩ := count_pos.mp lo
    have b := CircuitBlock.two_active (Q:=Q) (by decide) Five.source.1 (p:=x) (r.symm ▸ m) t
    rw [Five.source.2.2] at b
    exact Nat.lt_of_lt_of_le (by decide) b
  have a := count_complement holes5 N
  have b := count_complement five Q
  have h : holes5.length = 5 := rfl
  have k : five.length = 5 := rfl
  change count five Q < count holes5 N
  by_cases full : count holes5 N = 5
  · omega
  have v := Five.locked ok (by omega) (by omega)
  omega

end GuardStrips.SquareHall.RigidCut.Cost
