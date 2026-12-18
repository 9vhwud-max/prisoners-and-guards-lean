import GuardStrips.CylinderHallCondition
import GuardStrips.HallFinite

/-!
# Cylinder matchings

A matching of graft-only occupants into template-only holes leaves
exactly the cylinder deficit unused. The optimal loss bound for a
matching in the opposite direction is precisely the same number.
-/

namespace GuardStrips.Arms.Exchange
open Rings Hall

theorem matching_threshold (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (d : Nat) :
    Nonempty (Matching (holes n f p) (surplus n f p) conflict d) ↔ credits n f p ≤ d :=
  (hall_iff (holes_nodup n f p) (surplus_nodup n f p)).symm.trans
    (deficiency n hn f ok p d)

/-- Every such injection, not just the one supplied by Hall, has
the same number of unused holes. -/
theorem unused (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (F : Site → Site)
    (valid : ∀ x ∈ surplus n f p, F x ∈ holes n f p)
    (inj : ∀ x ∈ surplus n f p, ∀ y ∈ surplus n f p, F x = F y → x = y) :
    count (holes n f p) (fun y => ¬∃ x ∈ surplus n f p, F x = y) = credits n f p := by
  let hit := fun y => ∃ x ∈ surplus n f p, F x = y
  have unique : ((surplus n f p).map F).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (surplus_nodup n f p)
    exact fun {x y} hx hy ne eq => ne (inj x hx y hy eq)
  have perm : ((surplus n f p).map F).Perm (select (holes n f p) hit) := by
    apply (List.perm_ext_iff_of_nodup unique (select_nodup (holes_nodup n f p) hit)).mpr
    intro y
    rw [List.mem_map,mem_select]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨valid x hx,x,hx,rfl⟩
    · exact fun h => h.2
  have eq : (surplus n f p).length = count (holes n f p) hit := by
    simpa only [count,List.length_map] using perm.length_eq
  have := count_complement (holes n f p) hit
  have := full_size n hn f ok p
  change count (holes n f p) (fun y => ¬hit y) = _
  omega

theorem matching (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    ∃ F : Site → Site,
      (∀ x ∈ surplus n f p, F x ∈ holes n f p ∧ conflict x (F x)) ∧
      (∀ x ∈ surplus n f p, ∀ y ∈ surplus n f p, F x = F y → x = y) ∧
      count (holes n f p) (fun y => ¬∃ x ∈ surplus n f p, F x = y) = credits n f p := by
  obtain ⟨F,valid,inj⟩ := perfect (surplus_nodup n f p) (holes_nodup n f p)
    (reverse_condition n hn f ok p)
  exact ⟨F,valid,inj,unused n hn f ok p F (fun x hx => (valid x hx).1) inj⟩

end GuardStrips.Arms.Exchange
