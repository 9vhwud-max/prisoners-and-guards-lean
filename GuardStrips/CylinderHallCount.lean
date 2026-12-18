import GuardStrips.CylinderHallModel

/-!
# Census of a cylinder cut

The `amount` expressions are unweighted cardinalities: the two grids are
binary on the zone, and all coordinates in the census occur exactly once.
-/
namespace GuardStrips.Arms.Exchange
open Rings Band

private def reading (g : Values) (a : Site) := g a.1 a.2.1 a.2.2.1 a.2.2.2

private theorem arm_sum (n : Nat) (g : Values) (v h : Bool) (ts : List Nat) :
    ((ts.flatMap (rowSites n (v,h))).map (reading g)).sum =
    (ts.map (line n g v h)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,ih,rowSites,List.map_map,Function.comp_def,reading,line]

private theorem sites_sum (n : Nat) (g : Values) :
    ((sites n).map (reading g)).sum = amount n g := by
  simp only [sites,flags,List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,
    List.map_nil,List.sum_nil,armSites,arm_sum,amount_sides,Rigid.sum,Nat.add_assoc,Nat.add_zero]

private theorem filterSum (xs : List Site) (P Q : Site → Bool) :
    ((xs.filter P).filter Q).length =
      (xs.map fun x => if P x && Q x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : P x <;> cases b : Q x <;>
      simp only [List.filter_cons,List.map_cons,List.sum_cons,a,b,Bool.and_self,
        Bool.and_false,Bool.false_and,ite_true,Bool.false_eq_true,ite_false,
        List.length_cons,ih,Nat.zero_add,Nat.add_comm]

theorem holes_count (n : Nat) (f : Field)
    (p : Plan) (U : Mask) :
    ((holes n f p).filter (selected U)).length = amount n (gain n f p U) := by
  rw [holes,filterSum,← sites_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨v,h,t,x⟩ _
  have := (target_cylinder p v h (blocks n) n).bin t x
  cases a : U v h t x <;>
    by_cases b : graft n f p v h t x < target p v h t x <;>
    simp [selected,isHole,reading,gain,a,b] <;> omega

theorem surplus_count (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (p : Plan) (U : Mask) :
    ((surplus n f p).filter (selected U)).length = amount n (loss n f p U) := by
  rw [surplus,filterSum,← sites_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨v,h,t,x⟩ hw
  have hx := (sites_mem.mp hw).2.2
  have bin := (hybrid_cylinder n hn f ok p v h).bin t x
  rw [hybrid,Nat.mod_eq_of_lt (by omega : x < 2*n)] at bin
  cases a : U v h t x <;>
    by_cases b : target p v h t x < graft n f p v h t x <;>
    simp [selected,isSurplus,reading,loss,a,b] <;> omega

/-- Exact imbalance, including guarded and terminal sites. -/
theorem full_size (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    (holes n f p).length = (surplus n f p).length + credits n f p := by
  have e := (full_cut n hn f ok p).2
  rw [← holes_count n f,← surplus_count n hn f ok] at e
  have filt (xs : List Site) : xs.filter (selected allSites) = xs :=
    List.filter_eq_self.mpr fun _ _ => rfl
  rwa [filt,filt] at e

end GuardStrips.Arms.Exchange
