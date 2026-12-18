import GuardStrips.RadiusHall
import GuardStrips.HallPorts

/-!
# One matching serves every radius

Process radii from large to small. Merge the old assignment with an
optimal matching on the next ball, allowing no new endpoints outside
that ball. Thus for every larger radius the number of misses *outside*
cannot decrease. Since the total number is fixed, no previously optimal
radius becomes suboptimal.
-/

namespace GuardStrips.Arms.Exchange
open Rings Hall

namespace Priority

variable {n : Nat} {f : Field} {p : Plan} {F : Site → Site}

structure Full (n : Nat) (f : Field) (p : Plan) (F : Site → Site) : Prop where
  valid : ∀ x ∈ surplus n f p, F x ∈ holes n f p ∧ conflict x (F x)
  inj : ∀ x ∈ surplus n f p, ∀ z ∈ surplus n f p, F x = F z → x = z

def free (n : Nat) (f : Field) (p : Plan) (F : Site → Site) (y : Site) :=
  ¬∃ x ∈ surplus n f p, F x = y

noncomputable def misses (n : Nat) (f : Field) (p : Plan) (F : Site → Site) (r : Nat) :=
  count (localHoles n f p r) (free n f p F)

open Classical in
private noncomputable def reversePick (xs : List Site) (F : Site → Site) (y : Site) :=
  if e : ∃ x ∈ xs, F x = y then some (Classical.choose e) else none

private theorem picked {xs : List Site} {x y : Site}
    (e : reversePick xs F y = some x) : x ∈ xs ∧ F x = y := by
  unfold reversePick at e
  split at e
  · rename_i h
    rw [← Option.some.inj e]
    exact Classical.choose_spec h
  · cases e

/-- Restrict the inverse of any full matching to the queried ball. -/
theorem lower (g : Full n f p F) (r : Nat) :
    localDefect n f p r ≤ misses n f p F r := by
  have m : Nonempty (Matching (localHoles n f p r) (surplus n f p) conflict
      (misses n f p F r)) := by
    refine ⟨⟨reversePick (surplus n f p) F,?_,?_,?_⟩⟩
    · intro y _ x e
      obtain ⟨hx,rfl⟩ := picked e
      exact ⟨hx,conflict_symm (g.valid x hx).2⟩
    · intro y _ z _ x e d
      exact (picked e).2.symm.trans (picked d).2
    · apply count_mono
      intro y _ e hit
      unfold reversePick at e
      rw [dite_eq_left hit] at e
      cases e
  exact defect_le_iff.mpr ((hall_iff (localHoles_nodup n f p r)
    (surplus_nodup n f p)).mpr m)

private theorem partition (n : Nat) (f : Field) (p : Plan) (F : Site → Site) (s : Nat) :
    misses n f p F s +
      count (select (holes n f p) (fun y => ¬gap n y ≤ s)) (free n f p F) =
      count (holes n f p) (free n f p F) := by
  have e : select (holes n f p) (fun y => gap n y ≤ s) = localHoles n f p s := by
    unfold select localHoles
    apply congrArg (fun g => (holes n f p).filter g)
    funext y
    apply Bool.eq_iff_iff.mpr
    simp
  unfold misses
  rw [← e]
  exact count_split _ _ _

private theorem balance (hn : 20 ≤ n) (ok : legal n f) (g : Full n f p F)
    {H : Site → Site} (h : Full n f p H) (s : Nat)
    (outside : ∀ y ∈ holes n f p, ¬gap n y ≤ s → free n f p F y → free n f p H y) :
    misses n f p H s ≤ misses n f p F s := by
  have a := partition n f p F s
  have b := partition n f p H s
  have total {G : Site → Site} (q : Full n f p G) :
      count (holes n f p) (free n f p G) = credits n f p :=
    unused n hn f ok p G (fun x hx => (q.valid x hx).1) q.inj
  rw [total g] at a
  rw [total h] at b
  have le : count (select (holes n f p) (fun y => ¬gap n y ≤ s)) (free n f p F) ≤
      count (select (holes n f p) (fun y => ¬gap n y ≤ s)) (free n f p H) := by
    apply count_mono
    intro y hy
    obtain ⟨hy,o⟩ := mem_select.mp hy
    exact outside y hy o
  omega

/-- Simultaneous augmentation: protect all left sites, cover every
matched endpoint of a local optimum, and do not introduce arbitrary
new endpoints elsewhere. -/
private theorem improve (hn : 20 ≤ n) (ok : legal n f) (g : Full n f p F) (r : Nat) :
    ∃ H, Full n f p H ∧ misses n f p H r = localDefect n f p r ∧
      ∀ s, r ≤ s → misses n f p H s ≤ misses n f p F s := by
  obtain ⟨m,exactLoss⟩ := radius_matching n f p r
  let port := fun y => y ∈ localHoles n f p r ∧ m.pick y ≠ none
  let right := select (holes n f p) (fun y => (∃ x ∈ surplus n f p, F x = y) ∨ port y)
  let G := fun y => (m.pick y).getD (false,false,0,0)
  have eq (y : Site) (hy : port y) : m.pick y = some (G y) := by
    unfold G
    cases e : m.pick y with
    | some _ => rfl
    | none => exact False.elim (hy.2 e)
  have left : ∀ x ∈ surplus n f p, F x ∈ right ∧ conflict x (F x) := by
    intro x hx
    obtain ⟨a,b⟩ := g.valid x hx
    exact ⟨mem_select.mpr ⟨a,.inl ⟨x,hx,rfl⟩⟩,b⟩
  have back : ∀ y ∈ right, port y → G y ∈ surplus n f p ∧ conflict (G y) y := by
    intro y _ hy
    obtain ⟨a,b⟩ := m.valid y hy.1 _ (eq y hy)
    exact ⟨a,conflict_symm b⟩
  have one : ∀ y ∈ right, port y → ∀ z ∈ right, port z → G y = G z → y = z := by
    intro y _ hy z _ hz e
    exact m.inj y hy.1 z hz.1 _ (eq y hy) (by rw [e]; exact eq z hz)
  obtain ⟨H,valid,inj,hit⟩ := ports F G left g.inj back one
  have h : Full n f p H :=
    ⟨fun x hx => ⟨(mem_select.mp (valid x hx).1).1,(valid x hx).2⟩,inj⟩
  refine ⟨H,h,Nat.le_antisymm ?_ (lower h r),?_⟩
  · rw [← exactLoss]
    apply count_mono
    intro y hy missed
    apply Classical.byContradiction
    intro picked
    have sel : port y := ⟨hy,picked⟩
    have inRight : y ∈ right := mem_select.mpr ⟨(localHoles_mem.mp hy).1,.inr sel⟩
    exact missed (hit y inRight sel)
  · intro s rs
    apply balance hn ok g h
    rintro y _ out old ⟨x,hx,rfl⟩
    have newly := (mem_select.mp (valid x hx).1).2.resolve_left old
    exact out (Nat.le_trans (localHoles_mem.mp newly.1).2 rs)

theorem simultaneous (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan)
    (k : Nat) :
    ∃ F, Full n f p F ∧ ∀ r, n ≤ r+k → misses n f p F r = localDefect n f p r := by
  induction k with
  | zero =>
    obtain ⟨F,a,b,c⟩ := matching n hn f ok p
    refine ⟨F,⟨a,b⟩,?_⟩
    intro r hr
    have e : localHoles n f p r = holes n f p := by
      apply List.filter_eq_self.mpr
      intro y _
      change decide (gap n y ≤ r) = true
      rw [decide_eq_true_eq]
      unfold gap
      omega
    rw [misses,e,radius_all n hn f ok p r (by omega)]
    exact c
  | succ k ih =>
    obtain ⟨F,g,tight⟩ := ih
    obtain ⟨H,h,eq,keep⟩ := improve hn ok g (n-(k+1))
    refine ⟨H,h,?_⟩
    intro r hr
    by_cases e : r = n-(k+1)
    · rwa [e]
    apply Nat.le_antisymm _ (lower h r)
    exact Nat.le_trans (keep r (by omega)) (Nat.le_of_eq (tight r (by omega)))

end Priority

/-- A single matching attains the minimum possible number of unused
holes in *every* closed diagonal ball, including the full graph. -/
theorem all_radii (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    ∃ F : Site → Site,
      (∀ x ∈ surplus n f p, F x ∈ holes n f p ∧ conflict x (F x)) ∧
      (∀ x ∈ surplus n f p, ∀ z ∈ surplus n f p, F x = F z → x = z) ∧
      ∀ r, count (localHoles n f p r) (fun y => ¬∃ x ∈ surplus n f p, F x = y) =
        localDefect n f p r := by
  obtain ⟨F,h,all⟩ := Priority.simultaneous n hn f ok p n
  exact ⟨F,h.valid,h.inj,fun r => all r (by omega)⟩

end GuardStrips.Arms.Exchange
