import GuardStrips.RegularHall
import GuardStrips.RadiusBelt
import GuardStrips.RimLaw

/-! A profitable portable edit must break the interface at offsets 5..8.
This is an exact obstruction, not an O(1) estimate on a single edit.
Amplification removes the entire endpoint allowance. -/
namespace GuardStrips.SquareHall
open Rings Arms Hall
variable {n N k : Nat} {f : Field}

def interfaceSite (n : Nat) (p : Point) := 5 ≤ gap n p ∧ gap n p ≤ 8

def FixedRim (n : Nat) (f : Field) :=
  ∀ p ∈ cells n, interfaceSite n p → f p.1 p.2 = reference n p.1 p.2

theorem fixed_edge (hn : 20 ≤ n) (h : FixedRim n f) :
    edgeDistance n f (Witness.plan n) = 0 := by
  have matchAt (v b : Bool) (t x : Nat) (z : zone n t x) (r : rim n t x) :
      actual n f v b t x = target (Witness.plan n) v b t x := by
    rw [← Witness.matches_plan n hn v b t x z.1 z.2.1 z.2.2,site_eq,site_eq]
    apply h
    · apply cells_mem.mpr
      unfold zone at z
      cases v <;> cases b <;> simp [locate] <;> omega
    · unfold interfaceSite
      rw [Exchange.gap_locate v b z]
      unfold zone at z
      unfold rim at r
      simp only [Exchange.gap]
      omega
  let d := diff n (reference n) (Witness.plan n)
  have e : amount n d = 0 := repaired_distance n hn
  have b : edgeDistance n f (Witness.plan n) ≤ amount n d := by
    apply amount_pair
    intro v l t x z
    by_cases r : rim n t x
    · simp [extra,missing,r,matchAt v l t x z r]
    · simp [extra,missing,r]
  omega

theorem scatter_gap {t : Nat} (big : n+20*t ≤ N) {p : Point} (h : p ∈ cells n) :
    gap N (scatter n N t p) = gap n p := by
  change level N (shove n N t p.1) - level N (shove n N t p.2) +
    (level N (shove n N t p.2) - level N (shove n N t p.1)) = _
  rw [scatter_level big (cells_mem.mp h).1,scatter_level big (cells_mem.mp h).2]
  rw [Nat.add_sub_add_right,Nat.add_sub_add_right]
  rfl

theorem copies_fixed (hn : 20 ≤ n) (ok : legal n f) (h : FixedRim n f)
    (big : n+20*(n*k) ≤ N) : FixedRim N (copies n N f k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at big
    have room : n+20*(n*k) ≤ N := by omega
    intro q m r
    rw [copies]
    apply Eq.trans _ (ih room q m r)
    apply plant_outside
    intro p a eq
    obtain ⟨x,ne⟩ := (changeSet_mem ok (BandRepair.repaired_legal n hn)).mp a
    apply ne
    apply h p x
    unfold interfaceSite at r ⊢
    rw [← scatter_gap room x,eq]
    exact r

theorem coupon_hits_rim (c : Coupon n f) : ¬FixedRim n f := by
  intro fix
  let N := n+20*(n*157)
  have big : n+20*(n*157) ≤ N := Nat.le_refl _
  have p : n%2=N%2 := by unfold N; omega
  have hn := c.1
  obtain ⟨ok,e⟩ := repeat_coupon hn c.2.1 big p
  have hn' : 20 ≤ N := by omega
  have bound := rim_upper N hn' _ ok (Witness.plan N)
  rw [fixed_edge hn' (copies_fixed hn c.2.1.ok fix big)] at bound
  have low : 3*N^2+N = 5*total N (reference N) + Corner.adjustment (N%20) :=
    BandRepair.repaired_count N hn'
  have := Corner.adjustment_le N
  have := c.2.2
  omega

/-- Eligible extras avoid the interface themselves, and none of
their conflicting reference holes lies on the interface. -/
def protectedExtra (n : Nat) (f : Field) (e : Point) :=
  regular n e ∧ ¬interfaceSite n e ∧ ∀ h ∈ minus n f, close e h → ¬interfaceSite n h

theorem protected_hall (hn : 20 ≤ n) (ok : legal n f) :
    Condition (select (plus n f) (protectedExtra n f)) (minus n f) close 0 := by
  intro p
  let A := fun x => protectedExtra n f x ∧ p x
  let g := splice n (reference n) f A
  have add (x : Point) (e : x ∈ plus n g) : regular n x := by
    obtain ⟨_,_,v,u⟩ := extras_mem.mp e
    unfold g splice at v
    split at v
    · rename_i t
      exact t.2.1.1
    split at v <;> omega
  have inside : Interior n g := by
    refine ⟨splice_legal (BandRepair.repaired_legal n hn) ok _,add,?_⟩
    intro x e
    rcases List.mem_append.mp e with a|a
    · exact safe_of_near (add x a) (by unfold close; omega)
    obtain ⟨_,_,u,v⟩ := holes_mem.mp a
    unfold g splice at v
    split at v
    · omega
    split at v
    · rename_i k
      obtain ⟨z,_,r,edge⟩ := k.2
      exact safe_of_near r.1.1 edge
    omega
  have fixed : FixedRim n g := by
    rintro ⟨x,y⟩ _ r
    unfold g splice
    split
    · rename_i a
      exact False.elim (a.2.1.2.1 r)
    split
    · rename_i a
      obtain ⟨e,_,k,t⟩ := a.2
      exact False.elim (k.1.2.2 _ a.1 t r)
    rfl
  have upper : total n g ≤ total n (reference n) :=
    Nat.le_of_not_gt (fun gain => coupon_hits_rim ⟨hn,inside,gain⟩ fixed)
  have a : total n g + count (minus n f) (near (plus n f) close A) =
      total n (reference n) + count (plus n f) A :=
    splice_count (BandRepair.repaired_legal n hn) ok A
  rw [count_select,Nat.add_zero]
  refine Nat.le_trans (show count (plus n f) A ≤ count (minus n f) (near (plus n f) close A)
    by omega) ?_
  apply count_mono
  rintro x _ ⟨y,hy,sel,c⟩
  exact ⟨y,mem_select.mpr ⟨hy,sel.1⟩,sel.2,c⟩

end GuardStrips.SquareHall
