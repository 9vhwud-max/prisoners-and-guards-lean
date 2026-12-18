import GuardStrips.LayerNine
import GuardStrips.LayerPrice
import GuardStrips.LayerWinding

/-! # Multiplicity certificates for windows of a winding edit

Ignore four specified template-zero phases, since deleting them has
no effect on a sheet. Each of the remaining phases can be billed at
most once in a packing, or twice in the half-weight packing. -/
namespace GuardStrips.SquareHall.Layer.Winding
open Rings Hall Chain
set_option maxHeartbeats 2200000

def heavy : List Point := [(29,27),(31,28),(34,31),(39,37)]

private abbrev Key := Int × Nat

private def voids : List Point := [(33,31),(34,30),(36,31),(28,27)]
private def blank := voids.map Fold.phase
private def clean (b : Sheet) : Sheet :=
  ⟨b.add,b.del.filter (fun q => decide (Fold.phase q ∉ blank))⟩

variable {b : Sheet} {k : Nat} {xs : List Key}

private theorem absent {x y : Nat} (v : Fold.phase (x,y) ∈ blank) :
    template x y = 0 := by
  obtain ⟨p,m,e⟩ := List.mem_map.mp v
  have h : ∀ q ∈ voids, template q.1 q.2 = 0 := by decide
  exact (Fold.template_phase e).symm.trans (h p m)

private theorem clean_iff (b : Sheet) (t : Key) :
    t ∈ (clean b).del.map Fold.phase ↔ t ∈ b.del.map Fold.phase ∧ t ∉ blank := by
  constructor
  · intro u
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp u
    obtain ⟨v,w⟩ := List.mem_filter.mp m
    exact ⟨List.mem_map.mpr ⟨p,v,rfl⟩,of_decide_eq_true w⟩
  rintro ⟨h,d⟩
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨m,decide_eq_true d⟩,rfl⟩

private theorem clean_ok (h : Sound b) : Sound (clean b) := by
  have eq : image (clean b) = image b := by
    funext x y
    simp only [image,clean_iff,show (clean b).add = b.add from rfl]
    by_cases v : Fold.phase (x,y) ∈ blank
    · simp [v,absent v]
    simp only [v,not_false_eq_true,and_true]
  exact ⟨h.1,fun p m z s => eq.symm ▸ h.2 p m z s⟩

private def passes (xs : List Key) (k : Nat) : Bool :=
  xs.all (fun x => decide (x ∈ blank ∨ xs.count x ≤ k))

private theorem step (x : Key) (xs ds : List Key) :
    count xs (fun t => t ∈ x::ds) ≤ xs.count x + count xs (fun t => t ∈ ds) := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    rw [count_cons,count_cons,List.count_cons]
    by_cases e : y = x
    · subst y
      simp only [List.mem_cons_self,ite_true,beq_self_eq_true]
      omega
    simp only [List.mem_cons,e,false_or,beq_iff_eq,ite_false] at ih ⊢
    omega

private theorem pays (d : List Key) (pure : ∀ t ∈ d, t ∉ blank)
    (test : passes xs k = true) : count xs (fun t => t ∈ d) ≤ k * d.length := by
  induction d with
  | nil => simp
  | cons t d ih =>
    have cap : xs.count t ≤ k := by
      by_cases h : t ∈ xs
      · exact (of_decide_eq_true (List.all_eq_true.mp test t h)).resolve_left
          (pure t List.mem_cons_self)
      simp [List.count_eq_zero_of_not_mem h]
    have r := ih (fun x m => pure x (List.mem_cons_of_mem _ m))
    have := step t xs d
    rw [List.length_cons,Nat.mul_succ]
    omega

private noncomputable def bill (b : Sheet) (xs : List Key) :=
  count xs (fun t => t ∈ b.del.map Fold.phase)

private theorem cat (b : Sheet) (xs ys : List Key) :
    bill b (xs ++ ys) = bill b xs + bill b ys := by
  simp only [bill,count,select,List.filter_append,List.length_append]

private theorem limit (b : Sheet) (test : passes xs k = true) :
    bill (clean b) xs ≤ k * b.del.length := by
  have h := pays ((clean b).del.map Fold.phase)
    (fun t m => ((clean_iff b t).mp m).2) test
  rw [List.length_map] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (List.length_filter_le _ _))

private abbrev x1 := till (29,27) (28,28)
private abbrev x2 := till (29,27) (29,26)
private abbrev y1 := till (31,28) (31,28)
private abbrev z1 := till (34,31) (34,31)
private abbrev z2 := till (34,31) (33,30)
private abbrev z3 := till (34,31) (33,32)
private abbrev z4 := till (34,31) (35,30)
private abbrev u1 := till (36,32) (37,32)
private abbrev u2 := till (36,32) (35,33)
private abbrev v1 := till (38,34) (38,35)
private abbrev v2 := till (38,34) (38,33)

private theorem pack1 : passes (x1 ++ y1 ++ z1 ++ u1 ++ v1) 1 = true := by decide
private theorem pack2 : passes (x1 ++ x1 ++ z1 ++ z2 ++ z3 ++ z4 ++ u1 ++ u1 ++ v1 ++ v1)
    2 = true := by decide
private theorem pack3 : passes (x1 ++ x2 ++ u2 ++ v2) 1 = true := by decide

private def mark (b : Sheet) (p : Point) : Nat := if p ∈ b.add then 1 else 0


private theorem one_end (ok : Sound b) :
    mark b (29,27) + mark b (39,37) ≤ 1 := by
  have no (u : (29,27) ∈ b.add) (v : (39,37) ∈ b.add) : False :=
    (by decide : ((29,27) : Point) ≠ (39,37)) (phase_injective ok.1 u v (by decide))
  unfold mark
  split <;> split <;> first | decide | exact False.elim (no (by assumption) (by assumption))

private theorem join (a b m n : Nat) (h : a + b ≤ 1)
    (u : 1*a ≤ m) (v : 1*a ≤ n) (w : 1*b ≤ m) (t : 1*b ≤ n) :
    a + b ≤ m ∧ a + b ≤ n := by
  by_cases ha : a = 0 <;> omega

private theorem ends (ok : Sound b) :
    mark b (29,27) + mark b (39,37) ≤ bill b x1 ∧
    mark b (29,27) + mark b (39,37) ≤ bill b x2 := by
  have r1 : till (39,37) (38,38) = x1 := by decide
  have r2 : till (39,37) (39,36) = x2 := by decide
  have a1 := local_bill (p:=(29,27)) (z:=(28,28)) (r:=1) ok
    (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have a2 := local_bill (p:=(29,27)) (z:=(29,26)) (r:=1) ok
    (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have a3 := local_bill (p:=(39,37)) (z:=(38,38)) (r:=1) ok
    (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have a4 := local_bill (p:=(39,37)) (z:=(39,36)) (r:=1) ok
    (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  rw [r1] at a3
  rw [r2] at a4
  exact join _ _ _ _ (one_end ok) a1 a2 a3 a4

private theorem weight (M a e c d g : Nat) (ha : a ≤ 1)
    (p1 : a + 3*e + 2*c + d + g ≤ M)
    (p2 : 2*a + 5*c + 2*d + 2*g ≤ 2*M)
    (p3 : 2*a + d + g ≤ M) :
    2*a + 2*e + 2*c + d + g ≤ M := by
  by_cases b : e ≥ 1
  · omega
  by_cases t : c ≥ 1 <;> omega

private theorem price (b : Sheet) (ok : Sound b) :
    2*(mark b (29,27) + mark b (39,37)) + 2*mark b (31,28) +
    2*mark b (34,31) + mark b (36,32) + mark b (38,34) ≤ b.del.length := by
  have sound := clean_ok ok
  obtain ⟨a1,a2⟩ := ends sound
  have hy1 : 3 * mark b (31,28) ≤ bill (clean b) y1 :=
    local_bill (p:=(31,28)) (z:=(31,28)) (r:=3) sound
      (by unfold Fold.sees; decide) (.inr rfl) (by decide) (by decide)
  have hz1 : 2 * mark b (34,31) ≤ bill (clean b) z1 :=
    local_bill (p:=(34,31)) (z:=(34,31)) (r:=2) sound
      (by unfold Fold.sees; decide) (.inr rfl) (by decide) (by decide)
  have hz2 : 1 * mark b (34,31) ≤ bill (clean b) z2 :=
    local_bill (p:=(34,31)) (z:=(33,30)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have hz3 : 1 * mark b (34,31) ≤ bill (clean b) z3 :=
    local_bill (p:=(34,31)) (z:=(33,32)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have hz4 : 1 * mark b (34,31) ≤ bill (clean b) z4 :=
    local_bill (p:=(34,31)) (z:=(35,30)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have hu1 : 1 * mark b (36,32) ≤ bill (clean b) u1 :=
    local_bill (p:=(36,32)) (z:=(37,32)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have hu2 : 1 * mark b (36,32) ≤ bill (clean b) u2 :=
    local_bill (p:=(36,32)) (z:=(35,33)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have hv1 : 1 * mark b (38,34) ≤ bill (clean b) v1 :=
    local_bill (p:=(38,34)) (z:=(38,35)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  have hv2 : 1 * mark b (38,34) ≤ bill (clean b) v2 :=
    local_bill (p:=(38,34)) (z:=(38,33)) (r:=1) sound
      (by unfold Fold.sees; decide) (.inl rfl) (by decide) (by decide)
  change mark b (29,27) + mark b (39,37) ≤ bill (clean b) x1 at a1
  change mark b (29,27) + mark b (39,37) ≤ bill (clean b) x2 at a2
  apply weight _ _ _ _ _ _ (one_end ok)
  · have h := limit b pack1
    simp only [cat] at h
    omega
  · have h := limit b pack2
    simp only [cat] at h
    omega
  · have h := limit b pack3
    simp only [cat] at h
    omega

/-- Count every heavy request twice. No hypothesis on deletion phases. -/
theorem free_price (b : Sheet) (m : b.add ⊆ A) (ok : Sound b) :
    b.add.length + count b.add (fun p => p ∈ heavy) ≤ b.del.length := by
  have nd : b.add.Nodup := List.Pairwise.of_map (S:=fun x y => x ≠ y) Fold.phase
    (fun _ _ ne eq => ne (congrArg Fold.phase eq)) ok.1
  have len : b.add.length ≤ count A (fun p => p ∈ b.add) :=
    nd.length_le_of_subset (fun _ h => mem_select.mpr ⟨m h,h⟩)
  have extra : count b.add (fun p => p ∈ heavy) ≤ count heavy (fun p => p ∈ b.add) := by
    apply (select_nodup nd _).length_le_of_subset
    intro p h
    exact mem_select.mpr ⟨(mem_select.mp h).2,(mem_select.mp h).1⟩
  have h := price b ok
  unfold mark at h
  simp only [A,heavy,count_cons,count_nil] at len extra ⊢
  omega

end GuardStrips.SquareHall.Layer.Winding
