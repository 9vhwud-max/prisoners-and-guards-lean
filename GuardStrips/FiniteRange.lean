import Std

/-! A finite pigeonhole principle for sequences of bounded tables. -/
namespace GuardStrips

variable {ι : Type}

/-- Read the first entry as the least significant digit in base B. -/
private def packDigits (B : Nat) (v : ι → Nat) (xs : List ι) : Nat :=
  xs.foldr (fun i z => v i + B * z) 0

private theorem packDigits_lt (B : Nat) (v : ι → Nat) (hv : ∀ i, v i < B) (xs : List ι) :
    packDigits B v xs < B ^ xs.length := by
  induction xs with
  | nil => simp [packDigits]
  | cons i xs ih =>
    rw [List.length_cons, Nat.pow_succ']
    change v i + B * packDigits B v xs < _
    calc
      _ < B + B * packDigits B v xs := Nat.add_lt_add_right (hv i) _
      _ = B * (packDigits B v xs).succ := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ B * B ^ xs.length := Nat.mul_le_mul_left B ih

private theorem packDigits_inj (B : Nat) (v w : ι → Nat)
    (hv : ∀ i, v i < B) (hw : ∀ i, w i < B) (xs : List ι)
    (eq : packDigits B v xs = packDigits B w xs) : ∀ i ∈ xs, v i = w i := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    change v i + B * packDigits B v xs = w i + B * packDigits B w xs at eq
    have pos := Nat.zero_lt_of_lt (hv i)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · have head := congrArg (· % B) eq
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv j),
        Nat.mod_eq_of_lt (hw j)] using head
    · apply ih _ j hj
      have tail := congrArg (· / B) eq
      simpa only [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (hv i),
        Nat.div_eq_of_lt (hw i), Nat.zero_add] using tail

/-- A table with `indices.length` entries below `B` must repeat by time
`B ^ indices.length`, counting the first table as time zero. -/
theorem duplicate_of_bounded (indices : List ι) (f : Nat → ι → Nat) (B : Nat)
    (h : ∀ n i, f n i < B) :
    ∃ a b : Nat, a < b ∧ b ≤ B ^ indices.length ∧ ∀ i ∈ indices, f a i = f b i := by
  let N := B ^ indices.length
  let code := fun n => packDigits B (f n) indices
  have sub : (List.range (N+1)).map code ⊆ List.range N := by
    intro z hz
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (packDigits_lt B (f n) (h n) indices)
  apply Classical.byContradiction
  intro noRepeat
  have nd : ((List.range (N+1)).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro a b _ hb hab eq
    exact noRepeat ⟨a, b, hab, Nat.le_of_lt_succ (List.mem_range.mp hb),
      packDigits_inj B (f a) (f b) (h a) (h b) indices eq⟩
  have impossible := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at impossible
  exact Nat.not_succ_le_self N impossible

end GuardStrips
