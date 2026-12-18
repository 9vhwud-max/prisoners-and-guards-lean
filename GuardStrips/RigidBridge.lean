import GuardStrips.ExactCylinder
import GuardStrips.Period

/-!
# Connecting column masks and periodic strips

We use the list's stored order throughout. Horizontal reflection is immaterial.
All three-column tests below are interior tests horizontally and use the real
top/bottom boundaries vertically.
-/
namespace GuardStrips.Rigid

variable {h : Nat}

def decode (x : Nat → Col h) : Grid := fun i j => ((x j).val.testBit i).toNat

theorem decoded_binary (x : Nat → Col h) : Binary (decode x) := by
  intro i j
  unfold decode
  cases (x j).val.testBit i <;> decide

def encode (h : Nat) (f : Grid) (j : Nat) : Col h :=
  let bits := (List.range h).map fun i => decide (f i j = 1)
  ⟨(BitVec.ofBoolListLE bits).toNat, by
    simpa [bits] using (BitVec.ofBoolListLE bits).isLt⟩

theorem encode_bit {f : Grid} (hf : Binary f) {i : Nat} (hi : i<h) (j : Nat) :
    decode (encode h f) i j = f i j := by
  have b : (encode h f j).val.testBit i = decide (f i j = 1) := by
    change (BitVec.ofBoolListLE ((List.range h).map fun k => decide (f k j = 1))).getLsbD i = _
    rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
    simp [hi]
  rw [decode,b]
  have := hf i j
  rcases (show f i j = 0 ∨ f i j = 1 by omega) with e|e <;> simp [e]

private theorem bits (b : Col h) (xs : List Nat) :
    xs.countP b.val.testBit = (xs.map fun i => (b.val.testBit i).toNat).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.countP_cons,ih]
    cases e : b.val.testBit i <;> simp [e,Nat.add_comm]

private def pass (x : Nat → Col h) (f : Grid) (i j : Nat) : Prop :=
  let rs := rows h i
  let cs := [x (j+2), x (j+1), x j]
  let q := (cs.map fun b => rs.countP b.val.testBit).sum
  f i (j+1)=1 → q-1 ≤ rs.length*cs.length-q

theorem good_triple (hh : 2≤h) (x : Nat → Col h) (f : Grid)
    (matchBits : ∀ i j, i<h → decode x i j = f i j) (j : Nat) :
    good (some (x (j+2))) (x (j+1)) (some (x j)) = true ↔
    (f 0 (j+1)=1 → triple f 0 j + triple f 1 j ≤ 3) ∧
    (∀ i, i+2<h → f (i+1) (j+1)=1 →
        triple f i j + triple f (i+1) j + triple f (i+2) j ≤ 5) ∧
    (f (h-1) (j+1)=1 → triple f (h-2) j + triple f (h-1) j ≤ 3) := by
  have all : good (some (x (j+2))) (x (j+1)) (some (x j)) = true ↔
      ∀ i, i<h → pass x f i j := by
    simp only [good,List.all_eq_true,List.mem_range]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    unfold pass
    rw [← matchBits i _ hi, decode, Bool.toNat_eq_one]
    cases (x (j+1)).val.testBit i <;> simp
  have bit (u v : Nat) (hu : u<h) :
      ((x v).val.testBit u).toNat = f u v := matchBits u v hu
  have a : pass x f 0 j ↔ (f 0 (j+1)=1 → triple f 0 j + triple f 1 j ≤ 3) := by
    have r : rows h 0 = [0,1] := by simp [rows,show 1<h by omega]
    simp only [pass,r,bits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,bit 0 _ (by omega),bit 1 _ (by omega),triple]
    omega
  have b (i : Nat) (hi : i+2<h) : pass x f (i+1) j ↔
      (f (i+1) (j+1)=1 → triple f i j + triple f (i+1) j + triple f (i+2) j ≤ 5) := by
    have r : rows h (i+1) = [i,i+1,i+2] := by simp [rows,hi]
    simp [pass,r,bits,bit i _ (by omega),bit (i+1) _ (by omega),bit (i+2) _ hi,triple]
    omega
  have c : pass x f (h-1) j ↔
      (f (h-1) (j+1)=1 → triple f (h-2) j + triple f (h-1) j ≤ 3) := by
    have r : rows h (h-1) = [h-2,h-1] := by
      rw [rows,ite_eq_right (by omega),ite_eq_right (by omega),show h-1-1=h-2 by omega]
      rfl
    simp [pass,r,bits,bit (h-1) _ (by omega),bit (h-2) _ (by omega),triple]
    omega
  rw [all,← a, ← c]
  constructor
  · intro v
    exact ⟨v _ (by omega),fun i hi => (b i hi).mp (v _ (by omega)),v _ (by omega)⟩
  rintro ⟨p,q,t⟩ i hi
  by_cases low : i=0
  · rwa [low]
  by_cases high : i=h-1
  · rwa [high]
  have m := (b (i-1) (by omega)).mpr (q _ (by omega))
  rwa [Nat.sub_add_cancel (by omega : 1≤i)] at m

theorem cylinder_from_cols {L : Nat} (hh : 2≤h) (x : Nat → Col h)
    (px : ∀ i, x (i+L) = x i)
    (ok : ∀ j, good (some (x (j+2))) (x (j+1)) (some (x j)) = true) :
    Cylinder (decode x) h L := by
  have p (j : Nat) := (good_triple hh x (decode x) (fun _ _ _ => rfl) j).mp (ok j)
  exact ⟨decoded_binary x, fun i j => by rw [decode,decode,px],
    fun j => (p j).1,fun i j hi => (p j).2.1 i hi,fun j => (p j).2.2⟩

theorem sum_step (n : Nat) (g : Nat → Nat) : sum (n+1) g = sum n g + g n := by
  simp [sum,List.range_succ]

theorem sum_congr {n : Nat} {g f : Nat → Nat} (h : ∀ i, i<n → f i = g i) :
    sum n f = sum n g := by
  unfold sum
  apply congrArg List.sum
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem sum_add (n : Nat) (g f : Nat → Nat) :
    sum n (fun i => g i+f i) = sum n g + sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_step, sum_step n g, sum_step n f, ih]; omega

theorem board_count (n : Nat) (x : Nat → Col h) (f : Grid)
    (matchBits : ∀ i j, i<h → decode x i j = f i j) :
    total h n f = sum n (fun j => pop (x j)) := by
  induction n with
  | zero =>
    have z (n : Nat) : sum n (fun _ => 0) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sum_step,ih]
    exact z h
  | succ n ih =>
    unfold total at ih ⊢
    simp only [sum_step,sum_add,ih]
    have k : sum h (fun i => f i n) = pop (x n) := by
      rw [pop,bits]
      exact sum_congr (fun i hi => (matchBits i n hi).symm)
    rw [k]

end GuardStrips.Rigid