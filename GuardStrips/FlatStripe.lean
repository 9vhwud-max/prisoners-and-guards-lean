import GuardStrips.RigidBridge

/-!
# An unwrapped construction at every width

In each block F E F H H, take both H rows on odd columns, except that
the second H row omits the last column. In particular the two clipped
H rows together contain exactly w-1 prisoners. The two end columns
below are checked at their true degrees, not by adding guard columns.
-/

namespace GuardStrips.Rigid

variable {w i j k h : Nat}

def flatStripe (w i j : Nat) :=
  if i%5 = 4 ∧ j+1 = w then 0 else stripe 2 i j

private theorem thin (w i j : Nat) : flatStripe w i j ≤ stripe 2 i j := by
  unfold flatStripe
  split <;> omega

theorem flat_binary (w : Nat) : Binary (flatStripe w) :=
  fun i j => Nat.le_trans (thin w i j) (stripe_binary 2 i j)

private theorem interior (q w j : Nat) :
    let x := encode (5*q+3) (flatStripe w)
    good (some (x (j+2))) (x (j+1)) (some (x j)) = true := by
  let c := stripe_cylinder q 2
  have occ (i : Nat) (b : flatStripe w i (j+1) = 1) : stripe 2 i (j+1) = 1 := by
    have := thin w i (j+1)
    have := c.bin i (j+1)
    omega
  have le (i : Nat) : triple (flatStripe w) i j ≤ triple (stripe 2) i j :=
    Nat.add_le_add (Nat.add_le_add (thin ..) (thin ..)) (thin ..)
  apply (good_triple (by omega : 2 ≤ 5*q+3) _ (flatStripe w)
    (fun i t hi => encode_bit (flat_binary w) hi t) j).mpr
  exact ⟨fun e => Nat.le_trans (Nat.add_le_add (le _) (le _)) (c.top j (occ _ e)),
    fun i hi e => Nat.le_trans (Nat.add_le_add (Nat.add_le_add (le _) (le _)) (le _))
      (c.body i j hi (occ _ e)),
    fun e => Nat.le_trans (Nat.add_le_add (le _) (le _)) (c.bottom j (occ _ e))⟩

private def Ends (w j k : Nat) := (j=0 ∧ k=1) ∨ (j+1=w ∧ k+1=j)
private def pair (w j k i : Nat) := flatStripe w i j + flatStripe w i k

private theorem end_info (adj : Ends w j k) (i : Nat) :
    (pair w j k i ≤ (if i%5=0 ∨ i%5=2 then 2 else if i%5=1 then 0 else 1)) ∧
    (flatStripe w i j = 1 → i%5=0 ∨ i%5=2 ∨ (i%5=3 ∧ pair w j k (i+1)=0)) := by
  have par : j%2+k%2 = 1 := by unfold Ends at adj; omega
  constructor
  · have goal : stripe 2 i j + stripe 2 i k ≤
        (if i%5=0 ∨ i%5=2 then 2 else if i%5=1 then 0 else 1) := by
      unfold stripe alternate
      simp only [Nat.mod_mod]
      split <;> first | omega | split <;> omega
    exact Nat.le_trans (Nat.add_le_add (thin ..) (thin ..)) goal
  · intro e
    unfold Ends at adj
    simp only [flatStripe,stripe,alternate,Nat.mod_mod] at e
    split at e
    · omega
    split at e
    · omega
    split at e
    · omega
    refine Or.inr (Or.inr ⟨by omega,?_⟩)
    simp [pair,flatStripe,stripe,alternate,show (i+1)%5=4 by omega,
      show j+1=w by omega, show k%2=0 by omega]

private theorem end_bound (q : Nat) (adj : Ends w j k) (hi : i < 5*q+3)
    (occ : flatStripe w i j = 1) :
    let rs := rows (5*q+3) i
    let n := (rs.map (pair w j k)).sum
    n-1 ≤ rs.length*2-n := by
  have a := (end_info adj (i-1)).1
  have b := (end_info adj i).1
  have c := (end_info adj (i+1)).1
  have d := (end_info adj i).2 occ
  by_cases low : i=0
  · subst i
    simp [rows,show 1<5*q+3 by omega] at b c ⊢
    omega
  by_cases high : i+1=5*q+3
  · simp [rows,low,high,show (i-1)%5=1 by omega,show i%5=2 by omega] at a b ⊢
    omega
  simp [rows,low,show i+1<5*q+3 by omega]
  rcases d with d | d | ⟨d,_⟩ <;>
    simp [d,show (i-1)%5=(i%5+4)%5 by omega,
      show (i+1)%5=(i%5+1)%5 by omega] at a b c <;> omega

private theorem end_good (q : Nat) (adj : Ends w j k) :
    let x := encode (5*q+3) (flatStripe w)
    good (some (x k)) (x j) none = true ∧ good none (x j) (some (x k)) = true := by
  let n := 5*q+3
  let x := encode n (flatStripe w)
  have count (r : List Nat) (hr : ∀ i ∈ r, i<n) :
      r.countP (x j).val.testBit + r.countP (x k).val.testBit =
      (r.map (pair w j k)).sum := by
    induction r with
    | nil => rfl
    | cons i r ih =>
      have hi := hr i (by simp)
      have e (a : Nat) : ((x a).val.testBit i).toNat = flatStripe w i a :=
        encode_bit (flat_binary w) hi a
      specialize ih (fun t ht => hr t (by simp [ht]))
      simp only [List.countP_cons,List.map_cons,List.sum_cons,pair] at ih ⊢
      have ej := e j
      have ek := e k
      cases p : (x j).val.testBit i <;> cases s : (x k).val.testBit i <;>
        simp [p,s] at ej ek ⊢ <;> omega
  have rule (i : Nat) (hi : i<n) (bit : (x j).val.testBit i = true) :
      let r := rows n i
      let u := r.countP (x j).val.testBit
      let v := r.countP (x k).val.testBit
      u+v-1 ≤ r.length*2-(u+v) := by
    have o : flatStripe w i j = 1 := by
      have b : ((x j).val.testBit i).toNat = flatStripe w i j := encode_bit (flat_binary w) hi j
      simpa [bit] using b.symm
    have le : ∀ t ∈ rows n i, t<n := by
      intro t ht
      unfold rows at ht
      split at ht <;> split at ht <;> simp at ht <;> omega
    dsimp only
    rw [count _ le]
    exact end_bound q adj hi o
  change good (some (x k)) (x j) none = true ∧ good none (x j) (some (x k)) = true
  constructor <;> unfold good <;> rw [List.all_eq_true] <;> intro i hi <;>
    cases e : (x j).val.testBit i <;> simp <;>
    have a := rule i (List.mem_range.mp hi) e <;> dsimp only at a <;> omega

private theorem tail_valid (q j m : Nat) (e : j+m+2=w) :
    let x := encode (5*q+3) (flatStripe w)
    checkFrom (some (x j)) ((List.range' (j+1) (m+1)).map x) := by
  dsimp only
  induction m generalizing j with
  | zero =>
    simp only [List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,checkFrom,
      List.head?_nil,and_true]
    exact (end_good q (show Ends w (j+1) j from Or.inr ⟨by omega,rfl⟩)).2
  | succ m ih =>
    rw [List.range'_succ,List.map_cons,checkFrom]
    refine ⟨?_,ih (j+1) (by omega)⟩
    rw [List.range'_succ,List.map_cons,List.head?_cons]
    exact interior q w j

private theorem valid_flat (q : Nat) (hw : 2 ≤ w) :
    GuardStrips.Valid w ((List.range w).map (encode (5*q+3) (flatStripe w))) := by
  refine ⟨by simp,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [Nat.add_comm 2 m,List.range_eq_range',List.range'_succ,List.map_cons,checkFrom]
  refine ⟨?_,tail_valid q 0 m (by omega)⟩
  rw [List.range'_succ,List.map_cons,List.head?_cons]
  exact (end_good q (show Ends (m+2) 0 1 from Or.inl ⟨rfl,rfl⟩)).1

private theorem row_cut (w i : Nat) (hw : 2≤w) :
    sum w (flatStripe w i) + (if i%5=4 then (w-1)%2 else 0) = sum w (stripe w i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [Nat.add_comm 2 m,sum_step,sum_step (m+1) (stripe (m+2) i)]
  have prefix_eq : sum (m+1) (flatStripe (m+2) i) = sum (m+1) (stripe (m+2) i) := by
    apply sum_congr
    intro j hj
    simp [flatStripe,show j≠m+1 by omega,stripe,alternate,Nat.mod_eq_of_lt
      (show j<m+2 by omega)]
  rw [prefix_eq]
  by_cases e : i%5=4
  · simp [flatStripe,e,stripe,alternate,Nat.mod_eq_of_lt (show m+1<m+2 by omega)]
  · simp [flatStripe,e,stripe,alternate,Nat.mod_eq_of_lt (show m+1<m+2 by omega)]

theorem flat_count (q : Nat) (hw : 2 ≤ w) :
    total (5*q+3) w (flatStripe w) + q = (3*q+2)*w := by
  have e : total (5*q+3) w (flatStripe w) + q*((w-1)%2) =
      total (5*q+3) w (stripe w) := by
    unfold total
    induction q with
    | zero =>
      rw [show 5*0+3=0+1+1+1 by rfl]
      simp only [sum_step,← row_cut w _ hw]
      simp [sum]
    | succ q ih =>
      rw [show 5*(q+1)+3=(5*q+3)+1+1+1+1+1 by omega]
      simp only [sum_step,← row_cut w _ hw,show (5*q+3)%5=3 by omega,
        show (5*q+3+1)%5=4 by omega,show (5*q+3+1+1)%5=0 by omega,
        show (5*q+3+1+1+1)%5=1 by omega,show (5*q+3+1+1+1+1)%5=2 by omega,
        Nat.succ_mul q ((w-1)%2)]
      simp only [sum_step,← row_cut w _ hw] at ih
      simp at ih ⊢
      omega
  have c := stripe_count q w
  rw [← e, Nat.add_assoc, ← Nat.mul_add, show (w-1)%2+w%2=1 by omega, Nat.mul_one] at c
  exact c

/-- A legal finite board with the stated score, for each width, including two. -/
theorem flat_witness (q w : Nat) (hw : 2 ≤ w) :
    ∃ x : Board (5*q+3), GuardStrips.Valid w x ∧ score x + q = (3*q+2)*w := by
  let x := encode (5*q+3) (flatStripe w)
  have score_eq (l : List Nat) : score (l.map x) = (l.map (fun i => pop (x i))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [score,ih]
  refine ⟨(List.range w).map x,valid_flat q hw,?_⟩
  rw [score_eq,← flat_count q hw,
    board_count w x (flatStripe w) (fun i j hi => encode_bit (flat_binary w) hi j)]
  rfl

theorem flat_lower (q : Nat) {s : Nat} {u : Bool} (hw : 2 ≤ w)
    (opt : Result (5*q+3) w s u) : (3*q+2)*w ≤ s+q := by
  obtain ⟨x,ok,e⟩ := flat_witness q w hw
  rw [← e]
  exact Nat.add_le_add_right (opt.1 x ok) q

end GuardStrips.Rigid
