import GuardStrips.WiderCube

/-!
Geometric symmetry orbits without assuming a general orbit-counting
theorem. Consecutive changes of a word forget the starting letter,
and reversing the word reverses the change list. To quotient reversal,
peel equal end bits and keep only the orientation 0 ... 1 for unequal
end bits. This gives both an exact count and an explicit catalogue.
-/
namespace GuardStrips.Cube

def mirrorBit (m : Col 6) : Col 6 :=
  ⟨((List.range 6).map fun i => (m.val.testBit i).toNat * 2^(5-i)).sum % 64,
    Nat.mod_lt _ (by decide)⟩

theorem mirrorBit_spec (m : Col 6) (i : Fin 6) :
    (mirrorBit m).val.testBit i.val = m.val.testBit (5-i.val) := by
  revert m i
  decide +kernel

def mirror (x : Board 6) : Board 6 := x.map mirrorBit

def flip (w : Word) : Word := w.map (!·)

theorem encode_mirror (w : Word) : mirror (encode w) = encode (flip w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have m : mirrorBit (middle a) = middle (!a) := by cases a <;> decide
    simp only [mirror,encode,Exact.block,flip,List.map_cons,m,show mirrorBit 45 = 45 by decide] at *
    rw [ih]

theorem encode_append (v w : Word) : encode (v ++ w) = encode v ++ encode w := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [encode,Exact.block,ih]

theorem encode_reverse (v : Word) : (encode v).reverse = encode v.reverse := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [encode,Exact.block,encode_append,ih]

def trans : Word → Word
  | [] => []
  | [_] => []
  | a :: b :: w => (a ^^ b) :: trans (b :: w)

theorem trans_pair (a b : Bool) (v : Word) : trans (a :: b :: v) = (a ^^ b) :: trans (b :: v) := rfl

def expand (a : Bool) : Word → Word
  | [] => [a]
  | b :: w => a :: expand (a ^^ b) w

theorem trans_length (v : Word) : (trans v).length = v.length - 1 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases v with
    | nil => rfl
    | cons b w => rw [trans,List.length_cons,ih]; simp

theorem expand_length (b : Bool) (v : Word) : (expand b v).length = v.length + 1 := by
  induction v generalizing b with
  | nil => rfl
  | cons a v ih => simp [expand,ih]

theorem expand_head (b : Bool) (v : Word) : ∃ w, expand b v = b :: w := by
  cases v <;> exact ⟨_,rfl⟩

theorem trans_expand (a : Bool) (v : Word) : trans (expand a v) = v := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih =>
    obtain ⟨w,hw⟩ := expand_head (a ^^ b) v
    rw [expand,hw,trans,← hw, ih, show (a ^^ (a ^^ b)) = b by cases a <;> cases b <;> decide]

theorem expand_trans (a : Bool) (v : Word) : expand a (trans (a :: v)) = a :: v := by
  induction v generalizing a with
  | nil => rfl
  | cons b v ih =>
    rw [trans,expand,show (a ^^ (a ^^ b)) = b by cases a <;> cases b <;> decide,ih]

theorem trans_flip (v : Word) : trans (flip v) = trans v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      change trans ((!a) :: (!b) :: flip v) = _
      rw [trans,trans_pair a b v,show ((!a) ^^ (!b)) = (a ^^ b) by cases a <;> cases b <;> decide]
      exact congrArg _ ih

theorem trans_snoc (v : Word) (a b : Bool) :
    trans (v ++ [a] ++ [b]) = trans (v ++ [a]) ++ [a ^^ b] := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    cases v with
    | nil => rfl
    | cons d v =>
      simp only [List.cons_append] at *
      rw [trans, trans_pair c d (v ++ [a]), ih]
      rfl

theorem trans_reverse (v : Word) : trans v.reverse = (trans v).reverse := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [List.reverse_cons,List.reverse_cons,trans_snoc,
          ← List.reverse_cons,ih,trans_pair a b v,List.reverse_cons,
          show (a ^^ b) = (b ^^ a) by cases a <;> cases b <;> decide]

theorem trans_same {v w : Word} (len : v.length = w.length) :
    trans w = trans v ↔ w = v ∨ w = flip v := by
  constructor
  · intro eq
    cases v with
    | nil => cases w <;> simp_all
    | cons a v =>
      cases w with
      | nil => simp at len
      | cons b w =>
        by_cases h : a = b
        · subst b
          left
          rw [← expand_trans a w,eq,expand_trans]
        · have ne : b = !a := by cases a <;> cases b <;> first | rfl | contradiction
          subst b
          right
          rw [← expand_trans (!a) w,eq,← trans_flip (a :: v)]
          exact expand_trans (!a) (flip v)
  · rintro (rfl | rfl)
    · rfl
    · exact trans_flip _

/-- The four geometric symmetries of a nonsquare rectangle. -/
def orbit (x y : Board 6) : Prop :=
  y = x ∨ y = mirror x ∨ y = x.reverse ∨ y = mirror x.reverse

def unoriented (x y : Word) : Prop := y = x ∨ y = x.reverse

theorem orbit_iff {v w : Word} (len : v.length = w.length) :
    orbit (encode v) (encode w) ↔ unoriented (trans v) (trans w) := by
  have inj (u z : Word) : encode u = encode z ↔ u = z := ⟨encode_inj,congrArg encode⟩
  unfold orbit unoriented
  rw [encode_mirror,encode_reverse,encode_mirror,← trans_reverse,trans_same len,
      trans_same (show v.reverse.length = w.length by simp [len])]
  simp only [inj,or_assoc]


/-- One representative of each reversal class: strip equal end bits;
when unequal take the orientation 0 ... 1. -/
def wrap (a b : Bool) (w : Word) := a :: (w ++ [b])

def words : Nat → List Word
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem words_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem words_iff (w : Word) (k : Nat) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      cases a <;> simp [words,ih]

theorem words_nodup (k : Nat) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,List.nodup_append]
    refine ⟨inj_nodup (by simp) ih, inj_nodup (by simp) ih, ?_⟩
    simp

def reps : Nat → List Word
  | 0 => [[]]
  | 1 => [[false],[true]]
  | k+2 =>
    (reps k).map (wrap false false) ++
    ((reps k).map (wrap true true) ++ (words k).map (wrap false true))

theorem reps_step (k : Nat) :
    (reps (k+2)).length = 2 * (reps k).length + 2^k := by
  simp [reps,words_length,Nat.two_mul,Nat.add_assoc]

theorem reps_count (k : Nat) : (reps (k+2)).length = 2^(k+1) + 2^((k+1)/2) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | j+2 =>
      rw [reps_step,ih j (by omega),show (j+2+1)/2 = (j+1)/2+1 by omega,
          Nat.pow_succ 2 (j+2),Nat.pow_succ 2 (j+1),Nat.pow_succ 2 ((j+1)/2)]
      omega

theorem wrap_eq {a b c d : Bool} {w v : Word} :
    wrap a b w = wrap c d v ↔ a = c ∧ b = d ∧ w = v := by
  simp only [wrap,List.cons.injEq,← List.concat_eq_append,List.concat_inj]
  grind

theorem wrap_rev (a b : Bool) (v : Word) :
    (wrap a b v).reverse = wrap b a v.reverse := by simp [wrap]

theorem reps_nodup (k : Nat) : (reps k).Nodup := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | j+2 =>
      have nd := ih j (by omega)
      rw [reps,List.nodup_append,List.nodup_append]
      refine ⟨inj_nodup (by simp [wrap_eq]) nd, ⟨inj_nodup (by simp [wrap_eq]) nd,
        inj_nodup (by simp [wrap_eq]) (words_nodup j), ?_⟩, ?_⟩
      · simp [wrap_eq]
      · simp
        rintro a _ _ (⟨v,_,rfl⟩ | ⟨v,_,rfl⟩) <;> simp [wrap_eq]

theorem reps_iff {k : Nat} {a b : Bool} {v : Word} :
    wrap a b v ∈ reps (k+2) ↔
    ((a = b ∧ v ∈ reps k) ∨ (a = false ∧ b = true ∧ v.length = k)) := by
  cases a <;> cases b <;> simp [reps,wrap_eq,words_iff]

theorem reps_length {k : Nat} {v : Word} (h : v ∈ reps k) : v.length = k := by
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    match k with
    | 0 => simp [reps] at h; simp [h]
    | 1 => simp [reps] at h; rcases h with rfl | rfl <;> rfl
    | j+2 =>
      simp only [reps,List.mem_append,List.mem_map] at h
      rcases h with (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · simp [wrap,ih j (by omega) ht]
      · simp [wrap,ih j (by omega) ht]
      · simp [wrap,(words_iff _ _).mp ht]

theorem peel {k : Nat} {v : Word} (h : v.length = k+2) :
    ∃ a b w, v = wrap a b w ∧ w.length = k := by
  cases v with
  | nil => simp at h
  | cons a v =>
    rcases List.eq_nil_or_concat v with e | ⟨w,b,rfl⟩
    · simp [e] at h
    · refine ⟨a,b,w,by simp [wrap],?_⟩
      simpa using h

theorem reps_cover {k : Nat} {v : Word} (h : v.length = k) :
    v ∈ reps k ∨ v.reverse ∈ reps k := by
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    match k with
    | 0 => simp [List.length_eq_zero_iff.mp h, reps]
    | 1 =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp h
      cases b <;> simp [reps]
    | j+2 =>
      obtain ⟨a,b,w,rfl,hw⟩ := peel h
      have p := ih j (by omega) hw
      cases a <;> cases b <;> simp [wrap_rev,reps_iff,hw,p]

theorem reps_normal {k : Nat} {v : Word}
    (h : v ∈ reps k) (e : v.reverse ∈ reps k) : v.reverse = v := by
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    match k with
    | 0 => simp [List.length_eq_zero_iff.mp (reps_length h)]
    | 1 =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (reps_length h)
      rfl
    | j+2 =>
      obtain ⟨a,b,w,rfl,hw⟩ := peel (reps_length h)
      rw [wrap_rev] at e ⊢
      rw [reps_iff] at h e
      rcases h with (⟨rfl,p⟩|⟨rfl,rfl,_⟩)
      · have q : w.reverse ∈ reps j := by grind
        rw [ih j (by omega) p q]
      · simp at e

def liftWord (v : Word) : Board 6 := encode (expand false v)

def catalogue (k : Nat) : List (Board 6) := (reps (k-1)).map liftWord

theorem liftWord_inj {v w : Word} (h : liftWord v = liftWord w) : v = w := by
  have e := congrArg trans (encode_inj h)
  simpa [trans_expand] using e

/-- Counting up to all four isometries. The catalogue has no duplicates;
it consists of optima, covers every optimum, and two catalogue members
in the same orbit coincide. -/
theorem orbit_count (k : Nat) (hk : 3 ≤ k) :
    (catalogue k).length = 2^(k-2) + 2^(k/2-1) ∧
    (catalogue k).Nodup ∧
    (∀ x ∈ catalogue k, optimal k x) ∧
    (∀ x, optimal k x → ∃ y ∈ catalogue k, orbit x y) ∧
    (∀ x ∈ catalogue k, ∀ y ∈ catalogue k, orbit x y → x = y) := by
  have len {v : Word} (hv : v ∈ reps (k-1)) :
      (expand false v).length = k := by rw [expand_length,reps_length hv]; omega
  refine ⟨?_,inj_nodup liftWord_inj (reps_nodup _),?_,?_,?_⟩
  · rw [catalogue,List.length_map,show k-1 = k-3+2 by omega,reps_count]
    rw [show (k-3+1)/2 = k/2-1 by omega,show k-3+1 = k-2 by omega]
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact (optimal_iff hk _).mpr ⟨_,len hv,rfl⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := (optimal_iff hk x).mp hx
    have hc : (trans v).length = k-1 := by simp [trans_length,hv]
    rcases reps_cover hc with hp|hp
    · exact ⟨_,List.mem_map.mpr ⟨_,hp,rfl⟩,(orbit_iff (hv.trans (len hp).symm)).mpr
        (.inl (trans_expand _ _))⟩
    · exact ⟨_,List.mem_map.mpr ⟨_,hp,rfl⟩,(orbit_iff (hv.trans (len hp).symm)).mpr
        (.inr (trans_expand _ _))⟩
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    unfold liftWord
    rw [orbit_iff ((len hv).trans (len hw).symm),trans_expand,trans_expand]
    rintro (rfl | rfl)
    · rfl
    · rw [reps_normal hv hw]

end GuardStrips.Cube
