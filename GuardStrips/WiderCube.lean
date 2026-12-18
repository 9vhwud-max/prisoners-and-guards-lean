import GuardStrips.Blocks

/-!
Six-row optima as a cube. This is a reconfiguration problem (a move
preserves population), not the original two-player game. Hamming distance
one amounts to moving a single prisoner one step vertically, from row
three to row four or back. The last theorem reduces a balanced cycle of
boards to the classical middle-levels theorem, supplied as a hypothesis.
-/

namespace GuardStrips.Cube
open Exact
abbrev Word := List Bool

def middle (a : Bool) : Col 6 := if a then 41 else 37

def encode : Word → Board 6
  | [] => []
  | a :: w => block (middle a) (encode w)

theorem encode_inj {v w : Word} (h : encode v = encode w) : v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all [encode,block]
  | cons a v ih =>
    cases w with
    | nil => simp [encode,block] at h
    | cons b w =>
      simp only [encode,block,List.cons.injEq,true_and] at h
      have ab : a = b := by
        have := h.1
        cases a <;> cases b <;> first | rfl | contradiction
      rw [ab, ih h.2]

theorem family_iff (k : Nat) (x : Board 6) :
    x ∈ family k ↔ ∃ w : Word, w.length = k ∧ encode w = x := by
  induction k generalizing x with
  | zero =>
    simp [family,encode,eq_comm]
  | succ k ih =>
    rw [family,List.mem_append]
    constructor
    · rintro (l | r)
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp l
        obtain ⟨w,hw,rfl⟩ := (ih y).mp hy
        exact ⟨false :: w, by simp [hw], rfl⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
        obtain ⟨w,hw,rfl⟩ := (ih y).mp hy
        exact ⟨true :: w, by simp [hw], rfl⟩
    · rintro ⟨w,hw,rfl⟩
      cases w with
      | nil => simp at hw
      | cons b w =>
        have he := (ih (encode w)).mpr ⟨w,Nat.succ.inj hw,rfl⟩
        cases b
        · exact .inl (List.mem_map.mpr ⟨_,he,rfl⟩)
        · exact .inr (List.mem_map.mpr ⟨_,he,rfl⟩)

def optimal (k : Nat) (x : Board 6) : Prop :=
  Valid (3*k) x ∧ score x = 11*k

theorem optimal_iff {k : Nat} (hk : 3 ≤ k) (x : Board 6) :
    optimal k x ↔ ∃ w : Word, w.length = k ∧ encode w = x :=
  (classification k hk x).trans (family_iff k x)

def hamming : Word → Word → Nat
  | a :: v, b :: w => (if a = b then 0 else 1) + hamming v w
  | _, _ => 0

def changes (a b : Col 6) : Nat :=
  (List.range 6).countP fun i => a.val.testBit i != b.val.testBit i

def cells : Board 6 → Board 6 → Nat
  | a :: v, b :: w => changes a b + cells v w
  | _, _ => 0

theorem cell_distance (v w : Word) :
    cells (encode v) (encode w) = 2 * hamming v w := by
  induction v generalizing w with
  | nil => cases w <;> rfl
  | cons a v ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have e : changes (middle a) (middle b) = if a = b then 0 else 2 := by
        cases a <;> cases b <;> decide
      simp only [encode,block,cells,hamming,ih,e,show changes 45 45 = 0 by decide]
      split <;> omega

/-- The two boards have the same columns except for one in which bit 2
changes to bit 3 or vice versa. 37 = 1+4+32 and 41 = 1+8+32. -/
def vertical (x y : Board 6) : Prop :=
  ∃ (p s : Board 6) (a b : Bool), a ≠ b ∧
    x = p ++ middle a :: s ∧ y = p ++ middle b :: s

theorem vertical_cells {x y : Board 6} (e : vertical x y) : cells x y = 2 := by
  obtain ⟨p,s,a,b,ne,rfl,rfl⟩ := e
  have same (c : Col 6) : changes c c = 0 := by simp [changes]
  have rest : cells s s = 0 := by
    induction s with
    | nil => rfl
    | cons c s ih => simp [cells,same,ih]
  have flip : changes (middle a) (middle b) = 2 := by
    cases a <;> cases b <;> first | contradiction | decide
  induction p with
  | nil => simp [cells,rest,flip]
  | cons c p ih => simp [cells,same,ih]

theorem hamming_zero {v w : Word} (hlen : v.length = w.length) (e : hamming v w = 0) :
    v = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons a v ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      rw [hamming] at e
      split at e
      · rename_i eq
        rw [eq, ih (Nat.succ.inj hlen) (by omega)]
      · omega

theorem cube_edge {v w : Word} (hlen : v.length = w.length) :
    vertical (encode v) (encode w) ↔ hamming v w = 1 := by
  constructor
  · intro e
    have p := vertical_cells e
    rw [cell_distance] at p
    omega
  · intro e
    induction v generalizing w with
    | nil => simp [hamming] at e
    | cons a v ih =>
      cases w with
      | nil => simp at hlen
      | cons b w =>
        rw [hamming] at e
        split at e
        · rename_i eq
          obtain ⟨p,s,c,d,hne,hv,hw⟩ := ih (Nat.succ.inj hlen) (by omega)
          exact ⟨45 :: middle a :: 45 :: p, s, c, d, hne,
            by simp [encode,block,hv], by simp [encode,block,hw,eq]⟩
        · rename_i ne
          have t := hamming_zero (v := v) (w := w) (Nat.succ.inj hlen) (by omega)
          subst w
          exact ⟨[45],45 :: encode v,a,b,ne,rfl,rfl⟩

/-- Every single relocation between optima really is a central vertical move:
two changed cells are necessary and sufficient. -/
theorem relocation {k : Nat} (hk : 3 ≤ k) {x y : Board 6}
    (ox : optimal k x) (oy : optimal k y) :
    cells x y = 2 ↔ vertical x y := by
  obtain ⟨v,hv,rfl⟩ := (optimal_iff hk x).mp ox
  obtain ⟨w,hw,rfl⟩ := (optimal_iff hk y).mp oy
  rw [cell_distance, cube_edge (hv.trans hw.symm)]
  omega

def row (i : Nat) (x : Board 6) : Nat :=
  x.countP fun a => a.val.testBit i

def weight (w : Word) := w.countP id

theorem central_counts (w : Word) :
    row 2 (encode w) + weight w = 3*w.length ∧
    row 3 (encode w) = 2*w.length + weight w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    unfold row weight at *
    cases b <;> simp [encode,block,middle,
      show (45 : Col 6).val.testBit 2 = true by decide,
      show (45 : Col 6).val.testBit 3 = true by decide,
      show (37 : Col 6).val.testBit 2 = true by decide,
      show (37 : Col 6).val.testBit 3 = false by decide,
      show (41 : Col 6).val.testBit 2 = false by decide,
      show (41 : Col 6).val.testBit 3 = true by decide] <;> omega

def balanced (x : Board 6) : Prop :=
  row 2 x = row 3 x + 1 ∨ row 3 x = row 2 x + 1

def level (r : Nat) (w : Word) : Prop :=
  w.length = 2*r+1 ∧ (weight w = r ∨ weight w = r+1)

theorem balance_iff {r : Nat} {w : Word} (e : w.length = 2*r+1) :
    balanced (encode w) ↔ level r w := by
  have p := central_counts w
  unfold balanced level
  omega

def tour {α : Type} (P : α → Prop) (E : α → α → Prop) : Prop :=
  ∃ l : List α, l ≠ [] ∧ l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧
    ∀ i, i < l.length →
      ∃ x y, l[i]? = some x ∧ l[(i+1)%l.length]? = some y ∧ E x y

theorem inj_nodup {α β : Type} {f : α → β} {l : List α}
    (inj : ∀ {x y}, f x = f y → x = y) (nd : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (nd.imp fun e he => e (inj he))

/-- Reduction only: the existence of a middle-levels cycle is the external
theorem of Mütze, not an axiom asserted or proved by this file. -/
theorem middle_levels {r : Nat} (hr : 1 ≤ r)
    (cycle : tour (level r) (fun u v => hamming u v = 1)) :
    tour (fun x => optimal (2*r+1) x ∧ balanced x) vertical := by
  obtain ⟨l,ne,nd,mem,step⟩ := cycle
  refine ⟨l.map encode, by simpa using ne, inj_nodup encode_inj nd, ?_, ?_⟩
  · intro x
    simp only [List.mem_map,optimal_iff (k := 2*r+1) (by omega)]
    constructor
    · rintro ⟨w,hw,rfl⟩
      have e := (mem w).mp hw
      exact ⟨⟨w,e.1,rfl⟩,(balance_iff e.1).mpr e⟩
    · rintro ⟨⟨w,hw,rfl⟩,ok⟩
      exact ⟨w,(mem w).mpr ((balance_iff hw).mp ok),rfl⟩
  · simp only [List.length_map,List.getElem?_map]
    intro i hi
    obtain ⟨x,y,hx,hy,e⟩ := step i hi
    have px := (mem x).mp (List.mem_of_getElem? hx)
    have py := (mem y).mp (List.mem_of_getElem? hy)
    exact ⟨encode x,encode y,by simp [hx],by simp [hy],
      (cube_edge (px.1.trans py.1.symm)).mpr e⟩

end GuardStrips.Cube
