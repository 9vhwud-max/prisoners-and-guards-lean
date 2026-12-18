import GuardStrips.Sharp
import GuardStrips.Results

/-!
# Checkerboards are terminal but not maximum

We use the ordinary (non-wrapping) rectangular game, forgetting the
players' colours. Both insertion and removal followed by two insertions
are checked. The witness for non-optimality uses alternating full rows
and, for even height, a single exchange at the top left.
-/

namespace GuardStrips.Terminal

open Rings

set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Point := Nat × Nat

def inside (w h : Nat) (p : Point) := p.1 < w ∧ p.2 < h

def near (x y : Nat) := x ≤ y+1 ∧ y ≤ x+1

instance (x y : Nat) : Decidable (near x y) := by unfold near; infer_instance

def close (p q : Point) := near p.1 q.1 ∧ near p.2 q.2

instance (p q : Point) : Decidable (close p q) := by unfold close; infer_instance

private def sum (l : List Nat) (f : Nat → Nat) := (l.map f).sum

/-- Closed window count, including the occupied centre if present. -/
def box (w h : Nat) (f : Field) (p : Point) :=
  sum (rows h p.2) fun j => sum (rows w p.1) fun i => f i j

def bound (w h : Nat) (p : Point) := (span w p.1 * span h p.2 + 1) / 2

def ValidField (w h : Nat) (f : Field) : Prop :=
  ∀ p, inside w h p → f p.1 p.2 = 0 ∨
    (f p.1 p.2 = 1 ∧ box w h f p ≤ bound w h p)

def population (w h : Nat) (f : Field) :=
  sum (List.range h) fun j => sum (List.range w) fun i => f i j

theorem square_model (n : Nat) (f : Field) :
    ValidField n n f ↔ Rings.legal n f := by
  have aux (x y : Nat) (hx : x < n) (hy : y < n) :
      box n n f (x,y) = around (window f n x y) + f x y :=
    square_window hx hy
  constructor
  · intro ok x y hx hy
    rcases ok (x,y) ⟨hx,hy⟩ with z | ⟨one,b⟩
    · exact Or.inl z
    refine Or.inr ⟨one,?_⟩
    rw [aux _ _ hx hy, one] at b
    unfold bound at b
    simp only at b
    omega
  · rintro ok ⟨x,y⟩ ⟨hx,hy⟩
    rcases ok x y hx hy with z | ⟨one,b⟩
    · exact Or.inl z
    refine Or.inr ⟨one,?_⟩
    rw [aux _ _ hx hy, one]
    have pos : 0 < span n x * span n y := Nat.mul_pos (by unfold span; omega) (by unfold span; omega)
    unfold bound
    simp only
    omega

def delta (p : Point) (x y : Nat) := if (x,y) = p then 1 else 0

def ruleI (w h : Nat) (f : Field) : Prop :=
  ∃ (u : Point) (g : Field), inside w h u ∧ f u.1 u.2 = 0 ∧ ValidField w h g ∧
    ∀ p, inside w h p → g p.1 p.2 = f p.1 p.2 + delta u p.1 p.2

/-- Remove r, add two distinct prisoners. We even allow adding r back
as one of the two insertions. Legality is required of the result. -/
def ruleII (w h : Nat) (f : Field) : Prop :=
  ∃ (r u v : Point) (g : Field), inside w h r ∧ inside w h u ∧ inside w h v ∧
    f r.1 r.2 = 1 ∧ u ≠ v ∧ ValidField w h g ∧
    ∀ p, inside w h p →
      g p.1 p.2 + delta r p.1 p.2 = f p.1 p.2 + delta u p.1 p.2 + delta v p.1 p.2

def checker (c x y : Nat) := (x+y+c)%2

variable {w h c : Nat} {f g : Field} {p q u r v : Point}

private theorem sum_add (l : List Nat) (u v : Nat → Nat) :
    sum l (fun i => u i + v i) = sum l u + sum l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have cons (g : Nat → Nat) : sum (i::l) g = g i + sum l g := rfl
    rw [cons, ih, cons, cons]
    omega

private theorem cols_small {n i : Nat} (hi : i < n) : ∀ j ∈ rows n i, j < n := by
  intro j hj
  unfold rows at hj
  split at hj <;> split at hj <;> simp at hj <;> omega

private theorem box_ext (hp : inside w h p)
    (e : ∀ t, inside w h t → f t.1 t.2 = g t.1 t.2) :
    box w h f p = box w h g p := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun i hi => e (i,j) ⟨cols_small hp.1 i hi, cols_small hp.2 j hj⟩

private theorem box_add (w h : Nat) (f g : Field) (p : Point) :
    box w h (fun x y => f x y + g x y) p = box w h f p + box w h g p := by
  simp only [box, sum_add]

private theorem sum_point {i j n : Nat} (hi : i < n) (hj : j < n) (m : Nat) :
    sum (rows n i) (fun k => if k = j then m else 0) =
    if near i j then m else 0 := by
  unfold rows sum near
  split <;> split <;> simp only [List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    repeat' first | omega | split

private theorem box_point (hp : inside w h p) (hq : inside w h q) :
    box w h (delta q) p = if close p q then 1 else 0 := by
  have eq (j : Nat) : sum (rows w p.1) (fun i => delta q i j) =
      if j = q.2 then (if near p.1 q.1 then 1 else 0) else 0 := by
    have d (i : Nat) : delta q i j = if i = q.1 then (if j = q.2 then 1 else 0) else 0 := by
      rcases q with ⟨a,b⟩
      by_cases e : i = a <;> simp [delta,e]
    simp only [d]
    rw [sum_point hp.1 hq.1]
    split <;> split <;> rfl
  simp only [box, eq]
  rw [sum_point hp.2 hq.2]
  by_cases e : near p.2 q.2 <;> simp [close,e]

private theorem sizes {n i : Nat} (big : 4 ≤ n) (hi : i < n) :
    span n i = 2 ∨ span n i = 3 := by
  unfold span
  split <;> split <;> omega

private theorem checker_row {x n : Nat} (_hx : x < n) (y c : Nat) :
    sum (rows n x) (fun i => checker c i y) =
      if checker c x y = 1 then 1 else span n x - 1 := by
  unfold rows sum span checker
  split <;> split <;> simp <;> repeat' first | omega | split

private theorem checker_box (hp : inside w h p) (c : Nat) :
    box w h (checker c) p =
      if checker c p.1 p.2 = 1 then 1 + (span w p.1 - 1)*(span h p.2 - 1)
      else span w p.1 + span h p.2 - 2 := by
  simp only [box, checker_row hp.1]
  have sx : 1 ≤ span w p.1 := by unfold span; omega
  unfold sum rows checker
  simp only [show span h p.2 = 1 + (if p.2=0 then 0 else 1) + (if p.2+1<h then 1 else 0) by rfl]
  split <;> split <;> simp only [List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] <;>
    simp [Nat.mul_succ] <;> repeat' first | omega | split

private theorem saturated (hw : 4 ≤ w) (hh : 4 ≤ h)
    (hp : inside w h p) (one : checker c p.1 p.2 = 1) :
    box w h (checker c) p = bound w h p := by
  rw [checker_box hp, ite_eq_left one, bound]
  rcases sizes hw hp.1 with a|a <;> rcases sizes hh hp.2 with b|b <;> rw [a,b] <;> decide

theorem checker_legal (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    ValidField w h (checker c) := by
  intro p hp
  by_cases z : checker c p.1 p.2 = 0
  · exact Or.inl z
  have one : checker c p.1 p.2 = 1 := by unfold checker at *; omega
  exact Or.inr ⟨one, Nat.le_of_eq (saturated hw hh hp one)⟩

private theorem diff (h : p ≠ q) : delta q p.1 p.2 = 0 :=
  ite_eq_right h

private theorem same (p : Point) : delta p p.1 p.2 = 1 :=
  ite_eq_left rfl

theorem blocked_I (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    ¬ ruleI w h (checker c) := by
  rintro ⟨u,g,hu,empty,ok,e⟩
  let p : Point := (if u.1=0 then 1 else u.1-1, u.2)
  have hp : inside w h p := by
    have := hu.1
    refine ⟨?_, hu.2⟩
    simp [p]
    split <;> omega
  have nb : close p u := by simp [close, p, near]; split <;> omega
  have full : checker c p.1 p.2 = 1 := by
    unfold checker at empty ⊢
    simp [p]; split <;> omega
  have box_g := box_ext (f := g)
    (g := fun x y => checker c x y + delta u x y) hp e
  rw [box_add, box_point hp hu, ite_eq_left nb, saturated hw hh hp full] at box_g
  have cell := e p hp
  rcases ok p hp with h|⟨_,h⟩ <;> omega

private def endpoint (n a : Nat) := a=0 ∨ a+1=n

private theorem axis {n x z : Nat} (hx : x < n)
    (adj : ∀ i, i < n → (i+1=x ∨ x+1=i) → near i z) :
    x=z ∨ endpoint n x := by
  by_cases edge : endpoint n x
  · exact .inr edge
  unfold endpoint at edge
  have l := adj (x-1) (by omega) (by omega)
  have r' := adj (x+1) (by omega) (by omega)
  unfold near at *
  exact .inl (by omega)

/-- The only possible removed cell lies one step inward from an edge. -/
private def possible (w h : Nat) (r u : Point) :=
  (endpoint w u.1 ∧ near u.1 r.1 ∧ u.2 = r.2 ∧ u.1 ≠ r.1) ∨
  (endpoint h u.2 ∧ near u.2 r.2 ∧ u.1 = r.1 ∧ u.2 ≠ r.2)

private theorem response (hw : 4 ≤ w) (hh : 4 ≤ h)
    (hu : inside w h u) (full : checker c r.1 r.2 = 1)
    (empty : checker c u.1 u.2 = 0)
    (forced : ∀ p, inside w h p → checker c p.1 p.2 = 1 → close p u → close p r) :
    possible w h r u := by
  have hx := hu.1
  have hy := hu.2
  have lr (i : Nat) (hi : i < w) (d : i+1=u.1 ∨ u.1+1=i) :
      close (i,u.2) r := by
    apply forced (i,u.2) ⟨hi,hy⟩
    · unfold checker at empty ⊢; simp only; omega
    · simp [close, near]; omega
  have ud (j : Nat) (hj : j < h) (d : j+1=u.2 ∨ u.2+1=j) :
      close (u.1,j) r := by
    apply forced (u.1,j) ⟨hx,hj⟩
    · unfold checker at empty ⊢; simp only; omega
    · simp [close, near]; omega
  have nx : near u.1 r.1 := by
    by_cases e : u.2 = 0
    · exact (ud 1 (by omega) (by omega)).1
    · exact (ud (u.2-1) (by omega) (by omega)).1
  have ny : near u.2 r.2 := by
    by_cases e : u.1 = 0
    · exact (lr 1 (by omega) (by omega)).2
    · exact (lr (u.1-1) (by omega) (by omega)).2
  have ax := axis hx (fun i hi d => (lr i hi d).1)
  have ay := axis hy (fun j hj d => (ud j hj d).2)
  unfold checker at full empty
  by_cases e : u.1 = r.1
  · have dy : u.2 ≠ r.2 := by omega
    exact Or.inr ⟨ay.resolve_left dy,ny,e,dy⟩
  · refine Or.inl ⟨ax.resolve_left e,nx,?_,e⟩
    unfold near at nx ny
    omega

private theorem shared (hw : 4 ≤ w) (hh : 4 ≤ h)
    (au : possible w h r u) (av : possible w h r v) (uv : u ≠ v) :
    (endpoint w u.1 ∨ endpoint h u.2) ∧ close u v := by
  have diff : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
    by_cases e : u.1 = v.1
    · exact Or.inr fun h => uv (Prod.ext e h)
    · exact Or.inl e
  unfold possible endpoint near at au av
  unfold endpoint close near
  omega

private theorem vacancy (hw : 4 ≤ w) (hh : 4 ≤ h)
    (hp : inside w h p) (z : checker c p.1 p.2 = 0)
    (e : endpoint w p.1 ∨ endpoint h p.2) :
    bound w h p ≤ box w h (checker c) p := by
  have low {n i : Nat} (hi : i < n) (big : 4 ≤ n) (edge : endpoint n i) : span n i = 2 := by
    unfold span
    unfold endpoint at edge
    split <;> split <;> omega
  have a : span w p.1 = 2 ∨ span h p.2 = 2 :=
    e.imp (low hp.1 hw) (low hp.2 hh)
  rw [checker_box hp, ite_eq_right (by omega), bound]
  rcases sizes hw hp.1 with x|x <;> rcases sizes hh hp.2 with y|y <;>
    first | omega | rw [x,y]; decide

private theorem positive (ok : ValidField w h f) (hp : inside w h p) :
    f p.1 p.2 ≤ 1 := by
  rcases ok p hp with z | ⟨z,_⟩ <;> omega

private theorem self (p : Point) : close p p := by simp [close, near]

private theorem cancel (hw : 4 ≤ w) (hh : 4 ≤ h) (hu : inside w h u)
    (ok : ValidField w h g)
    (move : ∀ p, inside w h p → g p.1 p.2 = checker c p.1 p.2 + delta u p.1 p.2) :
    False := by
  have a := move u hu
  rw [same] at a
  have := positive ok hu
  exact blocked_I hw hh c ⟨u,g,hu,by omega,ok,move⟩

theorem blocked_II (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    ¬ ruleII w h (checker c) := by
  rintro ⟨r,u,v,g,hr,hu,hv,one,uv,ok,e⟩
  by_cases ru : r = u
  · subst r
    exact cancel hw hh hv ok (c := c) (fun p hp => by have := e p hp; omega)
  by_cases rv : r = v
  · subst r
    exact cancel hw hh hu ok (c := c) (fun p hp => by have := e p hp; omega)
  have uval := e u hu
  have vval := e v hv
  rw [diff (Ne.symm ru),same,diff uv] at uval
  rw [diff (Ne.symm rv),diff (Ne.symm uv),same] at vval
  have bu := positive ok hu
  have bv := positive ok hv
  have zu : checker c u.1 u.2 = 0 := by omega
  have zv : checker c v.1 v.2 = 0 := by omega
  have transferred (p : Point) (hp : inside w h p) :
      box w h g p + (if close p r then 1 else 0) =
        box w h (checker c) p + (if close p u then 1 else 0) + (if close p v then 1 else 0) := by
    have step := box_ext (f := fun x y => g x y + delta r x y)
      (g := fun x y => checker c x y + delta u x y + delta v x y) hp e
    rw [box_add, box_add, box_add, box_point hp hr, box_point hp hu, box_point hp hv] at step
    exact step
  have force (p : Point) (hp : inside w h p) (q : checker c p.1 p.2 = 1)
      (ad : close p u ∨ close p v) : close p r := by
    by_cases a : close p r
    · exact a
    have d : p ≠ r := by rintro rfl; exact a (self _)
    have val := e p hp
    rw [diff d] at val
    have b := transferred p hp
    rw [ite_eq_right a,saturated hw hh hp q] at b
    rcases ok p hp with zero|⟨_,le⟩
    · omega
    rcases ad with x|x <;> rw [ite_eq_left x] at b <;> omega
  have a := response hw hh hu one zu (fun p hp q x => force p hp q (.inl x))
  have b := response hw hh hv one zv (fun p hp q x => force p hp q (.inr x))
  obtain ⟨edge,adj⟩ := shared hw hh a b uv
  have low := vacancy hw hh hu zu edge
  have count := transferred u hu
  rw [ite_eq_left (self _),ite_eq_left adj] at count
  rcases ok u hu with z | ⟨_,le⟩
  · omega
  split at count <;> omega

/-- Neither operation is available, not just the single-insertion move. -/
theorem checker_terminal (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    ValidField w h (checker c) ∧ ¬ruleI w h (checker c) ∧ ¬ruleII w h (checker c) :=
  ⟨checker_legal hw hh c, blocked_I hw hh c, blocked_II hw hh c⟩

/- A direct competitor. For even height start with empty row 0 and
full row 1. Replace just the first 3 × 2 cells there:
   ...     #.#
   ###  →  #.#
The rest of the alternating stripes is untouched. -/

private def stripe (phase : Nat) : Field := fun _ y => (y+phase)%2

private theorem sum_const (l : List Nat) (a : Nat) :
    sum l (fun _ => a) = l.length * a := by
  induction l with
  | nil => simp [sum]
  | cons i t ih =>
    change a + sum t (fun _ => a) = (t.length+1) * a
    rw [ih,Nat.succ_mul,Nat.add_comm]

private theorem stripe_box (w h : Nat) (p : Point) (phase : Nat) :
    box w h (stripe phase) p =
      if stripe phase p.1 p.2 = 1 then span w p.1
      else span w p.1 * (span h p.2 - 1) := by
  simp only [box, stripe, sum_const, rows_length]
  have value (m a : Nat) : m * (a%2) = if a%2 = 1 then m else 0 := by
    have e : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases e with x|x <;> simp [x]
  simp only [value, sum, rows,
    show span h p.2 = 1 + (if p.2=0 then 0 else 1) + (if p.2+1<h then 1 else 0) by rfl]
  split <;> split <;> simp [Nat.mul_succ] <;> repeat' first | omega | split

private theorem stripe_legal (hw : 4 ≤ w) (hh : 4 ≤ h) (phase : Nat) :
    ValidField w h (stripe phase) := by
  intro p hp
  by_cases z : stripe phase p.1 p.2 = 0
  · exact .inl z
  have one : stripe phase p.1 p.2 = 1 := by unfold stripe at z ⊢; omega
  refine .inr ⟨one,?_⟩
  rw [stripe_box, ite_eq_left one, bound]
  rcases sizes hw hp.1 with x|x <;> rcases sizes hh hp.2 with y|y <;>
    rw [x,y] <;> decide

private def extra (x y : Nat) :=
  if (x=0 ∨ x=2) ∧ y=0 then 1 else if x=1 ∧ y=1 then 0 else y%2

private theorem exchange (x y : Nat) :
    extra x y + delta (1,1) x y =
    stripe 0 x y + delta (0,0) x y + delta (2,0) x y := by
  simp only [extra, stripe, delta, Prod.mk.injEq]
  repeat' first | omega | split

private theorem extra_legal (hw : 4 ≤ w) (hh : 4 ≤ h) :
    ValidField w h extra := by
  intro p hp
  by_cases z : extra p.1 p.2 = 0
  · exact .inl z
  have one : extra p.1 p.2 = 1 := by
    unfold extra at *
    split at z <;> split <;> repeat' first | omega | split | split at z
  refine .inr ⟨one, ?_⟩
  have p11 : inside w h (1,1) := ⟨by simp; omega,by simp; omega⟩
  have p00 : inside w h (0,0) := ⟨by simp; omega,by simp; omega⟩
  have p20 : inside w h (2,0) := ⟨by simp; omega,by simp; omega⟩
  have eq := box_ext (f := fun x y => extra x y + delta (1,1) x y)
    (g := fun x y => stripe 0 x y + delta (0,0) x y + delta (2,0) x y)
    hp (fun t _ => exchange t.1 t.2)
  rw [box_add, box_add, box_add, box_point hp p11, box_point hp p00,
    box_point hp p20, stripe_box] at eq
  have left := sizes hw hp.1
  have up := sizes hh hp.2
  have height : (p.2=0 → span h p.2=2) ∧ (p.2=1 → span h p.2=3) := by
    unfold span
    split <;> split <;> omega
  simp only [close, near, stripe] at eq
  unfold extra at one
  by_cases y0 : p.2 = 0
  · have d : p.1 = 0 ∨ p.1 = 2 := by
      split at one <;> repeat' first | omega | split at one
    rw [bound,height.1 y0]
    rw [height.1 y0] at eq
    rcases d with x|x <;> simp [x,y0] at eq ⊢ <;> omega
  have st : p.2%2 = 1 ∧ ¬(p.1=1 ∧ p.2=1) := by
    split at one <;> repeat' first | omega | split at one
  simp only [Nat.add_zero, st.1, ite_true] at eq
  have gain : box w h extra p ≤ span w p.1 + (if p.2=1 then 1 else 0) := by
    by_cases y1 : p.2 = 1
    · have cases : p.1 = 0 ∨ p.1 = 2 ∨ p.1 = 3 ∨ 3 < p.1 := by omega
      rcases cases with x|x|x|x
      · simp [x,y1] at eq ⊢; omega
      · simp [x,y1] at eq ⊢; omega
      · simp [x,y1] at eq ⊢; omega
      · simp [show ¬p.1 ≤ 2 by omega, show ¬p.1 ≤ 1 by omega, show ¬p.1 ≤ 3 by omega] at eq
        omega
    · have y3 : 3 ≤ p.2 := by omega
      simp [show ¬p.2 ≤ 2 by omega, show ¬p.2 ≤ 1 by omega] at eq
      omega
  rw [bound]
  rcases left with x|x <;> rcases up with y|y <;>
    rw [x,y] <;> split at gain <;> omega

private theorem pop_add (w h : Nat) (f g : Field) :
    population w h (fun x y => f x y + g x y) =
    population w h f + population w h g := by
  simp only [population, sum_add]

private theorem sum_delta {n i : Nat} (hi : i < n) (a : Nat) :
    sum (List.range n) (fun j => if j=i then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show sum (List.range (n+1)) (fun j => if j=i then a else 0) =
        sum (List.range n) (fun j => if j=i then a else 0) + (if n=i then a else 0)
        by simp [sum, List.range_succ]]
    by_cases e : n = i
    · have r : (List.range n).map (fun j => if j=i then a else 0) =
          (List.range n).map (fun _ => 0) := by
        apply List.map_congr_left
        intro j hj
        have := List.mem_range.mp hj
        exact ite_eq_right (by omega)
      rw [ite_eq_left e]
      have c : sum (List.range n) (fun j => if j=i then a else 0) = 0 := by
        unfold sum
        rw [r]
        exact (sum_const _ _).trans (Nat.mul_zero _)
      rw [c,Nat.zero_add]
    · rw [ite_eq_right e,ih (by omega),Nat.add_zero]

private theorem pop_delta (hp : inside w h p) : population w h (delta p) = 1 := by
  have eq (j : Nat) : sum (List.range w) (fun i => delta p i j) =
      if j = p.2 then 1 else 0 := by
    have d (i : Nat) : delta p i j = if i = p.1 then (if j = p.2 then 1 else 0) else 0 := by
      rcases p with ⟨a,b⟩
      by_cases e : i=a <;> simp [delta,e]
    simp only [d]
    exact sum_delta hp.1 _
  simp only [population,eq]
  exact sum_delta hp.2 _

private theorem extra_gain (hw : 4 ≤ w) (hh : 4 ≤ h) :
    population w h extra = population w h (stripe 0) + 1 := by
  have e := congrArg (population w h) (funext fun x => funext (exchange x))
  rw [pop_add, pop_add, pop_add,
    pop_delta (p := (1,1)) ⟨by simp; omega, by simp; omega⟩,
    pop_delta (p := (0,0)) ⟨by simp; omega, by simp; omega⟩,
    pop_delta (p := (2,0)) ⟨by simp; omega, by simp; omega⟩] at e
  omega

private theorem pairs (f : Nat → Nat) (k n : Nat) (pair : ∀ i, f i + f (i+1) = k) :
    2*sum (List.range n) f + n%2*k = n*k + n%2*(2*f 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [sum]
    | 1 =>
      have r : List.range 1 = [0] := rfl
      simp [sum,r,Nat.add_comm]
    | n+2 =>
      have prev := ih n (by omega)
      have succ (j : Nat) : sum (List.range (j+1)) f = sum (List.range j) f + f j := by
        simp [sum, List.range_succ]
      rw [succ, succ, Nat.add_assoc (sum (List.range n) f), pair,
        show (n+2)%2 = n%2 by omega, Nat.add_mul n 2 k]
      omega

theorem checker_bound (w h c : Nat) :
    2 * population w h (checker c) ≤ h*w + 1 := by
  let row := fun j => sum (List.range w) (fun i => checker c i j)
  have e (j : Nat) : row j + row (j+1) = w := by
    unfold row
    rw [← sum_add]
    have p : (fun i => checker c i j + checker c i (j+1)) = (fun _ => 1) := by
      funext i
      unfold checker
      omega
    rw [p,sum_const,List.length_range,Nat.mul_one]
  have a := pairs row w h e
  have b : 2*row 0 ≤ w+1 := by
    have t := pairs (fun i => checker c i 0) 1 w (by intro i; unfold checker; omega)
    unfold row checker at *
    rcases (show w%2=0 ∨ w%2=1 by omega) with d|d <;> rw [d] at t <;> omega
  change 2 * sum (List.range h) row ≤ h*w+1
  rcases (show h%2=0 ∨ h%2=1 by omega) with d|d <;> rw [d] at a <;> omega

private theorem stripe_count (w h phase : Nat) :
    2 * population w h (stripe phase) + h%2*w = h*w + h%2*(2*(w*(phase%2))) := by
  simp only [population, stripe, sum_const, List.length_range]
  have e (i : Nat) : w*((i+phase)%2) + w*((i+1+phase)%2) = w := by
    rw [← Nat.mul_add,show (i+phase)%2 + (i+1+phase)%2 = 1 by omega, Nat.mul_one]
  simpa using (pairs (fun i => w*((i+phase)%2)) w h e)

theorem checker_not_maximum (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    ∃ g, ValidField w h g ∧ population w h (checker c) < population w h g := by
  have upper := checker_bound w h c
  rcases (show h%2=0 ∨ h%2=1 by omega) with d|d
  · refine ⟨extra,extra_legal hw hh,?_⟩
    have e := stripe_count w h 0
    rw [d,Nat.zero_mul,Nat.zero_mul] at e
    rw [extra_gain hw hh]
    omega
  · refine ⟨stripe 1,stripe_legal hw hh 1,?_⟩
    have e := stripe_count w h 1
    simp only [d,Nat.one_mul,show 1%2=1 by rfl,Nat.mul_one] at e
    omega

theorem terminal_not_maximum (hw : 4 ≤ w) (hh : 4 ≤ h) (c : Nat) :
    ValidField w h (checker c) ∧ ¬ruleI w h (checker c) ∧ ¬ruleII w h (checker c) ∧
    ∃ g, ValidField w h g ∧ population w h (checker c) < population w h g :=
  ⟨checker_legal hw hh c, blocked_I hw hh c, blocked_II hw hh c, checker_not_maximum hw hh c⟩

end GuardStrips.Terminal
