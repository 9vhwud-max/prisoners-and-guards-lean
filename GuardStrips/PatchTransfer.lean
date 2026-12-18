import Std

/-!
# Exact closure test for a periodic max-plus transfer

An edge at time i reads phase i modulo d. Walk scores are signed.
Two consecutive exact score tables from one baseline state are compared
at period boundaries. The proof below does not execute, or assume as
an axiom, any of the large numerical tables in patch_transfer.cpp.
-/

namespace GuardStrips.PatchTransfer

universe u
variable {α : Type u}

abbrev Edges (α : Type u) := Nat → α → α → Int → Prop

/-- Start time, duration, initial and final states, and total gain. -/
inductive Walk (d : Nat) (E : Edges α) : Nat → Nat → α → α → Int → Prop where
  | nil (i : Nat) (x : α) : Walk d E i 0 x x 0
  | cons {i n : Nat} {x y z : α} {a b : Int} :
      E (i%d) x y a → Walk d E (i+1) n y z b → Walk d E i (n+1) x z (a+b)

variable {d i j m n k : Nat} {E : Edges α} {x y z : α} {a b : Int}

theorem Walk.append (p : Walk d E i m x y a) (q : Walk d E (i+m) n y z b) :
    Walk d E i (m+n) x z (a+b) := by
  induction p with
  | nil => simpa using q
  | @cons i m x y w a c step rest ih =>
    rw [show i+(m+1)=i+1+m by omega] at q
    rw [show m+1+n=m+n+1 by omega,Int.add_assoc]
    exact .cons step (ih q)

theorem Walk.shift (p : Walk d E i m x y a) (same : i%d = j%d) :
    Walk d E j m x y a := by
  induction p generalizing j with
  | nil => exact .nil _ _
  | @cons i m x y z a b step rest ih =>
    rw [same] at step
    apply Walk.cons step
    exact ih (by rw [Nat.add_mod i,Nat.add_mod j,same])

theorem Walk.split (p : Walk d E i (m+n) x z a) :
    ∃ y c e, Walk d E i m x y c ∧ Walk d E (i+m) n y z e ∧ a=c+e := by
  induction m generalizing i x a with
  | zero => exact ⟨x,0,a,.nil _ _,by simpa using p,by omega⟩
  | succ m ih =>
    rw [show m+1+n=m+n+1 by omega] at p
    cases p with
    | cons l r =>
      obtain ⟨y,c,e,t,u,h⟩ := ih r
      rw [show i+(m+1)=i+1+m by omega]
      exact ⟨y,_,e,.cons l t,u,by omega⟩

/-- The zero-gain reference path fixes a single state at each phase. -/
def Baseline (d : Nat) (E : Edges α) (r : Nat → α) : Prop :=
  ∀ i, E (i%d) (r (i%d)) (r ((i+1)%d)) 0

variable {r : Nat → α}

theorem Baseline.wait (h : Baseline d E r) (i n : Nat) :
    Walk d E i n (r (i%d)) (r ((i+n)%d)) 0 := by
  induction n generalizing i with
  | zero => exact .nil _ _
  | succ n ih =>
    rw [show i+(n+1)=i+1+n by omega]
    exact .cons (h i) (ih (i+1))

theorem Baseline.cycles (h : Baseline d E r) (k : Nat) :
    Walk d E 0 (k*d) (r 0) (r 0) 0 := by
  simpa using h.wait 0 (k*d)

/-- An exact table after k periods. The sentinel -128 is not a finite
score in the executable; no clipping of a finite score is permitted. -/
structure Exact (d : Nat) (E : Edges α) (x : α) (k : Nat) (f : α → Int) : Prop where
  lower : ∀ y, -128 ≤ f y
  finite : ∀ y a, Walk d E 0 (k*d) x y a → -128 < f y
  upper : ∀ y a, Walk d E 0 (k*d) x y a → a ≤ f y
  attained : ∀ y, (∃ a, Walk d E 0 (k*d) x y a) → Walk d E 0 (k*d) x y (f y)
  empty : ∀ y, (¬∃ a, Walk d E 0 (k*d) x y a) → f y = -128

variable {f g : α → Int}

/-- Prefixing one zero-gain cycle makes every coordinate nondecreasing. -/
theorem monotone (h : Baseline d E r)
    (A : Exact d E (r 0) k f) (B : Exact d E (r 0) (k+1) g) (y : α) :
    f y ≤ g y := by
  by_cases reachable : ∃ a, Walk d E 0 (k*d) (r 0) y a
  · have t : Walk d E (0+1*d) (k*d) (r 0) y (f y) :=
      (A.attained y reachable).shift (by simp)
    have w := (h.cycles 1).append t
    rw [show 1*d+k*d=(k+1)*d by rw [Nat.add_mul,Nat.add_comm],Int.zero_add] at w
    exact B.upper _ _ w
  · rw [A.empty y reachable]
    exact B.lower y

private theorem coordinate (le : ∀ x, f x ≤ g x) (xs : List α)
    (same : (xs.map f).sum = (xs.map g).sum) : ∀ x ∈ xs, f x = g x := by
  have weak (l : List α) : (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => exact Int.le_refl _
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_le_add (le x) ih
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at same
    have := weak xs
    have := le x
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · omega
    · exact ih (by omega) y m

/-- The sum test is deterministic, not a hash comparison. -/
theorem table_eq (h : Baseline d E r)
    (A : Exact d E (r 0) k f) (B : Exact d E (r 0) (k+1) g)
    (xs : List α) (covers : ∀ y, y ∈ xs)
    (same : (xs.map (fun y => f y+128)).sum = (xs.map (fun y => g y+128)).sum) :
    f = g := by
  funext y
  have e := coordinate (f:=fun z => f z+128) (g:=fun z => g z+128)
    (fun z => Int.add_le_add_right (monotone h A B z) _) xs same y (covers y)
  omega

/-- Stability propagates to every later period, with arbitrary endpoints. -/
theorem after (A : Exact d E x k f) (B : Exact d E x (k+1) f)
    (p : Walk d E 0 ((k+m)*d) x y a) : a ≤ f y ∧ -128 < f y := by
  induction m generalizing y a with
  | zero => exact ⟨A.upper _ _ p,A.finite _ _ p⟩
  | succ m ih =>
    rw [show (k+(m+1))*d=(k+m)*d+d by rw [← Nat.add_assoc,Nat.succ_mul]] at p
    obtain ⟨z,c,e,u,v,eq⟩ := p.split
    have t : Walk d E (0+k*d) d z y e := v.shift (by simp)
    obtain ⟨bound,pos⟩ := ih u
    have reached : ∃ q, Walk d E 0 (k*d) x z q := by
      apply Classical.byContradiction
      intro empty
      have := A.empty z empty
      omega
    have q := (A.attained _ reached).append t
    rw [← Nat.succ_mul] at q
    have := B.upper _ _ q
    exact ⟨by omega,B.finite _ _ q⟩

/-- A walk may start and end at *different* phases. Prepend reference
steps, then wait until a period boundary. No stationarity of its length
or prescribed number of repetitions is required. -/
theorem no_gain (hd : 0 < d) (h : Baseline d E r)
    (A : Exact d E (r 0) k f) (B : Exact d E (r 0) (k+1) g)
    (stop : f = g) (origin : f (r 0) ≤ 0)
    (p : Walk d E i n (r (i%d)) (r ((i+n)%d)) a) : a ≤ 0 := by
  subst g
  have t := h.wait 0 i
  rw [Nat.zero_mod,Nat.zero_add] at t
  have q := t.append (by simpa using p : Walk d E (0+i) n (r (i%d)) (r ((i+n)%d)) a)
  rw [Int.zero_add] at q
  have enough : i+n ≤ (i+n)*d := Nat.le_mul_of_pos_right _ hd
  have e := h.wait (i+n) ((i+n)*d-(i+n))
  rw [Nat.add_sub_of_le enough,Nat.mul_mod_left] at e
  have w := q.append (by simpa using e :
    Walk d E (0+(i+n)) ((i+n)*d-(i+n)) (r ((i+n)%d)) (r 0) 0)
  rw [Nat.add_sub_of_le enough,Int.add_zero] at w
  have u : Walk d E (0+k*d) ((i+n)*d) (r 0) (r 0) a := w.shift (by simp)
  have v := (h.cycles k).append u
  rw [← Nat.add_mul,Int.zero_add] at v
  exact Int.le_trans (after A B v).1 origin

end GuardStrips.PatchTransfer
