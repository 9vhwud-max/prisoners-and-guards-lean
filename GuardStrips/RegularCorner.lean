import GuardStrips.ScatterModel

/-! The repaired reference is invariant under diagonal shifts by ten in
a regular corner. The side length may change by *any even amount* that
leaves room for the shifted point; no seed residue has to be tracked. -/
namespace GuardStrips.SquareHall
open Rings
set_option maxHeartbeats 1500000

def cornerAt (n : Nat) (e s : Bool) (x y : Nat) : Point :=
  (if e then n-1-x else x, if s then n-1-y else y)

theorem cornerAt_inv {n x y : Nat} (e s : Bool) (hx : x<n) (hy : y<n) :
    cornerAt n e s (cornerAt n e s x y).1 (cornerAt n e s x y).2 = (x,y) := by
  cases e <;> cases s <;> simp [cornerAt] <;> omega

theorem cornerAt_inj {n x y i j : Nat} {e s : Bool} (hx : x<n) (hy : y<n)
    (hi : i<n) (hj : j<n) (eq : cornerAt n e s x y = cornerAt n e s i j) : x=i ∧ y=j := by
  have a := cornerAt_inv e s hx hy
  rw [eq,cornerAt_inv e s hi hj] at a
  exact Prod.mk.inj a.symm

private def regular (n : Nat) (e s : Bool) (x y : Nat) :=
  let q := cornerAt n e s x y
  Diagonal.paint false n q.1 q.2

private theorem reduce {n x y : Nat} (e s : Bool) (lo : 10≤x ∧ 10≤y)
    (hi : 2*x+50≤n ∧ 2*y+50≤n) :
    let p := cornerAt n e s x y
    reference n p.1 p.2 = regular n e s x y := by
  have aux (i j : Nat) (h : Diagonal.inside n i j) :
      reference n i j = Diagonal.paint false n i j := by
    have h' := h
    unfold Diagonal.inside at h'
    rw [reference,BandRepair.repaired,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),Corner.improved,
      ite_eq_right (by omega),ite_eq_right (by omega),Diagonal.paint,
      ite_eq_right (by omega),ite_eq_left h]
    conv => rhs; rw [Diagonal.paint,ite_eq_right (by omega),ite_eq_left h]
  apply aux
  cases e <;> cases s <;> simp [Diagonal.inside,cornerAt] <;> omega

private theorem peel {n x y : Nat} (e s : Bool) (lo : 10≤x ∧ 10≤y)
    (hi : 2*x+50≤n ∧ 2*y+50≤n) :
    regular n e s x y = regular (n-20) e s (x-10) (y-10) := by
  have h : Diagonal.inside n (cornerAt n e s x y).1 (cornerAt n e s x y).2 := by
    cases e <;> cases s <;> simp [Diagonal.inside,cornerAt] <;> omega
  unfold regular
  dsimp only
  rw [Diagonal.paint,ite_eq_right (by omega),ite_eq_left h]
  congr 1 <;> cases e <;> cases s <;> simp [cornerAt] <;> omega

private theorem same {n N x y : Nat} (e s : Bool) (par : n%2=N%2)
    (hi : 2*x+50≤n ∧ 2*y+50≤n) (hi' : 2*x+50≤N ∧ 2*y+50≤N) :
    regular n e s x y = regular N e s x y := by
  induction n using Nat.strongRecOn generalizing x y N with
  | ind n ih =>
    by_cases lo : 10≤x ∧ 10≤y
    · rw [peel e s lo hi,peel e s lo hi']
      exact ih _ (by omega) (by omega) (by omega) (by omega)
    have off (k : Nat) (b : 2*x+50≤k ∧ 2*y+50≤k) :
        ¬Diagonal.inside k (cornerAt k e s x y).1 (cornerAt k e s x y).2 := by
      cases e <;> cases s <;> simp [Diagonal.inside,cornerAt] <;> omega
    unfold regular
    dsimp only
    rw [Diagonal.paint,ite_eq_right (by omega),ite_eq_right (off n hi),
      Diagonal.paint,ite_eq_right (by omega),ite_eq_right (off N hi'),par]
    apply Diagonal.ring_eq
    all_goals cases e <;> cases s <;> simp [similar,cornerAt] <;> omega

theorem regular_shift (n N : Nat) (e s : Bool) (x y t : Nat) (par : n%2=N%2)
    (lo : 10≤x ∧ 10≤y) (hi : 2*x+50≤n ∧ 2*y+50≤n) (big : n+20*t≤N) :
    let p := cornerAt n e s x y
    let q := cornerAt N e s (x+10*t) (y+10*t)
    reference n p.1 p.2 = reference N q.1 q.2 := by
  dsimp only
  rw [reduce e s lo hi,reduce (n:=N) (x:=x+10*t) (y:=y+10*t) e s (by omega) (by omega)]
  induction t generalizing N with
  | zero => exact same e s par hi (by omega)
  | succ t ih =>
    rw [peel (n:=N) e s (by omega) (by omega),show x+10*(t+1)-10=x+10*t by omega,
      show y+10*(t+1)-10=y+10*t by omega]
    exact ih (N-20) (by omega) (by omega)

/-- All regular points of the four quadrants can be shifted at once. -/
theorem scatter_agrees {n N t : Nat} (big : n+20*t ≤ N) (par : n%2=N%2)
    {p : Point} (inP : p ∈ cells n)
    (good : (10 ≤ level n p.1 ∧ 2*level n p.1 + 50 ≤ n) ∧
      (10 ≤ level n p.2 ∧ 2*level n p.2 + 50 ≤ n)) :
    reference N (scatter n N t p).1 (scatter n N t p).2 = reference n p.1 p.2 := by
  let flag (x : Nat) := decide (n ≤ 2*x)
  have h := regular_shift n N (flag p.1) (flag p.2) (level n p.1) (level n p.2) t par
    ⟨good.1.1,good.2.1⟩ ⟨good.1.2,good.2.2⟩ big
  have left (x : Nat) (hx : x<n) :
      (if flag x then n-1-level n x else level n x) = x := by
    simp only [flag,decide_eq_true_eq,level]
    split <;> omega
  have right (x : Nat) (hx : x<n) :
      (if flag x then N-1-(level n x+10*t) else level n x+10*t) = shove n N t x := by
    simp only [flag,decide_eq_true_eq,level,shove]
    split <;> split <;> omega
  obtain ⟨hx,hy⟩ := cells_mem.mp inP
  simp only [cornerAt,left _ hx,left _ hy,right _ hx,right _ hy] at h
  exact h.symm

end GuardStrips.SquareHall
