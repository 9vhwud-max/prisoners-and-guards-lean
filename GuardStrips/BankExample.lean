import GuardStrips.BankSharp

/-! Finite sharpness examples for the single-hole avoidance lemma.
Both boards satisfy Hall. In both, the right bank has to use the sole
bridge, so the belt rather than the bank must give it up. -/
namespace GuardStrips.SquareHall.Bank.Example
open Rings Wing Hall

def lo (q : Point) : Point := (q.1-1,q.2-1)
def hi (q : Point) : Point := (q.1+1,q.2-1)
def tip (q : Point) : Point := (q.1-1,q.2+2)
def mate (q : Point) : Point := (q.1,q.2-2)
def spare (q : Point) : Point := (q.1-1,q.2+3)

local instance (p q : Point) : Decidable (close p q) := by unfold close;infer_instance
local instance (p : Point) : Decidable (regular 128 p) := by unfold regular;infer_instance

def board (q : Point) : Field := fun x y =>
  let p := (x,y)
  if p ∈ [lo q,hi q,tip q] then 1
  else if p≠q ∧ p≠mate q ∧ (close (lo q) p ∨ close (hi q) p)
    then reference 128 x y else 0

def check (q : Point) :=
  let g := board q
  ((cells 128).all fun p => decide (g p.1 p.2 = 0 ∨ (g p.1 p.2 = 1 ∧
    2 * around (window g 128 p.1 p.2) ≤ Rings.span 128 p.1 * Rings.span 128 p.2 - 1))) = true ∧
  plus 128 g = [lo q,hi q,tip q] ∧
  ([lo q,hi q,tip q].all fun p => decide (regular 128 p)) = true ∧
  ((minus 128 g).all fun z => decide (close (lo q) z ∨ close (hi q) z → z=q ∨ z=mate q)) = true ∧
  q ∈ minus 128 g ∧ mate q ∈ minus 128 g ∧ spare q ∈ minus 128 g ∧
  close (lo q) q ∧ close (hi q) q ∧ close (hi q) (mate q) ∧
  close (tip q) (spare q) ∧ close (tip q) q ∧
  lo q ≠ hi q ∧ q ≠ mate q ∧ q ≠ spare q ∧ mate q ≠ spare q ∧
  9 ≤ delta 128 (lo q) ∧ 9 ≤ delta 128 (hi q) ∧
  4 ≤ delta 128 (tip q) ∧ delta 128 (tip q) ≤ 8 ∧
  5 ≤ delta 128 q ∧ delta 128 q ≤ 10 ∧ 10 < delta 128 (mate q)

local instance (q : Point) : Decidable (check q) := by unfold check;dsimp only;infer_instance

theorem tests : check (26,17) ∧ check (32,22) := by native_decide

def actual (q : Point) :=
  let g := board q
  legal 128 g ∧ requests 128 g = [lo q,hi q,tip q] ∧
  (∀ z ∈ minus 128 g, Bridge.joint 128 g (fun _ => True) z ↔ z=q) ∧
  q ∈ minus 128 g ∧
  (∀ x ∈ minus 128 g, ∀ y ∈ minus 128 g, close (lo q) x → close (hi q) y →
      x≠y → x=q ∨ y=q) ∧
  (∃ x ∈ minus 128 g, ∃ y ∈ minus 128 g, ∃ z ∈ minus 128 g, close (lo q) x ∧
      close (hi q) y ∧ close (tip q) z ∧ x≠y ∧ x≠z ∧ y≠z) ∧
  4 ≤ delta 128 (tip q) ∧ delta 128 (tip q) ≤ 8 ∧
  9 ≤ delta 128 (lo q) ∧ 9 ≤ delta 128 (hi q)

theorem sound {q : Point} (t : check q) : actual q := by
  obtain ⟨law,plusEq,r,restricted,m,n,s,a,b,d,e,u,_,m1,m2,m3,l,h,y,z,k,w,hiMate⟩ := t
  have req : requests 128 (board q) = [lo q,hi q,tip q] := by
    unfold requests
    rw [plusEq]
    apply List.filter_eq_self.mpr
    intro p hp
    exact @decide_eq_true _ (Classical.propDecidable _) (of_decide_eq_true (List.all_eq_true.mp r p hp))
  have must {p} (pm : p ∈ minus 128 (board q)) (near : close (lo q) p ∨ close (hi q) p) :
      p=q ∨ p=mate q := (of_decide_eq_true (List.all_eq_true.mp restricted p pm)) near
  refine ⟨?_,req,?_,m,?_,⟨q,m,mate q,n,spare q,s,a,d,e,m1,m2,m3⟩,y,z,l,h⟩
  · intro x y hx hy
    exact of_decide_eq_true (List.all_eq_true.mp law (x,y) (cells_mem.mpr ⟨hx,hy⟩))
  · intro v mv
    constructor
    · rintro ⟨_,bound,_,p,pm,⟨high,_⟩,c⟩
      rw [req] at pm
      simp at pm
      have adj : close (lo q) v ∨ close (hi q) v := by
        rcases pm with rfl|rfl|rfl
        · exact .inl c
        · exact .inr c
        · omega
      rcases must mv adj with qeq|rfl
      · exact qeq
      · omega
    · rintro rfl
      exact ⟨k,w,⟨tip _,by rw [req];simp,⟨⟨y,z⟩,trivial⟩,u⟩,
        lo _,by rw [req];simp,⟨l,trivial⟩,a⟩
  · intro x mx u' mu ax au ne
    exact (must mx (.inl ax)).elim Or.inl fun ex =>
      (must mu (.inr au)).elim Or.inr (fun eu => (ne (ex.trans eu.symm)).elim)

theorem nine : actual (26,17) ∧ delta 128 (26,17)=9 ∧ phase 128 (26,17)=7 :=
  ⟨sound tests.1,by decide,by decide⟩

theorem ten : actual (32,22) ∧ delta 128 (32,22)=10 ∧ phase 128 (32,22)=2 :=
  ⟨sound tests.2,by decide,by decide⟩

end GuardStrips.SquareHall.Bank.Example
