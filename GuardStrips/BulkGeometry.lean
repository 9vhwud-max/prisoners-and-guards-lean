import GuardStrips.CylinderHallModel
import GuardStrips.DiagonalGap
import GuardStrips.SquareHallLaw

/-! Projecting a matching of the four cylinders back onto the physical
square. A distance of 18 avoids even the artificially cleared last row,
including at the largest core (29). -/
namespace GuardStrips.SquareHall
open Rings Arms Band
open Arms.Exchange (Site conflict)
set_option maxHeartbeats 650000

abbrev reference := BandRepair.repaired
abbrev plus (n : Nat) (f : Field) := extras n f (reference n)
abbrev minus (n : Nat) (f : Field) := holes n f (reference n)

def locate (n : Nat) (a : Site) : Point :=
  let t := if a.2.1 then n-1-a.2.2.1 else a.2.2.1
  if a.1 then (t,a.2.2.2) else (a.2.2.2,t)

def level (n x : Nat) := min x (n-1-x)

def address (n : Nat) (q : Point) : Site :=
  if level n q.1 < level n q.2 then
    (true,decide (n-1-q.1 < q.1),level n q.1,q.2)
  else
    (false,decide (n-1-q.2 < q.2),level n q.2,q.1)

theorem locate_address {n : Nat} (q : Point) (hx : q.1 < n) (hy : q.2 < n) : locate n (address n q) = q := by
  rcases q with ⟨x,y⟩
  change x < n at hx
  change y < n at hy
  by_cases e : level n x < level n y <;> simp [address,e,locate]
  all_goals unfold level; split <;> omega

theorem address_locate {n t x : Nat} (v h : Bool) (z : zone n t x) :
    address n (locate n (v,h,t,x)) = (v,h,t,x) := by
  unfold zone at z
  cases v <;> cases h <;>
    simp only [locate,address,level,ite_true,Bool.false_eq_true,ite_false]
  all_goals split <;> first | exfalso; omega | simp <;> omega

theorem site_eq (n : Nat) (f : Field) (v h : Bool) (t x : Nat) :
    actual n f v h t x = f (locate n (v,h,t,x)).1 (locate n (v,h,t,x)).2 := by
  cases v <;> cases h <;> rfl

theorem gap_step {n : Nat} {p q : Point} (adj : close p q) :
    gap n p ≤ gap n q+4 ∧ gap n q ≤ gap n p+4 := by
  have one {x y : Nat} (a : x ≤ y+2) (b : y ≤ x+2) :
      level n x ≤ level n y+2 ∧ level n y ≤ level n x+2 := by
    unfold level; omega
  have aux {x y a b : Nat} (l : x ≤ a+2 ∧ a ≤ x+2) (r : y ≤ b+2 ∧ b ≤ y+2) :
      x-y+(y-x) ≤ a-b+(b-a)+4 ∧ a-b+(b-a) ≤ x-y+(y-x)+4 := by omega
  exact aux (one adj.1 adj.2.1) (one adj.2.2.1 adj.2.2.2)

private theorem far {n : Nat} (hn : 20 ≤ n) {q : Point}
    (hx : q.1 < n) (hy : q.2 < n) (d : 18 ≤ gap n q) :
    let a := address n q
    zone n a.2.2.1 a.2.2.2 ∧ ¬rim n a.2.2.1 a.2.2.2 ∧ a.2.2.1+3 < 5*blocks n := by
  unfold gap at d
  dsimp only at d
  have := split_side n hn
  have s : coreSide n ≤ 29 := by unfold coreSide; omega
  by_cases e : level n q.1 < level n q.2 <;> simp only [address,e,ite_true,ite_false,zone,rim]
  all_goals unfold level at *; omega

theorem address_surplus {n : Nat} (hn : 20 ≤ n) {f : Field} {q : Point}
    (member : q ∈ plus n f) (d : 18 ≤ gap n q) :
    address n q ∈ Exchange.surplus n f (Witness.plan n) ∧
      (address n q).2.2.1+3 < 5*blocks n := by
  obtain ⟨hx,hy,a,b⟩ := extras_mem.mp member
  have good := far hn hx hy d
  have l := locate_address (n:=n) q hx hy
  generalize address n q = w at *
  rcases w with ⟨v,h,t,x⟩
  obtain ⟨z,r,m⟩ := good
  change t+3 < 5*blocks n at m
  have e := Witness.matches_plan n hn v h t x z.1 z.2.1 z.2.2
  rw [site_eq,l] at e
  refine ⟨Exchange.surplus_mem.mpr ⟨z,?_⟩,m⟩
  rw [graft,ite_eq_left z,ite_eq_right (by omega),ite_eq_right r,site_eq,l,← e]
  unfold reference at b
  omega

theorem project_hole {n : Nat} (hn : 20 ≤ n) {f : Field} (ok : legal n f)
    {a b : Site} (short : a.2.2.1+3 < 5*blocks n)
    (hole : b ∈ Exchange.holes n f (Witness.plan n)) (adj : conflict a b) :
    locate n b ∈ minus n f ∧ close (locate n a) (locate n b) := by
  rcases a with ⟨v,h,t,x⟩
  rcases b with ⟨u,l,s,y⟩
  simp only [conflict] at adj
  obtain ⟨rfl,rfl,_,_,_,_⟩ := adj
  obtain ⟨z,r⟩ := Exchange.holes_mem.mp hole
  change t+3 < 5*blocks n at short
  have e := Witness.matches_plan n hn v h s y z.1 z.2.1 z.2.2
  rw [graft,ite_eq_left z,ite_eq_right (by omega),← e] at r
  have xx : (locate n (v,h,s,y)).1 < n ∧ (locate n (v,h,s,y)).2 < n := by
    unfold zone at z
    cases v <;> cases h <;> simp [locate] <;> omega
  rw [site_eq,site_eq] at r
  have := bit ok xx.1 xx.2
  have := bit (BandRepair.repaired_legal n hn) xx.1 xx.2
  refine ⟨holes_mem.mpr ⟨xx.1,xx.2,?_,?_⟩,?_⟩
  · unfold reference; split at r <;> omega
  · split at r <;> omega
  · cases v <;> cases h <;> simp [close,locate] <;> omega

/-- A matching on actual square differences. It may leave only
extra occupants of the diagonal belt unmatched. -/
structure Bulk (n : Nat) (f : Field) (J : Point → Point) : Prop where
  valid : ∀ q ∈ plus n f, 18 ≤ gap n q → J q ∈ minus n f ∧ close q (J q)
  inj : ∀ q ∈ plus n f, 18 ≤ gap n q → ∀ r ∈ plus n f, 18 ≤ gap n r → J q = J r → q = r

theorem project {n : Nat} (hn : 20 ≤ n) {f : Field} (ok : legal n f)
    (F : Site → Site)
    (valid : ∀ x ∈ Exchange.surplus n f (Witness.plan n),
      F x ∈ Exchange.holes n f (Witness.plan n) ∧ conflict x (F x))
    (inj : ∀ x ∈ Exchange.surplus n f (Witness.plan n),
      ∀ y ∈ Exchange.surplus n f (Witness.plan n), F x = F y → x=y) :
    Bulk n f (fun q => locate n (F (address n q))) := by
  constructor
  · intro q h d
    obtain ⟨a,b⟩ := address_surplus hn h d
    have z := project_hole hn ok b (valid _ a).1 (valid _ a).2
    have v := extras_mem.mp h
    rw [locate_address q v.1 v.2.1] at z
    exact z
  · intro q h d r k e eq
    have a := (address_surplus hn h d).1
    have b := (address_surplus hn k e).1
    have inv (x : Site) (hx : x ∈ Exchange.holes n f (Witness.plan n)) :
        address n (locate n x) = x := by
      rcases x with ⟨v,l,t,y⟩
      exact address_locate v l (Exchange.holes_mem.mp hx).1
    have t := congrArg (address n) eq
    rw [inv _ (valid _ a).1,inv _ (valid _ b).1] at t
    have w := congrArg (locate n) (inj _ a _ b t)
    have v := extras_mem.mp h
    have u := extras_mem.mp k
    rwa [locate_address q v.1 v.2.1,locate_address r u.1 u.2.1] at w

end GuardStrips.SquareHall
