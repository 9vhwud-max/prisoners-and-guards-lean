import GuardStrips.RigidCutSize

/-! # A bounded search using both directions of the exchange argument

The state consists of **subsets** of the true additions and deletions.
A violated window forces a new deletion in that same window. Otherwise
strict exchange forces a new addition near the selected deleted sites.
Only successful exclusions count; fuel exhaustion is never a proof.
-/
namespace GuardStrips.SquareHall.RigidCut.Cluster
open Rings Hall Wing Probe

/-- Memoization only; outside the array use the very same template. -/
private def atlas : Array (Array Nat) := Array.ofFn fun x : Fin 72 =>
  Array.ofFn fun y : Fin 72 => template x.val y.val

def cell (x y : Nat) : Nat :=
  if h : x < 72 then if k : y < 72 then
    (atlas[x]'(by simpa [atlas] using h))[y]'(by simpa [atlas] using k)
  else template x y else template x y

theorem cell_eq (x y : Nat) : cell x y = template x y := by
  unfold cell
  split <;> simp [atlas]

def paint (A D : List Point) : Field := fun x y =>
  if (x,y) ∈ A then 1 else if (x,y) ∈ D then 0 else cell x y

def bad (A D : List Point) (c : Point) : Bool :=
  let g := paint A D
  decide (0 < g c.1 c.2 ∧ 4 < around (fun i j => g (c.1+i-1) (c.2+j-1)))

def centres (A : List Point) := A.flatMap fun p => Probe.box p 1

def fresh (X : List Point) (b : Nat) (p : Point) :=
  decide (p ∉ X ∧ cell p.1 p.2 = b)

def edge (q p : Point) : Bool :=
  decide (p.1 ≤ q.1+2 ∧ q.1 ≤ p.1+2 ∧ p.2 ≤ q.2+2 ∧ q.2 ≤ p.2+2)

/-- Prefer a singleton with at most one current neighbour. -/
def focus (A D : List Point) :=
  match D.find? (fun q => decide ((A.filter (edge q)).length ≤ 1)) with
  | some q => [q]
  | none => D

def zone (A F : List Point) := A.filter fun p => F.any fun q => edge q p

def safe (p : Point) := decide (2 ≤ p.1 ∧ 2 ≤ p.2)

def search (b : Nat) : Nat → List Point → List Point → Bool
  | 0, _, _ => false
  | fuel+1, A, D =>
    if (A ++ D).all safe then
      match (centres A).find? (bad A D) with
      | some c =>
        if b ≤ D.length then true
        else ((Probe.box c 1).filter (fresh D 1)).all fun q => search b fuel A (q::D)
      | none =>
        let F := focus A D
        if 0 < F.length ∧ (zone A F).length ≤ F.length then
          (F.flatMap (fun q => Probe.box q 2) |>.eraseDups |>.filter (fresh A 0)).all
            fun p => search b fuel (p::A) D
        else false
    else false

def root (i : Fin 12) (j : Fin 10) := Wing.step (sample i j) 2

def check (b : Nat) (i : Fin 12) (j : Fin 10) : Bool :=
  if exception ((i.val:Int)-3) j.val then search b (2*b+1) [root i j] [] else true

end GuardStrips.SquareHall.RigidCut.Cluster
