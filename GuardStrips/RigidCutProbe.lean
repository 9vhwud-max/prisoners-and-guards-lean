import GuardStrips.RigidCutBanks

/-! # Small-deletion obstruction at every exceptional request

A probe inserts one, two or three requests and removes at most three
template sites. It only tests centres within one step of a request. -/
namespace GuardStrips.SquareHall.RigidCut.Probe
open Rings Wing

def box (p : Point) (k : Nat) : List Point :=
  (cells (2*k+1)).map fun u => (p.1+u.1-k,p.2+u.2-k)

def holesAt (p : Point) (k : Nat) :=
  (box p k).filter fun q => decide (template q.1 q.2 = 1)

def edit (p z w q r s : Point) : Field := fun x y =>
  if (x,y)=p ∨ (x,y)=z ∨ (x,y)=w then 1
  else if (x,y)=q ∨ (x,y)=r ∨ (x,y)=s then 0
  else template x y

def pass (g : Field) (v : Point) : Bool :=
  (box v 1).all fun c =>
    decide (g c.1 c.2=0 ∨ around (fun i j => g (c.1+i-1) (c.2+j-1)) ≤ 4)

def peers (p q r s : Point) := (box p 4).filter fun z =>
  decide (z≠p ∧ template z.1 z.2=0) &&
    pass (edit p z z q r s) z && pass (edit p z z q r s) p

def block (p q r s : Point) : Bool :=
  if pass (edit p p p q r s) p then
    let P := peers p q r s
    P.all fun z => P.all fun w =>
      let g := edit p z w q r s
      decide (z=w) || !(pass g p && pass g z && pass g w)
  else true

def check (i : Fin 12) (j : Fin 10) : Bool :=
  let p := sample i j
  if exception ((i.val:Int)-3) j.val then
    let h := holesAt p 2
    let k := holesAt p 6
    h.all fun q => !(pass (edit p p p q q q) p) &&
      h.all fun r => k.all fun s => block p q r s
  else true

theorem certified : ∀ i j, check i j = true := by native_decide

end GuardStrips.SquareHall.RigidCut.Probe
