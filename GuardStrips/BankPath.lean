import GuardStrips.BankComponents

/-! The right-bank connection in an obstruction is an actual finite
walk, not just equality under a chosen colouring. -/
namespace GuardStrips.SquareHall.Bank
open Rings Hall Wing Bridge
variable {n : Nat} {f : Field} {Q : Point → Prop}

/-- Undirected finite reachability in the right-bank graph of Q. -/
inductive Link (n : Nat) (f : Field) (Q : Point → Prop) : Point → Point → Prop
  | refl (p) : Link n f Q p p
  | edge {p z} : p ∈ requests n f → east n Q p → z ∈ minus n f → close p z → Link n f Q p z
  | symm {p z} : Link n f Q p z → Link n f Q z p
  | trans {p z u} : Link n f Q p z → Link n f Q z u → Link n f Q p u

private noncomputable def rep (P : Point → Prop) : Point := by
  classical
  exact if e : ∃ x, P x then Classical.choose e else (0,0)

private theorem spec {P : Point → Prop} {x : Point} (a : P x) : P (rep P) := by
  rw [rep,dite_eq_left (show ∃ x,P x from ⟨x,a⟩)]
  exact Classical.choose_spec _

private theorem enc {p z : Point} (a : p ∈ cells n) (b : z ∈ cells n)
    (e : p.1*n+p.2=z.1*n+z.2) : p=z := by
  have h := (cells_mem.mp a).2
  have k := (cells_mem.mp b).2
  have eq : p.1=z.1 := by
    rcases Nat.lt_trichotomy p.1 z.1 with l|l|l
    · have m := Nat.mul_le_mul_right n (show p.1+1≤z.1 from l)
      rw [Nat.succ_mul] at m;omega
    · exact l
    · have m := Nat.mul_le_mul_right n (show z.1+1≤p.1 from l)
      rw [Nat.succ_mul] at m;omega
  rw [eq] at e
  exact Prod.ext eq (Nat.add_left_cancel e)

theorem linked (hn : 20≤n) (ok : legal n f) (fee : Fee n f)
    (bad : count (minus n f) (near (requests n f) close Q) < count (requests n f) Q)
    (empty : ∀ p ∈ requests n f, Q p → ¬core n p) :
    ∃ q ∈ minus n f, ∃ z ∈ minus n f,
      ordinary n f Q q ∧ ordinary n f Q z ∧ Link n f Q q z ∧ q≠z := by
  let P := fun p z => z ∈ cells n ∧ Link n f Q p z
  let u := fun p => rep (P p)
  let c := fun p => (u p).1*n+(u p).2
  have color : Coloring n f Q c := by
    intro p m t z h a
    have l : Link n f Q p z := .edge m t h a
    have e : P p = P z := by
      funext y
      exact propext ⟨fun ⟨b,d⟩ => ⟨b,l.symm.trans d⟩,fun ⟨b,d⟩ => ⟨b,l.trans d⟩⟩
    unfold c u
    rw [e]
  obtain ⟨q,m,z,h,a,b,e,d⟩ := collision hn ok fee color bad empty
  have law (x : Point) (r : x ∈ minus n f) : P x (u x) :=
    spec (P:=P x) (x:=x) ⟨change_mem (List.mem_append.mpr (.inr r)),.refl _⟩
  have v := (law q m).2
  rw [enc (law q m).1 (law z h).1 e] at v
  exact ⟨q,m,z,h,a,b,v.trans (law z h).2.symm,d⟩

end GuardStrips.SquareHall.Bank
