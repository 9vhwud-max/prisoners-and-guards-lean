import GuardStrips.FoldLaw

/-! # A failed folded window has a six-site witness

We keep the centre and five occupied neighbour positions. Lists count
positions with multiplicity so the argument needs no coordinate lower
bound, even when natural-number subtraction identifies two positions.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall

private def mass (g : Field) : List Point → Nat
  | [] => 0
  | p :: ps => g p.1 p.2 + mass g ps

private theorem retain {g : Field} (bin : ∀ x y, g x y ≤ 1)
    (ps : List Point) (k : Nat) (h : k ≤ mass g ps) :
    ∃ xs : List Point, xs.length ≤ k ∧
      ∀ f : Field, (∀ p ∈ xs, g p.1 p.2 ≤ f p.1 p.2) → k ≤ mass f ps := by
  induction ps generalizing k with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ => h⟩
  | cons p ps ih =>
    rw [mass] at h
    by_cases e : k ≤ mass g ps
    · obtain ⟨xs,l,u⟩ := ih k e
      refine ⟨xs,l,?_⟩
      intro f m
      rw [mass]
      have := u f m
      omega
    have one := bin p.1 p.2
    obtain ⟨xs,l,u⟩ := ih (k-1) (by omega)
    refine ⟨p::xs,by rw [List.length_cons];omega,?_⟩
    intro f m
    have tail := u f (fun a ma => m a (List.mem_cons_of_mem _ ma))
    have head := m p List.mem_cons_self
    rw [mass]
    omega

private def ring (z : Point) : List Point :=
  let atSite := fun i j => (z.1+i-1,z.2+j-1)
  [atSite 0 0,atSite 1 0,atSite 2 0,atSite 0 1,atSite 2 1,
    atSite 0 2,atSite 1 2,atSite 2 2]

private theorem check_iff (f : Field) (z : Point) :
    check f z ↔ f z.1 z.2 = 0 ∨ (f z.1 z.2 = 1 ∧ 2 * mass f (ring z) ≤ 8) := by
  simp only [check,test,around,ring,mass,Nat.add_zero,Nat.add_assoc,Nat.add_sub_cancel]

theorem six {g : Field} {z : Point} (bin : ∀ x y, g x y ≤ 1) (bad : ¬check g z) :
    ∃ xs : List Point, xs.length ≤ 6 ∧
      ∀ f : Field, (∀ p ∈ xs, g p.1 p.2 ≤ f p.1 p.2) → ¬check f z := by
  rw [check_iff] at bad
  have := bin z.1 z.2
  obtain ⟨xs,l,h⟩ := retain bin (ring z) 5 (by omega)
  refine ⟨z::xs,by rw [List.length_cons];omega,?_⟩
  intro f m
  have tail := h f (fun a ma => m a (List.mem_cons_of_mem _ ma))
  have head := m z List.mem_cons_self
  rw [check_iff]
  omega

end GuardStrips.SquareHall.Fold
