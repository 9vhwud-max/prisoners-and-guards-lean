import GuardStrips.TraceFlux
import GuardStrips.PressureProof
import GuardStrips.CostBalance
import GuardStrips.Anchor
import GuardStrips.ExtensionStrict

/-! # A strict improvement in the linear term for unrestricted square boards

No structural assumption, matching or near-optimality hypothesis on f.
The positive lower bound on cost comes from two perpendicular cuts.
-/
namespace GuardStrips.Pressure.Trace
open Rigid
variable {n : Nat} {g : Rigid.Grid} {f : Rings.Field}

theorem anchor (hn : 5 ≤ n) (u : Anchor.HH n g) :
    ((n:Int)-4)*2436 - 6*15428 ≤ col (n+2) (A certificate g) (n+1) := by
  apply anchored (K:=2436) (M:=15428) hn
  · intro i
    have b := (certified.bound (window (trans g) (n+1) i)).1.1
    rw [cert_M] at b
    exact b
  intro i l r
  have b := certified.seam _ (Anchor.masks u l r) (Anchor.edge u l r)
  rw [cert_K] at b
  exact b

theorem cost_floor (hn : 5 ≤ n) (bin : Binary g) (law : Law g)
    (px : PX g (n+2)) (py : PY g (n+2))
    (u : Anchor.HH n g) (v : Anchor.HH n (trans g)) :
    4872*n ≤ 3857*total (n+2) (n+2) (cost g) + 4872*42 := by
  have t : Law (trans g) := Anchor.law_transpose bin law (by omega) px py
  have p := pressure (m:=n+1) (e:=certificate) ⟨@precise⟩ bin law t px py
    (anchor hn u) (anchor hn v)
  change 2 * (((n:Int)-4)*2436 - 6*15428) ≤ 3857*(total (n+2) (n+2) (cost g) : Int) at p
  omega

theorem legal_upper (hn : 2 ≤ n) (hf : Rings.legal n f) :
    39520 * Rings.total n f ≤ 23712*n^2 + 15805*n + 15934 := by
  by_cases small : n < 5
  · have h := Extension.legal_upper_strict hn hf
    omega
  obtain ⟨a,bin,law,px,py,mass,u,v⟩ := Anchor.square hn hf
  have p := cost_floor (by omega) bin law px py u v
  have eq := cost_balance bin (Anchor.plain bin law) (by omega) px py
  rw [mass,Nat.add_mul,Nat.mul_add n n 2,Nat.mul_add 2 n 2] at eq
  rw [Nat.pow_two]
  omega

/-- The linear coefficient is at most 3161/7904, strictly below 2/5. -/
theorem square_upper (n : Nat) (hn : 2 ≤ n) :
    39520 * Digits.square n ≤ 23712*n^2 + 15805*n + 15934 := by
  obtain ⟨f,hf,eq⟩ := (Rings.exact_square n (by omega)).2
  rw [← eq]
  exact legal_upper hn hf

theorem strict (n : Nat) (hn : 5312 ≤ n) :
    5 * Digits.square n < 3*n^2 + 2*n := by
  have := square_upper n (by omega)
  omega

end GuardStrips.Pressure.Trace
