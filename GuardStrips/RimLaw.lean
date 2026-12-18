import GuardStrips.WedgeBalance
import GuardStrips.SwitchFamily
import GuardStrips.SquareResidual

/-! End-only stability and its asymptotic consequences for ordinary squares.
No hypothesis about the shape of a global optimizer enters rim_stability. -/
namespace GuardStrips.Arms
open Rings Band

/-- Charges 65 per missing end occupant and 5 per extra one in 5P.
The independent nonnegative terms on the left can be kept for stability. -/
theorem rim_stability (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    10*total n f + 5*under n f + 10*credits n f p ≤
    6*n^2+2*n+1496+130*amount n (missing n f p)+10*amount n (extra n f p) := by
  have := compensated n hn f ok p
  have := over_legal n hn f ok
  have := edge_breaks n hn f ok p
  omega

theorem rim_upper (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f) (p : Plan) :
    5*total n f ≤ 3*n^2+n+748+65*edgeDistance n f p := by
  have := rim_stability n hn f ok p
  unfold edgeDistance
  omega

theorem escape_rim (n : Nat) (hn : 20 ≤ n) (f : Field) (ok : legal n f)
    (gain : Nat) (high : 3*n^2+n+748+gain ≤ 5*total n f) (p : Plan) :
    gain + 5*credits n f p ≤ 65*amount n (missing n f p)+5*amount n (extra n f p) := by
  have := rim_stability n hn f ok p
  omega

/-- A uniform bound for the restricted maximum; a true maximum exists. -/
theorem rim_maximum (n r : Nat) (hn : 20 ≤ n) :
    ∃ s, BestAt edgeDistance n r s ∧ 3*n^2+n ≤ 5*s+34 ∧ 5*s ≤ 3*n^2+n+748+65*r := by
  obtain ⟨s,h⟩ := best_exists edge_includes n r hn
  obtain ⟨f,ok,⟨p,d⟩,lo⟩ := straight_lower n hn
  have low := h.2 f p ok (by rw [edge_includes n f p hn ok d]; omega)
  obtain ⟨g,q,hg,c,e⟩ := h.1
  have := rim_upper n hn g hg q
  exact ⟨s,h,by omega,by omega⟩

theorem rim_fifth (r : Nat → Nat) (hr : Small r) :
    ∃ S, (∀ n, 20 ≤ n → BestAt edgeDistance n (r n) (S n)) ∧ Fifth S :=
  best_fifth edge_includes 748 65 rim_upper r hr

/-- The original sufficient condition, now entirely on actual boards. -/
theorem fifth_from_distance (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (opt : ∀ n, 20 ≤ n → total n (F n) = Digits.square n)
    (d : Small (fun n => distance n (F n) (p n))) : Fifth Digits.square := by
  apply fifth_from_optimal F p ok opt
  exact small_dom d 0 1 (fun n hn => by simpa using edge_le n (F n) (ok n hn) (p n))

/-- Conditional only: even an o(n)-loss sequence suffices. -/
theorem fifth_from_rim (F : Nat → Field) (p : Nat → Plan)
    (ok : ∀ n, 20 ≤ n → legal n (F n))
    (loss : Small (fun n => Digits.square n - total n (F n)))
    (e : Small (fun n => edgeDistance n (F n) (p n))) : Fifth Digits.square :=
  fifth_from_unpaid F p ok (small_dom e 52 26
    (fun n hn => unpaid_le n hn (F n) (ok n hn) (p n))) loss

/-- Even the best rim-perfect layout can beat each switch word by at
most 156 occupants. This is *not* a statement about unrestricted optima. -/
theorem switch_gap (n m : Nat) (hn : 20*m+60 ≤ n) (s : Nat)
    (opt : BestAt edgeDistance n 0 s) (i : Fin (2^(m*m))) :
    total n (Switch.layout n m i) ≤ s ∧ s ≤ total n (Switch.layout n m i)+156 := by
  obtain ⟨f,p,hf,zero,e⟩ := opt.1
  have := rim_upper n (by omega) f hf p
  obtain ⟨h,ed,score⟩ := (Switch.family n m hn).1 i
  have := Corner.adjustment_le n
  exact ⟨opt.2 _ _ h (Nat.le_of_eq ed),by omega⟩

end GuardStrips.Arms
