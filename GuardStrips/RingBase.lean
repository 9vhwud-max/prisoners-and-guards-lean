import GuardStrips.RingLocal

namespace GuardStrips.Rings

def auditSquare (cut : Bool) (n : Nat) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y => decide (safe cut n x y)

def auditBelow (m : Nat) : Bool :=
  (List.range m).all fun n => auditSquare true n && auditSquare false n

-- Divide the enumeration into sizes so kernel reduction can release
-- intermediate terms. No compiled decision oracle is used.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem extend (n : Nat) (old : auditBelow n = true)
    (outer : auditSquare true n = true) (inner : auditSquare false n = true) :
    auditBelow (n+1) = true := by
  unfold auditBelow at *
  rw [List.range_succ]
  simp [old, outer, inner]

private theorem base0 : auditBelow 0 = true := by rfl
private theorem base1 : auditBelow 1 = true :=
  extend 0 base0 (by decide +kernel) (by decide +kernel)
private theorem base2 : auditBelow 2 = true :=
  extend 1 base1 (by decide +kernel) (by decide +kernel)
private theorem base3 : auditBelow 3 = true :=
  extend 2 base2 (by decide +kernel) (by decide +kernel)
private theorem base4 : auditBelow 4 = true :=
  extend 3 base3 (by decide +kernel) (by decide +kernel)
private theorem base5 : auditBelow 5 = true :=
  extend 4 base4 (by decide +kernel) (by decide +kernel)
private theorem base6 : auditBelow 6 = true :=
  extend 5 base5 (by decide +kernel) (by decide +kernel)
private theorem base7 : auditBelow 7 = true :=
  extend 6 base6 (by decide +kernel) (by decide +kernel)
private theorem base8 : auditBelow 8 = true :=
  extend 7 base7 (by decide +kernel) (by decide +kernel)
private theorem base9 : auditBelow 9 = true :=
  extend 8 base8 (by decide +kernel) (by decide +kernel)
private theorem base10 : auditBelow 10 = true :=
  extend 9 base9 (by decide +kernel) (by decide +kernel)
private theorem base11 : auditBelow 11 = true :=
  extend 10 base10 (by decide +kernel) (by decide +kernel)
private theorem base12 : auditBelow 12 = true :=
  extend 11 base11 (by decide +kernel) (by decide +kernel)
private theorem base13 : auditBelow 13 = true :=
  extend 12 base12 (by decide +kernel) (by decide +kernel)
private theorem base14 : auditBelow 14 = true :=
  extend 13 base13 (by decide +kernel) (by decide +kernel)
private theorem base15 : auditBelow 15 = true :=
  extend 14 base14 (by decide +kernel) (by decide +kernel)
private theorem base16 : auditBelow 16 = true :=
  extend 15 base15 (by decide +kernel) (by decide +kernel)
private theorem base17 : auditBelow 17 = true :=
  extend 16 base16 (by decide +kernel) (by decide +kernel)
private theorem base18 : auditBelow 18 = true :=
  extend 17 base17 (by decide +kernel) (by decide +kernel)
private theorem base19 : auditBelow 19 = true :=
  extend 18 base18 (by decide +kernel) (by decide +kernel)
private theorem base20 : auditBelow 20 = true :=
  extend 19 base19 (by decide +kernel) (by decide +kernel)
private theorem base21 : auditBelow 21 = true :=
  extend 20 base20 (by decide +kernel) (by decide +kernel)
private theorem base22 : auditBelow 22 = true :=
  extend 21 base21 (by decide +kernel) (by decide +kernel)
private theorem base23 : auditBelow 23 = true :=
  extend 22 base22 (by decide +kernel) (by decide +kernel)
private theorem base24 : auditBelow 24 = true :=
  extend 23 base23 (by decide +kernel) (by decide +kernel)
private theorem base25 : auditBelow 25 = true :=
  extend 24 base24 (by decide +kernel) (by decide +kernel)
private theorem base26 : auditBelow 26 = true :=
  extend 25 base25 (by decide +kernel) (by decide +kernel)
private theorem base27 : auditBelow 27 = true :=
  extend 26 base26 (by decide +kernel) (by decide +kernel)
private theorem base28 : auditBelow 28 = true :=
  extend 27 base27 (by decide +kernel) (by decide +kernel)
private theorem base29 : auditBelow 29 = true :=
  extend 28 base28 (by decide +kernel) (by decide +kernel)
private theorem base30 : auditBelow 30 = true :=
  extend 29 base29 (by decide +kernel) (by decide +kernel)
private theorem base31 : auditBelow 31 = true :=
  extend 30 base30 (by decide +kernel) (by decide +kernel)
private theorem base32 : auditBelow 32 = true :=
  extend 31 base31 (by decide +kernel) (by decide +kernel)
private theorem base33 : auditBelow 33 = true :=
  extend 32 base32 (by decide +kernel) (by decide +kernel)
theorem audit_ok : auditBelow 34 = true :=
  extend 33 base33 (by decide +kernel) (by decide +kernel)

theorem safe_below {n x y : Nat} (cut : Bool) (hn : n < 34) (hx : x < n) (hy : y < n) :
    safe cut n x y := by
  have h := audit_ok
  simp only [auditBelow, auditSquare, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq] at h
  cases cut
  · exact (h n hn).2 x hx y hy
  · exact (h n hn).1 x hx y hy

end GuardStrips.Rings
