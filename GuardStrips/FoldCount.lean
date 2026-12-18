import GuardStrips.FoldCredit

/-! # Cumulative lower bound for one folded edit

Each overlay can cost at most the raw hole count. Between the two
collars it also contributes all selected insertions and the saving
from each hole already vacant. No intermediate legality is needed. -/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1000000

theorem binary {n N k i : Nat} {f : Field} {s : Point → Prop} (hn : 20≤N)
    (x y : Nat) (hx : x<N) (hy : y<N) : stack n N k f s i x y ≤ 1 := by
  induction i with
  | zero =>
    rw [stack]
    exact bit (BandRepair.repaired_legal N hn) hx hy
  | succ i ih =>
    rw [stack]
    exact overlay_bit ih

private def middle (n k i : Nat) := min i (4*k-4*n) - 4*n

private theorem cumulative {n N k i : Nat} {f : Field} {s : Point → Prop}
    (hn : 20≤n) (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (uniq : Unique n f s) (lim : i≤4*k) :
    total N (reference N) + middle n k i *
        (count (plus n f) s + count (minus n f) (credit n f)) ≤
      total N (stack n N k f s i) + i*(minus n f).length := by
  induction i with
  | zero => simp [middle,stack]
  | succ i ih =>
    have li : i < 4*k := lim
    have prev := ih (by omega)
    have enough : n+20*(i/4)+1≤N := by omega
    have step : total N (stack n N k f s i) +
          count (plus n f) (live n k i s) +
          count (minus n f) (live n k i (credit n f)) ≤
        total N (stack n N k f s (i+1)) + (minus n f).length := by
      rw [stack]
      apply gain (binary (by omega)) (inj enough)
      · intro a ma
        exact (agreed enough odd (supp a ma) (show close a a by unfold close;omega)).1
      · exact fun _ => vacant big odd supp uniq li
      · exact fun _ mp h => saved big odd supp li mp h.1 h.2.2
    rw [Nat.succ_mul]
    by_cases active : n ≤ i/4 ∧ i/4+n < k
    · have select_eq (u : Point → Prop) : live n k i u = u := by
        funext p
        exact propext ⟨fun h => h.2.2,fun h => ⟨active.1,active.2,h⟩⟩
      have next : middle n k (i+1) = middle n k i + 1 := by unfold middle;omega
      rw [select_eq,select_eq] at step
      rw [next,Nat.succ_mul]
      omega
    · have next : middle n k (i+1) = middle n k i := by unfold middle;omega
      rw [next]
      omega

theorem profit {n N k : Nat} {f : Field} {s : Point → Prop}
    (hn : 20≤n) (big : n+20*k+1≤N) (odd : N%2=1)
    (supp : ∀ p ∈ changeSet n f (reference n), NW n p) (uniq : Unique n f s) :
    total N (reference N) + (4*k-8*n) *
        (count (plus n f) s + count (minus n f) (credit n f)) ≤
      total N (stack n N k f s (4*k)) + 4*k*(minus n f).length := by
  have c := cumulative hn big odd supp uniq (Nat.le_refl (4*k))
  rw [show middle n k (4*k) = 4*k-8*n by unfold middle;omega] at c
  exact c

end GuardStrips.SquareHall.Fold
