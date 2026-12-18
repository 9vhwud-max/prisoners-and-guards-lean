import GuardStrips.WingHall

/-! # Radius-two tests in packed coordinates

On all quadrants the test is reduced to the same oriented NW halo.
The signed offset is unchanged. Its second argument is the depth of
the nearer side plus the quadrant phase, taken modulo ten.
-/
namespace GuardStrips.SquareHall.Wing
open Rings Normal
set_option maxHeartbeats 1200000

def phase (n : Nat) (p : Point) := min (pack n p).1 (pack n p).2 % 10

def stripe (b : Bool) (p : Point) :=
  if b then Diagonal.stripe p.2 p.1 else Diagonal.stripe p.1 p.2

def haloPoint (p : Point) (i j : Fin 5) : Point := (p.1+i.val-2,p.2+j.val-2)

def sameAt (p q : Point) : Prop :=
  (p.1 ≤ p.2 ↔ q.1 ≤ q.2) ∧ stripe (decide (q.2 < q.1)) q = template q.1 q.2

def subAt (b : Bool) (q : Point) : Prop := stripe b q ≤ template q.1 q.2

instance (p q : Point) : Decidable (sameAt p q) := by unfold sameAt;infer_instance
instance (b : Bool) (q : Point) : Decidable (subAt b q) := by unfold subAt;infer_instance

def sameHalo (p : Point) := ∀ i j : Fin 5, sameAt p (haloPoint p i j)
def subHalo (b : Bool) (p : Point) := ∀ i j : Fin 5, subAt b (haloPoint p i j)

instance (p : Point) : Decidable (sameHalo p) := by unfold sameHalo; infer_instance
instance (b : Bool) (p : Point) : Decidable (subHalo b p) := by unfold subHalo;infer_instance

variable {n : Nat} {p q : Point}

theorem phase_eq (m : p ∈ cells n) :
    phase n p = (min (level n p.1) (level n p.2) +
      origin n (high n p.1) (high n p.2)) % 10 := by
  rw [phase,pack_eq m]
  simp only [offset,start]
  split <;> split <;> omega

theorem delta_eq (m : p ∈ cells n) :
    delta n p = ((pack n p).1 : Int) - (pack n p).2 := by
  rw [pack_eq m]
  simp only [delta]
  omega

theorem packed_value (m : p ∈ cells n) (s : safe n p) :
    template (pack n p).1 (pack n p).2 = reference n p.1 p.2 := by
  have z := pack_NW m
  unfold NW at z
  rw [← pack_agrees m s,nw_reference (by omega) (by omega)]

theorem phase_zero {f : Field} (m : p ∈ plus n f) (r : regular n p) :
    template (pack n p).1 (pack n p).2 = 0 := by
  rw [packed_value (change_mem (List.mem_append.mpr (.inl m)))
    (safe_of_near r (by unfold close;omega))]
  exact (extras_mem.mp m).2.2.2

private theorem coord {x u : Nat}
    (reg : 12 ≤ level n x ∧ 2*level n x+54 ≤ n) (a : x≤u+2) (b : u≤x+2) :
    high n u = high n x ∧ level n u ≤ level n x+2 ∧ level n x ≤ level n u+2 := by
  unfold level at *
  simp only [high,decide_eq_decide]
  omega

theorem same_offset (r : regular n p) (c : close p q) :
    offset n q = offset n p := by
  simp only [offset,(coord r.1 c.1 c.2.1).1,(coord r.2 c.2.2.1 c.2.2.2).1]

theorem pack_close (m : p ∈ cells n) (r : regular n p) (e : q ∈ cells n) (c : close p q) :
    close (pack n p) (pack n q) := by
  rw [pack_eq m,pack_eq e,same_offset r c]
  have := (coord r.1 c.1 c.2.1).2
  have := (coord r.2 c.2.2.1 c.2.2.2).2
  simp only [close]
  omega

private theorem fill {x : Nat} (reg : 12 ≤ level n x ∧ 2*level n x+54 ≤ n) (i : Fin 5) :
    ∃ u, u<n ∧ x≤u+2 ∧ u≤x+2 ∧ level n u+2 = level n x + i.val := by
  unfold level at *
  by_cases a : 2*x<n
  · exact ⟨x+i.val-2,by omega⟩
  exact ⟨x+2-i.val,by omega⟩

theorem halo_iff (m : p ∈ cells n) (r : regular n p) (A : Point → Prop) :
    (∀ q ∈ cells n, close p q → A (pack n q)) ↔
      ∀ i j : Fin 5, A (haloPoint (pack n p) i j) := by
  constructor
  · intro h i j
    obtain ⟨a,u,l,b,v⟩ := fill r.1 i
    obtain ⟨d,t,z,y,w⟩ := fill r.2 j
    have c : close p (a,d) := ⟨l,b,z,y⟩
    have e : (a,d) ∈ cells n := cells_mem.mpr ⟨u,t⟩
    have eq : haloPoint (pack n p) i j = pack n (a,d) := by
      rw [pack_eq m,pack_eq e,same_offset r c]
      simp only [haloPoint,Prod.mk.injEq]
      omega
    rw [eq]
    exact h _ e c
  · intro h q e c
    have a := pack_close m r e c
    unfold close at a
    let i : Fin 5 := ⟨(pack n q).1+2-(pack n p).1,by omega⟩
    let j : Fin 5 := ⟨(pack n q).2+2-(pack n p).2,by omega⟩
    have eq : haloPoint (pack n p) i j = pack n q := by
      apply Prod.ext <;> simp only [haloPoint,i,j] <;> omega
    rw [← eq]
    exact h i j

theorem send_stripe (m : p ∈ cells n) :
    reference (order n) (send n p).1 (send n p).2 =
      stripe (decide ((pack n p).2 < (pack n p).1)) (pack n p) := by
  have v := (send_far m).1
  unfold NW at v
  rw [nw_reference (by omega) (by omega)]
  simp only [send,push,stripe,decide_eq_true_eq]
  split
  · rw [left_stripe _ _ (by omega),ite_eq_right (by omega)]
    unfold Diagonal.stripe
    rw [show (1+((pack n p).2+20))%2=(1+(pack n p).2)%2 by omega]
  · rw [right_stripe _ _ (by omega),ite_eq_left (by omega)]
    unfold Diagonal.stripe
    rw [show (1+((pack n p).1+20))%2=(1+(pack n p).1)%2 by omega]

theorem movable_iff (m : p ∈ cells n) (r : regular n p) :
    movable n p ↔ sameHalo (pack n p) := by
  unfold sameHalo
  rw [← halo_iff m r (sameAt (pack n p))]
  have local_eq (q : Point) (h : q ∈ cells n) (c : close p q) :
      agrees n q ∧ (delta n p ≤ 0 ↔ delta n q ≤ 0) ↔ sameAt (pack n p) (pack n q) := by
    rw [agrees,send_stripe h,← packed_value h (safe_of_near r c),delta_eq m,delta_eq h]
    unfold sameAt
    constructor <;> rintro ⟨a,b⟩
    · exact ⟨by omega,a⟩
    · exact ⟨b,by omega⟩
  exact ⟨fun a q h c => (local_eq q h c).mp (a.2 q h c),
    fun a => ⟨r,fun q h c => (local_eq q h c).mpr (a q h c)⟩⟩

end GuardStrips.SquareHall.Wing
