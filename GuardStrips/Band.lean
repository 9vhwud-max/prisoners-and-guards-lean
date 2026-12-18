import GuardStrips.BandCert

/-! Surface tension in the nine-offset diagonal model.

The local automaton allows every nine-bit word on every layer of a
corner, not only the ten masks in the construction. Phases are free on
each pair of alternating arms. We prove an amortized bound on every path,
including a separate charge for exempt blocks. Geometric applications
use the shell decomposition stated explicitly in the paper.
-/

namespace GuardStrips.Band

attribute [local irreducible] phi initial pass run read
set_option maxRecDepth 3000

theorem accept_pass (p : Phase) (a b : M) : Accept (read (pass p) a b) (phi a b) := by
  have t : testPhase p = true := by
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 p with rfl|rfl|rfl|rfl
    · exact phase0
    · exact phase1
    · exact phase2
    · exact phase3
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t a
    (List.mem_finRange a)) b (List.mem_finRange b))

def Fits (p : Phase) (a b c d e f g : M) : Prop :=
  allowed p 1 a b c ∧ allowed p 2 b c d ∧ allowed p 3 c d e ∧
  allowed p 4 d e f ∧ allowed p 5 e f g

instance (p : Phase) (a b c d e f g : M) : Decidable (Fits p a b c d e f g) := by
  unfold Fits; infer_instance

def mass (a b c d e : M) := pop a + pop b + pop c + pop d + pop e

/-- The next two masks are shared, not counted twice. -/
theorem bellman {p : Phase} {a b c d e f g : M}
    (h : Fits p a b c d e f g) :
    phi a b + 2 * mass a b c d e ≤ 53 + phi f g := by
  have seed : Reaches (phi a b) (read initial a b) := by
    rw [initial,read_tab]
    exact ⟨_,_,rfl,Nat.le_refl _⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have v := extend (extend (extend (extend (extend seed h1) h2) h3) h4) h5
  obtain ⟨s,u,eq,le⟩ := v
  have bound := accept_pass p f g
  unfold pass at bound
  rw [eq] at bound
  change s ≤ phi f g + 53 at bound
  unfold mass
  omega

/-- Each constructor prepends five layers. An exception still has only
45 cells but needs no local inequalities. -/
inductive Chain : Nat → M → M → Nat → Nat → Prop where
  | nil (a b : M) : Chain 0 a b 0 0
  | step {k r s : Nat} {a b c d e f g : M} {p : Phase} :
      Fits p a b c d e f g → Chain k f g s r →
      Chain (k+1) a b (mass a b c d e + s) r
  | skip {k r s : Nat} {a b f g : M} {v : Nat} :
      v ≤ 45 → Chain k f g s r → Chain (k+1) a b (v+s) (r+1)

theorem chain_bound {k a b s r} (h : Chain k a b s r) :
    phi a b + 2*s ≤ 53*k + 5 + 42*r := by
  induction h with
  | nil a b => simpa using phi_le a b
  | step h _ ih => have := bellman h; omega
  | @skip k r s a b f g v small _ ih =>
    have := phi_le a b
    omega

/-- Extremality of the cycle, checked with the actual stencil. -/
theorem tight_cycle :
    Fits 0 223 288 255 458 21 511 160 ∧
    Fits 3 511 160 415 373 170 223 288 ∧
    mass 223 288 255 458 21 + mass 511 160 415 373 170 = 53 := by
  native_decide

theorem attain (q : Nat) : Chain (2*q) 223 288 (53*q) 0 := by
  induction q with
  | zero => exact .nil _ _
  | succ q ih =>
    have h := Chain.step tight_cycle.1 (Chain.step tight_cycle.2.1 ih)
    rw [← Nat.add_assoc, tight_cycle.2.2, Nat.add_comm 53] at h
    rw [Nat.mul_succ, Nat.mul_succ 53]
    exact h

/-- Four straight arms in each block of five layers. The first arm
length at side n is n-10, then n-12, ..., n-18. The two alternating
ones have opposite starting parities and together contribute n-17. -/
def arms (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => arms s k + (12*(s+10*(k+1))-164)

theorem arms_count (s k : Nat) (hs : 20 ≤ s) :
    arms s k + 104*k = 12*s*k + 60*k^2 := by
  induction k with
  | zero => simp [arms]
  | succ k ih =>
    have a : 164 ≤ 12*(s+10*(k+1)) := by omega
    rw [arms]
    have b : 12*s*(k+1)+60*(k+1)^2 = (12*s*k+60*k^2)+12*s+120*k+60 := by grind
    omega

def Track (k s r : Nat) : Prop := ∃ a b, Chain k a b s r

theorem track_bound {k s r} (h : Track k s r) : 2*s ≤ 53*k+5+42*r := by
  obtain ⟨_,_,h⟩ := h
  have := chain_bound h
  omega

/-- Relaxed cap on a population P. The four tracks are completely
independent; no periodicity or equality between corners is assumed. -/
def Covered (n P r : Nat) : Prop :=
  ∃ s k a b c d i j l m : Nat, 20 ≤ s ∧ s < 30 ∧ n = s + 10*k ∧
    Track k a i ∧ Track k b j ∧ Track k c l ∧ Track k d m ∧ r = i+j+l+m ∧
    P ≤ s^2 + arms s k + a+b+c+d

theorem surface_bound {n P r : Nat} (h : Covered n P r) :
    5*P ≤ 3*n^2+n+1703+105*r := by
  obtain ⟨s,k,a,b,c,d,i,j,l,m,hs,lt,rfl,ha,hb,hc,hd,rfl,h⟩ := h
  have A := track_bound ha
  have B := track_bound hb
  have C := track_bound hc
  have D := track_bound hd
  have E := arms_count s k hs
  have square : 3*(s+10*k)^2 = 3*s^2 + 5*(12*s*k+60*k^2) := by grind
  have small : 2*s^2 ≤ s+1653 := by
    have vv : s*s ≤ 29*s := Nat.mul_le_mul_right s (by omega)
    rw [Nat.pow_two]
    omega
  omega

/-- A converse expressed without real numbers: any surplus past the
threshold forces a proportional number of exceptional corner blocks. -/
theorem escape {n P r extra : Nat} (h : Covered n P r)
    (high : 3*n^2+n+1703+extra ≤ 5*P) : extra ≤ 105*r := by
  have := surface_bound h
  omega

end GuardStrips.Band
