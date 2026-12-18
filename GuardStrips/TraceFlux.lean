import GuardStrips.Pressure
import GuardStrips.TraceSum

/-! # From a local certificate to a global cost lower bound

Sum the first divergence along a full vertical cycle and compare
every column to a fixed column, charging both routes around the
torus. The trace inequality controls the sum of the two means. -/
namespace GuardStrips.Pressure.Trace
open Rigid
variable {m : Nat} {a b : Surface}

theorem mass_add (m : Nat) (a b : Surface) :
    mass m (fun i j => a i j + b i j) = mass m a + mass m b := by
  unfold mass col
  simp only [add]

theorem mass_mul (m : Nat) (c : Int) (a : Surface) :
    mass m (fun i j => c * a i j) = c * mass m a := by
  unfold mass col
  simp only [mul]

theorem mass_le (h : ∀ i j, a i j ≤ b i j) : mass m a ≤ mass m b :=
  mono (fun j _ => mono (fun i _ => h i j))

theorem line (v : ∀ j, b m j = b 0 j) (j : Nat) :
    col m (div a b) j = col m a (j+1) - col m a j := by
  have h : (fun i => div a b i j) =
      (fun i => (a i (j+1) - a i j) + (b (i+1) j - b i j)) := by
    funext i; unfold div; omega
  unfold col
  rw [h,add,sub,telescoping m (fun i => b i j),v]
  omega

theorem ends (v : ∀ i, a i m = a i 0) : col m a m = col m a 0 := by
  unfold col; simp only [v]

theorem divergence (h : ∀ i, a i m = a i 0) (v : ∀ j, b m j = b 0 j) :
    mass m (div a b) = 0 := by
  change acc m (fun j => col m (div a b) j) = 0
  simp only [line v, telescoping m (col m a), ends h, Int.sub_self]

def volume (m : Nat) (g : Grid) := (total m m (cost g) : Int)

theorem volume_symm (g : Grid) : volume m (trans g) = volume m g := by
  have h (i j : Nat) : cost (trans g) i j = cost g j i :=
    Nat.add_comm _ _
  unfold volume
  rw [← nat_mass,← nat_mass]
  exact Eq.trans (congrArg (mass m) (show (fun i j => (cost (trans g) i j : Int)) =
    flip (fun i j => (cost g i j : Int)) from funext fun i => funext fun j =>
      congrArg Int.ofNat (h i j))) (transpose _ _)

variable {g : Grid} {e : Certificate}

theorem a_end (px : PX g m) (i : Nat) : A e g i m = A e g i 0 := by
  have t : PY (trans g) m := fun u v => px v u
  exact congrArg e.a (by simpa only [Nat.zero_add] using window_py t 0 i)

theorem b_end (py : PY g m) (j : Nat) : B e g m j = B e g 0 j :=
  congrArg e.b (by simpa only [Nat.zero_add] using window_py py 0 j)

structure Bounds (e : Certificate) : Prop where
  law : ∀ {g : Grid}, Binary g → Law g → Law (trans g) → ∀ i j,
    -(3857*(cost g i j : Int)) ≤ div (A e g) (B e g) i j ∧
    div (A e g) (B e g) i j ≤ 3857*(cost g i j : Int) ∧
    A e g i j + A e (trans g) j i ≤
      div (C e g) (D e g) i j + 1798*(cost g i j : Int)

theorem across (h : Bounds e) (bin : Binary g) (ok : Law g) (t : Law (trans g))
    (px : PX g (m+1)) (py : PY g (m+1)) :
    (m:Int)*(2*col (m+1) (A e g) m - 3857*volume (m+1) g) ≤ 2*acc m (col (m+1) (A e g)) := by
  let q := fun i j => 3857*(cost g i j:Int)
  have dif (j : Nat) :
      -col (m+1) q j ≤ col (m+1) (A e g) (j+1) - col (m+1) (A e g) j ∧
      col (m+1) (A e g) (j+1) - col (m+1) (A e g) j ≤ col (m+1) q j := by
    rw [← line (b:=B e g) (b_end py)]
    refine ⟨?_,mono (fun i _ => (h.law bin ok t i j).2.1)⟩
    have low : acc (m+1) (fun i => 0-q i j) ≤ col (m+1) (div (A e g) (B e g)) j := by
      apply mono
      intro i _
      simpa only [Int.zero_sub,q] using (h.law bin ok t i j).1
    rw [sub,const,Int.mul_zero] at low
    simpa only [col,Int.zero_sub] using low
  rw [← const,← mul]
  apply mono
  intro j hj
  have u := oscillation (ends (a_end px)) dif m j (by omega) (by omega)
  have d : acc (m+1) (col (m+1) q) = 3857*volume (m+1) g := by
    change mass (m+1) (fun i j => 3857*(cost g i j:Int)) = _
    rw [mass_mul (m+1) _ (fun i j => (cost g i j:Int)),nat_mass]
    rfl
  rw [d] at u
  omega

theorem mean (h : Bounds e) (bin : Binary g) (ok : Law g) (t : Law (trans g))
    (px : PX g m) (py : PY g m) :
    mass m (A e g) + mass m (A e (trans g)) ≤ 1798*volume m g := by
  have b : PY (trans g) m := fun i j => px j i
  have s : ∀ i, C e g i m = C e g i 0 :=
    fun i => congrArg e.c (by simpa only [Nat.zero_add] using window_py b 0 i)
  have r : ∀ j, D e g m j = D e g 0 j :=
    fun j => congrArg e.d (by simpa only [Nat.zero_add] using window_py py 0 j)
  have z := mass_le (m:=m) (fun i j => (h.law bin ok t i j).2.2)
  rw [mass_add,mass_add,divergence s r,Int.zero_add,
    mass_mul m _ (fun i j => (cost g i j:Int)),nat_mass] at z
  rw [← transpose m (A e (trans g))]
  exact z

/-- Leave the anchor itself out of the error sum. The resulting spare
column pays for the entire trace error since 1798 < 3857. -/
theorem pressure (h : Bounds e) (bin : Binary g) (ok : Law g) (t : Law (trans g))
    (px : PX g (m+1)) (py : PY g (m+1)) {b : Int}
    (x : b ≤ col (m+1) (A e g) m) (y : b ≤ col (m+1) (A e (trans g)) m) :
    2*b ≤ 3857*volume (m+1) g := by
  have v : Binary (trans g) := fun i j => bin j i
  have pt : PX (trans g) (m+1) := fun i j => py j i
  have qt : PY (trans g) (m+1) := fun i j => px j i
  have d := across h bin ok t px py
  have k := across h v t ok pt qt
  rw [volume_symm] at k
  have z := mean h bin ok t px py
  unfold mass at z
  rw [step,step] at z
  apply Int.le_of_not_gt
  intro no
  have l : 0 ≤ (m:Int)*(2*col (m+1) (A e g) m - 3857*volume (m+1) g) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  have q : 0 ≤ (m:Int)*(2*col (m+1) (A e (trans g)) m - 3857*volume (m+1) g) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  have nn : 0 ≤ volume (m+1) g := Int.natCast_nonneg _
  omega

end GuardStrips.Pressure.Trace
