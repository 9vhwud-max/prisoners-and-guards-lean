import GuardStrips.Cost
import GuardStrips.RigidBridge

/-! # Reflections and sums with repeated indices

The reflection acts on the periodic extension. In particular, the
proof does not require a window to fit inside one period. -/
namespace GuardStrips.Pressure.Turn
open Rigid
set_option maxHeartbeats 1200000

def back (n i : Nat) := n-1-i%n

def flipY (n : Nat) (g : Rigid.Grid) : Rigid.Grid := fun i j => g (back n i) j
def flipX (n : Nat) (g : Rigid.Grid) : Rigid.Grid := fun i j => g i (back n j)

variable {n : Nat} {g : Rigid.Grid}

theorem sum_move (f : Nat → Nat) (e : f n = f 0) :
    sum n (fun i => f (i+1)) = sum n f := by
  have step (k : Nat) : sum k (fun i => f (i+1)) + f 0 = sum k f + f k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [sum_step,sum_step k f];omega
  have := step n
  omega

theorem sum_rot (f : Nat → Nat) (e : ∀ i, f (i+n) = f i) (k : Nat) :
    sum n (fun i => f (i+k)) = sum n f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have u := sum_move (n:=n) (fun i => f (i+k))
      (by show f (n+k) = f (0+k);rw [Nat.add_comm n,e,Nat.zero_add])
    simp only [Nat.add_assoc,Nat.add_comm 1 k] at u
    exact u.trans ih

theorem sum_back (n : Nat) (f : Nat → Nat) :
    sum n (fun i => f (back n i)) = sum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have eq : sum n (fun i => f (back (n+1) i)) = sum n (fun i => f (back n i+1)) := by
      apply sum_congr
      intro i hi
      unfold back
      rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show i<n+1 by omega)]
      congr 1
      omega
    have step (k : Nat) : sum k (fun i => f (i+1)) + f 0 = sum k f + f k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [sum_step,sum_step k f];omega
    have last : back (n+1) n = 0 := by unfold back;rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [sum_step,sum_step n f,eq,ih (fun i => f (i+1)),last,step]

theorem sum_flip (n : Nat) (f : Nat → Nat) (k : Nat) :
    sum n (fun i => f (back n (i+k))) = sum n f := by
  rw [sum_rot (fun i => f (back n i)) (n:=n) (by intro i;simp [back]),sum_back]

theorem total_trans (g : Rigid.Grid) (n m : Nat) :
    total n m (trans g) = total m n g := by
  induction n with
  | zero =>
    change 0 = sum m (fun _ => 0)
    induction m with
    | zero => rfl
    | succ m ih => rw [sum_step,←ih]
  | succ n ih =>
    unfold total at ih ⊢
    rw [sum_step,ih]
    simp only [sum_step,sum_add]
    rfl

theorem total_flipY (n : Nat) (g : Rigid.Grid) : total n n (flipY n g) = total n n g :=
  sum_back n (fun i => sum n (g i))

theorem total_flipX (n : Nat) (g : Rigid.Grid) : total n n (flipX n g) = total n n g := by
  unfold total
  apply sum_congr
  exact fun i _ => sum_back n (g i)

theorem shift (hn : 0<n) (f : Nat → Nat) (e : ∀ i, f (i+n) = f i) (i k : Nat) :
    f (back n (i+k) + k) = f (back n i) := by
  have one (j a : Nat) : f (back n (j+1)+1+a) = f (back n j+a) := by
    have h := Nat.mod_lt j hn
    unfold back
    rw [← Nat.mod_add_mod]
    by_cases b : j%n+1 < n
    · rw [Nat.mod_eq_of_lt b]
      congr 1
      omega
    have t : j%n+1 = n := by omega
    rw [t,Nat.mod_self,show n-1-0+1+a = a+n by omega,e]
    congr 1
    omega
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc i k 1,show k+1 = 1+k by omega,← Nat.add_assoc,one,ih]

theorem trans_plain (h : Plain g) : Plain (trans g) := by
  intro i j
  unfold trans
  have := h j i
  omega

theorem flip_plain (hn : 0<n) (h : Plain g) (py : PY g n) : Plain (flipY n g) := by
  intro i j
  have p (d : Nat) := shift hn (fun x => g x d) (fun x => py x d) i 2
  have r (d : Nat) : g (back n (i+2) + 1) d = g (back n (i+1)) d :=
    shift hn (fun x => g x d) (fun x => py x d) (i+1) 1
  have a := h (back n (i+2)) j
  simp only [p,r] at a
  unfold flipY
  omega

theorem flipY_px (n : Nat) (px : PX g n) : PX (flipY n g) n :=
  fun _ j => px _ j

theorem flipY_py (n : Nat) (g : Rigid.Grid) : PY (flipY n g) n := by
  intro i j
  simp [flipY,back]

theorem flipX_px (n : Nat) (g : Rigid.Grid) : PX (flipX n g) n := by
  intro i j
  simp [flipX,back]

theorem flipX_py (n : Nat) (py : PY g n) : PY (flipX n g) n :=
  fun i _ => py i _

theorem flipX_plain (hn : 0<n) (h : Plain g) (px : PX g n) : Plain (flipX n g) :=
  trans_plain (flip_plain (g:=trans g) hn (trans_plain h) (fun i j => px j i))

end GuardStrips.Pressure.Turn
