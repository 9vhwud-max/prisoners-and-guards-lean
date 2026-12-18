import GuardStrips.ThawLock
import GuardStrips.ForkExample

/-! # A finite two-lock example

The two shared holes survive *every* pair of legal restorations and
are connected through the unique positive bank addition. Thus the
local obstruction from ThawLock alone does not imply a Hall failure.
-/
namespace GuardStrips.SquareHall.ThawExample
open Rings Hall Wing Bridge RigidCut Thaw ForkExample
set_option maxHeartbeats 1400000
variable {U V : Point → Prop} {s : Point}

abbrev allQ : Point → Prop := fun _ => True

private theorem bank_r : banks 120 r := Or.inr (by decide +kernel)
private theorem belt_p : belt 120 p := by unfold belt; decide +kernel
private theorem not_p : ¬banks 120 p := by unfold banks; decide +kernel
private theorem not_r : ¬belt 120 r := by unfold belt; decide +kernel

private theorem eligible (h : s=q ∨ s=t) :
    s ∈ minus 120 f ∧ Ledge.flank 120 s ∧ ¬Bank.rare 120 s := by
  rw [ForkExample.holes]
  rcases h with rfl|rfl <;> unfold Ledge.flank Bank.rare <;> decide +kernel

private theorem bank_one (h : s=q ∨ s=t) : activeBank 120 f allQ s :=
  ⟨r,by rw [req];simp,⟨bank_r,trivial⟩,(live h).2⟩

private theorem belt_one (h : s=q ∨ s=t) : activeBelt 120 f allQ s :=
  ⟨(eligible h).2.1,p,by rw [req];simp,⟨belt_p,trivial⟩,(live h).1⟩

theorem shared_iff : shared 120 f allQ s ↔ s=q ∨ s=t := by
  constructor
  · rintro ⟨m,⟨⟨x,hx,⟨a,_⟩,u⟩,_,y,hy,⟨b,_⟩,v⟩,_⟩
    rw [req] at hx hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    have er : x=r := hx.resolve_left (fun e => not_p (e ▸ a))
    have ep : y=p := hy.resolve_right (fun e => not_r (e ▸ b))
    subst x
    subst y
    have l := active_close u
    have k := active_close v
    rw [ForkExample.holes] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with e|e|e|e|e|e
    · subst s; exact False.elim ((by unfold close;decide +kernel : ¬close r (22,14)) l)
    · exact .inl e
    · subst s; exact False.elim ((by unfold close;decide +kernel : ¬close p (27,15)) k)
    · subst s; exact False.elim ((by unfold close;decide +kernel : ¬close r (22,17)) l)
    · exact .inr e
    subst s; exact False.elim ((by unfold close;decide +kernel : ¬close p (27,17)) k)
  intro h
  exact ⟨(eligible h).1,⟨bank_one h,belt_one h⟩,(eligible h).2.2⟩

theorem hits (h : s=q ∨ s=t) :
    BankHit 120 f allQ U s s ∧ BeltHit 120 f allQ V s s := by
  have hp : regular 120 p := (mem_select.mp (show p ∈ requests 120 f by rw [req];simp)).2
  have hr : regular 120 r := (mem_select.mp (show r ∈ requests 120 f by rw [req];simp)).2
  constructor
  · apply jam h
    · exact .inr (fun a => a ⟨hr,bank_r,trivial⟩)
    exact .inr (.inr rfl)
  apply jam h
  · exact .inl (fun a => a ⟨hp,belt_p,trivial⟩)
  exact .inr (.inr rfl)

theorem blocked (j : Pair 120 f allQ U V) (h : s=q ∨ s=t) :
    left 120 f allQ U V s := by
  have hp : regular 120 p := (mem_select.mp (show p ∈ requests 120 f by rw [req];simp)).2
  have hr : regular 120 r := (mem_select.mp (show r ∈ requests 120 f by rw [req];simp)).2
  refine ⟨shared_iff.mpr h,?_,?_⟩
  · intro u
    have b : full 120 (banksOnly 120 f allQ U) s := by
      apply jam h
      · exact .inr (fun a => a ⟨hr,bank_r,trivial⟩)
      exact .inr u
    obtain ⟨m,o,l⟩ := b
    rcases j.bank _ _ (cells_mem.mp m).1 (cells_mem.mp m).2 with d|⟨_,d⟩ <;> omega
  intro v
  have b : full 120 (beltOnly 120 f allQ V) s := by
    apply jam h
    · exact .inl (fun a => a ⟨hp,belt_p,trivial⟩)
    exact .inr v
  obtain ⟨m,o,l⟩ := b
  rcases j.belt _ _ (cells_mem.mp m).1 (cells_mem.mp m).2 with d|⟨_,d⟩ <;> omega

private theorem union_hit (j : Pair 120 f allQ U V) (h : s=q ∨ s=t) :
    full 120 (unionBoard 120 (banksOnly 120 f allQ U)) s := by
  obtain ⟨m,on,d⟩ := (hits (U:=U) (V:=V) h).1
  have bound (w : Point) (k : w ∈ cells 120) (_ : sees s w) :
      banksOnly 120 f allQ (add U s) w.1 w.2 ≤
        unionBoard 120 (banksOnly 120 f allQ U) w.1 w.2 := by
    have b := bit ForkExample.ok (cells_mem.mp k).1 (cells_mem.mp k).2
    simp only [banksOnly,unionBoard,shore,undo]
    split
    · omega
    split
    · rename_i v
      have a : reference 120 w.1 w.2 = 1 := (holes_mem.mp v.1).2.2.1
      omega
    split <;> omega
  have b := around_le bound
  have a := bit j.bank (cells_mem.mp m).1 (cells_mem.mp m).2
  have k : reference 120 s.1 s.2 = 1 := (holes_mem.mp (eligible h).1).2.2.1
  refine ⟨m,?_,Nat.lt_of_lt_of_le d (Nat.mul_le_mul_left 2 b)⟩
  unfold unionBoard
  omega

theorem edge (j : Pair 120 f allQ U V) (h : s=q ∨ s=t) :
    Reach 120 (banksOnly 120 f allQ U) r s := by
  refine .edge (ask.mpr ⟨by rw [req];simp,bank_r,trivial⟩) bank_r
    (pay.mpr ⟨(eligible h).1,bank_one h,(blocked j h).2.1⟩)
    ⟨s,union_hit j h,?_,by unfold sees;omega,.inl (holes_mem.mp (eligible h).1).2.2.1,.inr rfl⟩
  rcases h with rfl|rfl <;> unfold sees <;> decide +kernel

theorem linked (j : Pair 120 f allQ U V) :
    Reach 120 (banksOnly 120 f allQ U) q t :=
  (edge j (s:=q) (.inl rfl)).symm.trans (edge j (s:=t) (.inr rfl))

theorem obstruction (j : Pair 120 f allQ U V) :
    Locked 120 f allQ U V q ∧ Locked 120 f allQ U V t ∧
      Reach 120 (banksOnly 120 f allQ U) q t := by
  have lock (w : Point) (h : w=q ∨ w=t) : Locked 120 f allQ U V w :=
    ⟨blocked j h,⟨w,(hits (U:=U) (V:=V) h).1⟩,⟨w,(hits (U:=U) (V:=V) h).2⟩⟩
  exact ⟨lock q (.inl rfl),lock t (.inr rfl),linked j⟩

end GuardStrips.SquareHall.ThawExample
