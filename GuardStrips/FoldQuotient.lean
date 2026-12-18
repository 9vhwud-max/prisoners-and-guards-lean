import GuardStrips.FoldRate
import GuardStrips.HallFinite

/-! # Hall's theorem on the diagonal quotient

There is a *simultaneous* payment, using different deletion phases,
for all distinct retained insertion phases. No assumption is made
that the original list of representatives is itself a legal edit.
-/
namespace GuardStrips.SquareHall.Fold
open Rings Hall Normal TracePlant
set_option maxHeartbeats 1600000

def Linked (a b : Point) : Prop := ∃ q, close a q ∧ phase b = phase q

def reps (n : Nat) (f : Field) := fun p => ¬credit n f p

noncomputable def bank (n : Nat) (f : Field) := select (minus n f) (reps n f)

variable {n : Nat} {f : Field} {s t : Point → Prop} {a b : Point}

theorem bank_inj (ma : a ∈ bank n f) (mb : b ∈ bank n f) (e : phase a = phase b) : a=b := by
  obtain ⟨l,r⟩ := mem_select.mp ma
  obtain ⟨u,v⟩ := mem_select.mp mb
  rcases phase_iff.mp e with h|h|h
  · exact h
  · exact False.elim (v ⟨a,l,h⟩)
  exact False.elim (r ⟨b,u,h⟩)

private def useHole (n : Nat) (f : Field) (s : Point → Prop) :=
  near (plus n f) Linked s

open Classical in
private noncomputable def trim (n : Nat) (f : Field) (s : Point → Prop) : Field :=
  fun x y => if (x,y) ∈ minus n f ∧ ¬ useHole n f s (x,y) then reference n x y else f x y

private theorem trim_plus : a ∈ plus n (trim n f s) ↔ a ∈ plus n f := by
  rw [extras_mem,extras_mem]
  simp only [trim,Prod.eta]
  split
  · rename_i h
    have := (holes_mem.mp h.1).2.2.1
    omega
  rfl

private theorem trim_minus : a ∈ minus n (trim n f s) ↔ a ∈ minus n f ∧ useHole n f s a := by
  rw [holes_mem,holes_mem]
  simp only [trim,Prod.eta]
  split
  · rename_i h
    exact ⟨fun _ => by omega,fun g => False.elim (h.2 g.2)⟩
  rename_i h
  exact ⟨fun b => ⟨b,Classical.byContradiction fun v => h ⟨holes_mem.mpr b,v⟩⟩,And.left⟩

private theorem trim_pattern (ma : a ∈ plus n f) (sa : s a) (c : close a b) :
    pattern n (trim n f s) s b.1 b.2 = pattern n f s b.1 b.2 := by
  have h : erases n (trim n f s) b ↔ erases n f b := by
    constructor
    · rintro ⟨p,u,v⟩
      exact ⟨p,(trim_minus.mp u).1,v⟩
    rintro ⟨p,u,v⟩
    exact ⟨p,trim_minus.mpr ⟨u,a,ma,sa,b,c,v⟩,v⟩
  have g : inserts n (trim n f s) s b ↔ inserts n f s b := by
    simp only [inserts,trim_plus]
  by_cases v : erases n f b
  · simp only [pattern,Prod.eta,v,h.mpr v,ite_true]
  have k := mt h.mp v
  by_cases w : inserts n f s b
  · simp only [pattern,Prod.eta,v,k,w,g.mpr w,ite_false,ite_true]
  simp only [pattern,Prod.eta,v,k,w,mt g.mp w,ite_false]

private theorem on_bank :
    a ∈ bank n (trim n f s) ↔ a ∈ bank n f ∧ useHole n f s a := by
  simp only [bank,mem_select,trim_minus,reps]
  constructor
  · rintro ⟨⟨m,u⟩,v⟩
    refine ⟨⟨m,?_⟩,u⟩
    rintro ⟨p,h,l⟩
    obtain ⟨b,r,t,q,c,d⟩ := u
    exact v ⟨p,trim_minus.mpr ⟨h,b,r,t,q,c,(phase_iff.mpr (.inr (.inl l))).trans d⟩,l⟩
  rintro ⟨⟨m,v⟩,u⟩
  refine ⟨⟨m,u⟩,?_⟩
  rintro ⟨p,h,l⟩
  exact v ⟨p,(trim_minus.mp h).1,l⟩

private theorem mono_test {v w : Field} (h : test 8 w) (m : ∀ i j, i≤2 → j≤2 → v i j ≤ w i j) :
    test 8 v := by
  have l : around v ≤ around w := by
    unfold around
    repeat' first | apply Nat.add_le_add | exact m _ _ (by decide) (by decide)
  have := m 1 1 (by decide) (by decide)
  unfold test at *
  omega

theorem thin (ok : Admissible n f s) (sub : ∀ p ∈ plus n f, t p → s p) :
    Admissible n f t := by
  intro p m u z v
  apply mono_test (ok p m (sub p m u) z v)
  intro i j _ _
  unfold pattern
  split
  · exact Nat.le_refl _
  split
  · rename_i k
    obtain ⟨a,h,l,e⟩ := k
    rw [ite_eq_left ⟨a,h,sub a h l,e⟩]
    exact Nat.le_refl _
  split
  · let x := z.1+i-1
    let y := z.2+j-1
    let N := 2*x+2*y+100
    have b := bit (BandRepair.repaired_legal N (by unfold N;omega))
      (x:=x+10) (y:=y+10) (by unfold N;omega) (by unfold N;omega)
    change reference N (x+10) (y+10) ≤ 1 at b
    rw [nw_reference (by omega) (by unfold N;omega),
      show x+10=x+10*1 by omega,show y+10=y+10*1 by omega,template_period] at b
    exact b
  exact Nat.le_refl _

theorem local_cut (hn : 20≤n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (uniq : Unique n f s) (adm : Admissible n f s) :
    count (plus n f) s ≤ count (bank n f) (near (plus n f) Linked s) := by
  have sup : ∀ p ∈ changeSet n (trim n f s) (reference n), NW n p := by
    intro p m
    apply supp
    rw [changeSet,List.mem_append] at m ⊢
    exact m.imp trim_plus.mp (fun h => (trim_minus.mp h).1)
  have uq : Unique n (trim n f s) s := fun _ h u _ k v => uniq _ (trim_plus.mp h) u _ (trim_plus.mp k) v
  have law : Admissible n (trim n f s) s := by
    intro p m u z v
    apply mono_test (adm p (trim_plus.mp m) u z v)
    intro i j hi hj
    exact Nat.le_of_eq (trim_pattern (trim_plus.mp m) u
      (b:=(z.1+i-1,z.2+j-1)) (by unfold sees at v;simp only [close];omega))
  have h := capacity hn sup uq law
  have comp := count_complement (minus n (trim n f s)) (credit n (trim n f s))
  have l : count (plus n f) s ≤ count (plus n (trim n f s)) s :=
    (select_nodup (extras_nodup _ _ _) _).length_le_of_subset
      (fun _ m => mem_select.mpr ⟨trim_plus.mpr (mem_select.mp m).1,(mem_select.mp m).2⟩)
  have r : (bank n (trim n f s)).length ≤ count (bank n f) (near (plus n f) Linked s) :=
    (select_nodup (holes_nodup _ _ _) _).length_le_of_subset
      (fun _ m => mem_select.mpr (on_bank.mp m))
  unfold savings at h
  change count (minus n (trim n f s)) (fun p => ¬credit n (trim n f s) p) ≤ _ at r
  omega

theorem phase_matching (hn : 20≤n) (supp : ∀ p ∈ changeSet n f (reference n), NW n p)
    (uniq : Unique n f s) (adm : Admissible n f s) :
    Nonempty (Matching (select (plus n f) s) (bank n f) Linked 0) := by
  apply hall (select_nodup (extras_nodup _ _ _) _) (select_nodup (holes_nodup _ _ _) _)
  intro Q
  rw [count_select,Nat.add_zero]
  have u : Unique n f (fun p => s p ∧ Q p) :=
    fun a m v b k w => uniq a m v.1 b k w.1
  refine Nat.le_trans (local_cut hn supp u (thin adm (fun _ _ h => h.1))) (count_mono ?_)
  rintro p _ ⟨a,m,t,c⟩
  exact ⟨a,mem_select.mpr ⟨m,t.1⟩,t.2,c⟩

end GuardStrips.SquareHall.Fold
