import GuardStrips.BankSwitch
import GuardStrips.BridgePrice

/-! Lifting a right-bank family to the surplus side of one cylinder. -/
namespace GuardStrips.SquareHall.Bank
open Rings Wing Normal Hall
open Arms
open Arms.Exchange (Site)
namespace C
open Arms.Exchange
abbrev sur := Arms.Exchange.surplus
abbrev hol := Arms.Exchange.holes
abbrev next := Arms.Exchange.Bank.nb
end C

variable {n : Nat} {f : Field} {p q : Point} {A : Point → Prop}
set_option maxHeartbeats 900000

def port (n : Nat) (p : Point) : Site := (false,false,(pack n p).2,(pack n p).1+20)

theorem port_inj (hn : 20≤n) (p q : Point) (h : port n p = port n q) : p=q := by
  simp only [port,Prod.mk.injEq] at h
  exact pack_inj hn p q (Prod.ext (by omega) (by omega))

theorem port_eq (m : p ∈ cells n) (r : 0<delta n p) :
    address (order n) (send n p) = port n p := by
  rw [delta_eq m] at r
  have e : send n p = ((pack n p).1+20,(pack n p).2) :=
    ite_eq_right (by omega : ¬(pack n p).1 ≤ (pack n p).2)
  have a := (send_far m).1
  rw [e] at a ⊢
  unfold address
  rw [ite_eq_right (by simp only [level]; unfold NW at a; simp only at a;omega)]
  simp only [port,Prod.mk.injEq,level,decide_eq_false_iff_not]
  simp only [NW] at a
  exact ⟨trivial,by omega,by omega,trivial⟩

noncomputable def traceField (n : Nat) (f : Field) (A : Point → Prop) : Field :=
  moved n (splice n (reference n) f (fun p => regular n p ∧ A p))

def rightSet (n : Nat) (f : Field) (A : Point → Prop) :=
  ∀ p ∈ requests n f, A p → 9≤delta n p

theorem traceLegal (hn : 20≤n) (ok : legal n f) (r : rightSet n f A) :
    legal (order n) (traceField n f A) := by
  apply moved_legal hn (splice_legal (BandRepair.repaired_legal n hn) ok _)
  intro p m
  obtain ⟨_,_,u,v⟩ := extras_mem.mp m
  unfold splice at u
  split at u
  · rename_i hit
    exact outer_movable hit.2.1 (.inr (r _ (mem_select.mpr ⟨hit.1,hit.2.1⟩) hit.2.2))
  split at u
  · contradiction
  · exact (Nat.zero_ne_one (v.symm.trans u)).elim

abbrev lifted (n : Nat) (f : Field) (A : Point → Prop) (a : Site) :=
  ∃ p ∈ requests n f, A p ∧ port n p = a

noncomputable abbrev X (n : Nat) (f : Field) (A : Point → Prop) :=
  C.sur (order n) (traceField n f A) (Witness.plan (order n))
noncomputable abbrev Y (n : Nat) (f : Field) (A : Point → Prop) :=
  C.hol (order n) (traceField n f A) (Witness.plan (order n))
abbrev Yset (n : Nat) (f : Field) (A : Point → Prop) :=
  C.next (order n) (traceField n f A) (Witness.plan (order n)) (lifted n f A)

theorem goes (hn : 20≤n) (ok : legal n f) (r : rightSet n f A)
    (m : p ∈ requests n f) (e : A p) :
    port n p ∈ X n f A ∧ (port n p).2.2.1+3 < 5*Band.blocks (order n) := by
  obtain ⟨pm,pr⟩ := mem_select.mp m
  have reg := r p m e
  have mem : p ∈ cells n := change_mem (List.mem_append.mpr (.inl pm))
  have same := send_agrees mem (safe_of_near pr (by unfold close;omega)) (.inr (by omega))
  have live : send n p ∈ plus (order n) (traceField n f A) := by
    obtain ⟨u,v⟩ := cells_mem.mp (send_mem mem)
    refine extras_mem.mpr ⟨u,v,?_,same.trans (extras_mem.mp pm).2.2.2⟩
    unfold traceField moved
    rw [plant_image (splice_legal (BandRepair.repaired_legal n hn) ok _) (BandRepair.repaired_legal n hn)
      (send_inj hn) mem same]
    exact ite_eq_left ⟨pm,pr,e⟩
  rw [← port_eq mem (by omega)]
  exact address_surplus (by unfold order side;omega) live (Nat.le_trans (by decide) (send_far mem).2)

theorem back (hn : 20≤n) (ok : legal n f) (r : rightSet n f A) {y : Site}
    (m : y ∈ Y n f A) (d : Yset n f A y) :
    ∃ q ∈ minus n f, near (requests n f) close A q ∧ port n q=y := by
  obtain ⟨a,_,⟨p,v,e,rfl⟩,c⟩ := d
  have z := (project_hole (by unfold order side;omega) (traceLegal hn ok r)
    (goes hn ok r v e).2 m c).1
  obtain ⟨_,_,one,zero⟩ := SquareHall.holes_mem.mp z
  unfold traceField moved plant at zero
  split at zero
  · omega
  split at zero
  · rename_i h
    obtain ⟨q,qm,t⟩ := List.mem_map.mp h
    obtain ⟨u,w,k,l⟩ := SquareHall.holes_mem.mp qm
    unfold splice at l
    split at l
    · omega
    split at l
    · rename_i hit
      obtain ⟨s,sm,⟨b,j⟩,a⟩ := hit.2
      have req : s ∈ requests n f := mem_select.mpr ⟨sm,b⟩
      refine ⟨q,hit.1,⟨s,req,j,a⟩,?_⟩
      have := r _ req j
      have := delta_step (n:=n) (q:=q) a
      rw [← port_eq (p:=q) (n:=n) (cells_mem.mpr ⟨u,w⟩) (by omega)]
      change send n q = locate (order n) y at t
      rw [t]
      rcases y with ⟨v',h',i,j'⟩
      exact address_locate v' h' (Arms.Exchange.holes_mem.mp m).1
    omega
  omega

end GuardStrips.SquareHall.Bank
