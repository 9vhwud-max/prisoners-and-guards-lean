import GuardStrips.BankLift

/-! Every hole of any tight right-bank Hall set is a switch hole.
Coordinates below are packed (orientation-normalized) coordinates. -/
namespace GuardStrips.SquareHall.Bank
open Rings Wing Normal Hall Arms
open Arms.Exchange (Site)
variable {n : Nat} {f : Field} {p q : Point} {A : Point → Prop}

def Twin (n : Nat) (f : Field) (A : Point → Prop) (q : Point) :=
  ∃ k, ((pack n q).2 = 5*k ∨ (pack n q).2 = 5*k+2) ∧ (pack n q).1%2 = 0 ∧
    (∃ p ∈ requests n f, A p ∧ (pack n p).1+1=(pack n q).1 ∧ (pack n p).2=5*k+1) ∧
    (∃ p ∈ requests n f, A p ∧ (pack n p).1=(pack n q).1+1 ∧ (pack n p).2=5*k+1)

theorem tight (hn : 20≤n) (ok : legal n f) (r : rightSet n f A)
    (e : count (minus n f) (near (requests n f) close A) ≤ count (requests n f) A)
    (m : q ∈ minus n f) (a : near (requests n f) close A q) : Twin n f A q := by
  let T := select (requests n f) A
  let S := select (minus n f) (near (requests n f) close A)
  let U := select (X n f A) (lifted n f A)
  let V := select (Y n f A) (Yset n f A)
  have tu : T.length ≤ U.length := by
    have nod : (T.map (port n)).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} g h => g (port_inj hn x y h))
        (select_nodup (select_nodup (extras_nodup n f _) _) _)
    have sub : T.map (port n) ⊆ U := by
      intro y d
      obtain ⟨x,t,rfl⟩ := List.mem_map.mp d
      obtain ⟨l,b⟩ := mem_select.mp t
      exact mem_select.mpr ⟨(goes hn ok r l b).1,x,l,b,rfl⟩
    simpa only [List.length_map] using nod.length_le_of_subset sub
  have N : V.Nodup := select_nodup (Exchange.holes_nodup _ _ _) _
  have sub : V ⊆ S.map (port n) := by
    intro y d
    obtain ⟨l,b⟩ := mem_select.mp d
    obtain ⟨x,t,c,h⟩ := back hn ok r l b
    exact List.mem_map.mpr ⟨x,mem_select.mpr ⟨t,c⟩,h⟩
  have law := traceLegal hn ok r
  have high : 20≤order n := by unfold order side;omega
  have uv : U.length ≤ V.length := Exchange.reverse_condition _ high _ law _ (lifted n f A)
  have rel : V.length ≤ U.length :=
    Nat.le_trans (by simpa using N.length_le_of_subset sub : V.length ≤ S.length) (Nat.le_trans e tu)
  have yes : port n q ∈ V := by
    apply Classical.byContradiction
    intro bad
    have d := List.nodup_cons.mpr (And.intro bad N)
    have incl : port n q :: V ⊆ S.map (port n) := by
      intro x h
      rcases List.mem_cons.mp h with rfl|l
      · exact List.mem_map.mpr ⟨q,mem_select.mpr ⟨m,a⟩,rfl⟩
      exact sub l
    have c := d.length_le_of_subset incl
    rw [List.length_cons,List.length_map] at c
    change S.length ≤ T.length at e
    omega
  obtain ⟨hq,gq⟩ := mem_select.mp yes
  unfold port at hq gq
  obtain ⟨k,d,⟨u,l,j,s⟩,⟨v,b,z,w⟩,h⟩ := Exchange.Bank.forced high law
    (Q:=lifted n f A) rel hq gq
  have y := (pack_NW (change_mem (List.mem_append.mpr (.inr m)))).2.1
  have even := h (by omega)
  simp only [Witness.plan,Bool.false_eq_true,ite_false] at even
  simp only [port,Prod.mk.injEq] at s w
  exact ⟨k,d,by omega,⟨u,l,j,by omega,by omega⟩,v,b,z,by omega,by omega⟩

theorem span (r : rightSet n f A) (m : q ∈ minus n f) (a : Twin n f A q) :
    9 ≤ delta n q ∧ (delta n q ≤ 10 →
      (delta n q = 9 ∧ phase n q = 7 ∨ delta n q = 10 ∧ phase n q = 2)) := by
  obtain ⟨k,d,t,⟨u,l,j,s,w⟩,_⟩ := a
  have h := r u l j
  rw [delta_eq (change_mem (List.mem_append.mpr (.inl (mem_select.mp l).1)))] at h
  rw [delta_eq (change_mem (List.mem_append.mpr (.inr m)))]
  unfold phase
  omega

end GuardStrips.SquareHall.Bank
