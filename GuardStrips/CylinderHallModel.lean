import GuardStrips.ExchangeCut

/-!
# Finite vertices of the four cylinder disagreement graphs

Every vertex records its vertical/high flags and absolute layer and
column. Only cells of a straight trapezoid occur; the four lists are
therefore disjoint even for congruent numerical coordinates. The
ordinary distance-two conflict is sufficient by the padding in Exchange.
-/
namespace GuardStrips.Arms.Exchange
open Rings Band

abbrev Site := Bool × Bool × Nat × Nat

def conflict (a b : Site) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧
  a.2.2.1 ≤ b.2.2.1+2 ∧ b.2.2.1 ≤ a.2.2.1+2 ∧
  a.2.2.2 ≤ b.2.2.2+2 ∧ b.2.2.2 ≤ a.2.2.2+2

instance (a b : Site) : Decidable (conflict a b) := by unfold conflict; infer_instance

theorem conflict_symm {a b : Site} (h : conflict a b) : conflict b a :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

def flags : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def rowSites (n : Nat) (a : Bool × Bool) (t : Nat) : List Site :=
  (List.range (n-2*t-10)).map fun i => (a.1,a.2,t,t+5+i)

def armSites (n : Nat) (a : Bool × Bool) : List Site :=
  (List.range (5*blocks n)).flatMap (rowSites n a)

def sites (n : Nat) : List Site := flags.flatMap (armSites n)

def selected (U : Mask) (a : Site) : Bool := U a.1 a.2.1 a.2.2.1 a.2.2.2

def isHole (n : Nat) (f : Field) (p : Plan) : Mask := fun v h t x =>
  decide (graft n f p v h t x < target p v h t x)

def isSurplus (n : Nat) (f : Field) (p : Plan) : Mask := fun v h t x =>
  decide (target p v h t x < graft n f p v h t x)

def holes (n : Nat) (f : Field) (p : Plan) : List Site :=
  (sites n).filter (selected (isHole n f p))

def surplus (n : Nat) (f : Field) (p : Plan) : List Site :=
  (sites n).filter (selected (isSurplus n f p))

variable {n : Nat} {f : Field} {p : Plan} {v h : Bool} {t x : Nat}

theorem armSites_mem {a : Bool × Bool} :
    (v,h,t,x) ∈ armSites n a ↔ (v,h) = a ∧ zone n t x := by
  rcases a with ⟨w,l⟩
  simp only [armSites,rowSites,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq,zone]
  constructor
  · rintro ⟨d,h1,i,h2,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,h1,by omega,by omega⟩
  · rintro ⟨⟨rfl,rfl⟩,ht,hx,xn⟩
    exact ⟨t,ht,x-(t+5),by omega,rfl,rfl,rfl,by omega⟩

theorem sites_mem : (v,h,t,x) ∈ sites n ↔ zone n t x := by
  simp only [sites,List.mem_flatMap,armSites_mem]
  constructor
  · rintro ⟨_,_,_,z⟩
    exact z
  · intro z
    exact ⟨(v,h),by cases v <;> cases h <;> decide,rfl,z⟩

theorem holes_mem :
    (v,h,t,x) ∈ holes n f p ↔ zone n t x ∧ graft n f p v h t x < target p v h t x := by
  simp only [holes,List.mem_filter,sites_mem,selected,isHole,decide_eq_true_eq]

theorem surplus_mem :
    (v,h,t,x) ∈ surplus n f p ↔ zone n t x ∧ target p v h t x < graft n f p v h t x := by
  simp only [surplus,List.mem_filter,sites_mem,selected,isSurplus,decide_eq_true_eq]

private theorem nodup_arm (n : Nat) (a : Bool × Bool) : (armSites n a).Nodup := by
  rw [armSites,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · intro t _
    rw [rowSites,List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro i j ne eq
    exact ne (Nat.add_left_cancel (congrArg (fun x : Site => x.2.2.2) eq))
  · apply List.Pairwise.imp _ List.nodup_range
    intro t u ne b hb c hc eq
    rcases List.mem_map.mp hb with ⟨_,_,rfl⟩
    rcases List.mem_map.mp hc with ⟨_,_,rfl⟩
    exact ne (congrArg (fun x : Site => x.2.2.1) eq)

theorem sites_nodup (n : Nat) : (sites n).Nodup := by
  rw [sites,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
  constructor
  · exact fun a _ => nodup_arm n a
  · apply List.Pairwise.imp _ (show flags.Nodup by decide)
    rintro a b ne ⟨v,h,t,x⟩ hm _ hn rfl
    exact ne ((armSites_mem.mp hm).1.symm.trans (armSites_mem.mp hn).1)

theorem holes_nodup (n : Nat) (f : Field) (p : Plan) : (holes n f p).Nodup :=
  (sites_nodup n).sublist List.filter_sublist

theorem surplus_nodup (n : Nat) (f : Field) (p : Plan) : (surplus n f p).Nodup :=
  (sites_nodup n).sublist List.filter_sublist

end GuardStrips.Arms.Exchange
