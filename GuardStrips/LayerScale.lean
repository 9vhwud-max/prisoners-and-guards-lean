import GuardStrips.LayerFund

/-! # Changing representatives and scaling a rational schedule

Only the multiplicities of insertion phases matter for the free model.
Retarget each insertion independently. Repeating the entire list
scales the time budget, without ever repeating a phase on one sheet. -/
namespace GuardStrips.SquareHall.Layer
open Rings Hall
set_option maxHeartbeats 1800000

variable {E F D B : List Point} {k l t : Nat} {bs : List Sheet}

def Far (X : List Point) := ∀ p ∈ X, 2 ≤ p.1 ∧ 2 ≤ p.2

theorem Room.far (r : Room E D) : Far E := by
  obtain ⟨_,_,a,_⟩ := r
  intro p m
  have := (a p m).1
  unfold NW at this
  omega

theorem Room.join (r : Room E D) (s : Room F B) : Room E B := by
  obtain ⟨m,h,a,_⟩ := r
  obtain ⟨n,_,_,b⟩ := s
  refine ⟨m+n,by omega,?_,?_⟩
  · intro p v
    have u := (a p v).1
    exact ⟨by unfold NW at *;omega,(a p v).2⟩
  intro p v
  have u := (b p v).1
  exact ⟨by unfold NW at *;omega,(b p v).2⟩

private def move (ρ : Point → Point) (b : Sheet) : Sheet := ⟨b.add.map ρ,b.del⟩

private theorem move_ok {b : Sheet} (ρ : Point → Point)
    (away : Far E) (far : Far F) (fit : Uses E D b) (h : Sound b)
    (eq : ∀ p ∈ E, ρ p ∈ F ∧ Fold.phase (ρ p) = Fold.phase p) : Sound (move ρ b) := by
  have a : (move ρ b).add.map Fold.phase = b.add.map Fold.phase := by
    unfold move
    rw [List.map_map]
    exact List.map_congr_left (fun p m => (eq p (fit.1 m)).2)
  constructor
  · rw [a]; exact h.1
  intro q mq z v
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp mq
  obtain ⟨u,e⟩ := eq p (fit.1 m)
  have := away p (fit.1 m)
  have := far _ u
  let w : Point := (p.1+z.1-(ρ p).1,p.2+z.2-(ρ p).2)
  have c : Fold.sees w p := by unfold Fold.sees at v;simp only [Fold.sees,w];omega
  have same (i j : Nat) :
      Fold.phase (z.1+i-1,z.2+j-1) = Fold.phase (w.1+i-1,w.2+j-1) := by
    unfold Fold.sees at v
    simp only [w,Fold.phase,Prod.mk.injEq] at e ⊢
    omega
  have pat : (fun i j => image (move ρ b) (z.1+i-1) (z.2+j-1)) =
      (fun i j => image b (w.1+i-1) (w.2+j-1)) := by
    funext i j
    have d : (move ρ b).del = b.del := rfl
    have te := Fold.template_phase (same i j)
    simp only at te
    simp only [image,a,d,same i j,te]
  unfold Fold.check
  rw [pat]
  exact h.2 p m w c

private theorem duplicate (bs : List Sheet) (t : Nat) (f : Sheet → List Point) (P : Point → Prop) :
    count ((List.replicate t bs).flatten.flatMap f) P = t * count (bs.flatMap f) P := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ,List.flatten_cons,List.flatMap_append,cat,ih,Nat.succ_mul,Nat.add_comm]

theorem rescale (s : Schedule E D k bs) (away : Far E) (far : Far F)
    (pos : 0 < l) (mult : 0 < t)
    (eq : ∀ P : Int × Nat → Prop,
      l * count F (fun p => P (Fold.phase p)) = t * (k * count E (fun p => P (Fold.phase p)))) :
    ∃ cs, Schedule F D l cs ∧ (cs.flatMap Sheet.del).length = t * (bs.flatMap Sheet.del).length := by
  classical
  have existsRep (p : Point) (m : p ∈ E) : ∃ q ∈ F, Fold.phase q = Fold.phase p := by
    let P := fun q => Fold.phase q = Fold.phase p
    have a : 0 < count E P := List.length_pos_of_mem (mem_select.mpr ⟨m,rfl⟩)
    have b := Nat.mul_pos mult (Nat.mul_pos s.pos a)
    rw [← eq (fun x => x = Fold.phase p)] at b
    have c : 0 < count F P := Nat.pos_of_mul_pos_left b
    obtain ⟨q,v⟩ := List.exists_mem_of_length_pos c
    exact ⟨q,mem_select.mp v⟩
  let ρ (p : Point) := if m : p ∈ E then (existsRep p m).choose else p
  have e (p : Point) (m : p ∈ E) : ρ p ∈ F ∧ Fold.phase (ρ p) = Fold.phase p := by
    rw [show ρ p = (existsRep p m).choose by simp [ρ,m]]
    exact (existsRep p m).choose_spec
  let fs := bs.map (move ρ)
  have info (b : Sheet) (m : b ∈ (List.replicate t fs).flatten) : Uses F D b ∧ Sound b := by
    obtain ⟨u,v,w⟩ := List.mem_flatten.mp m
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp v
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp w
    have h := s.fits a ma
    refine ⟨⟨?_,h.2⟩,move_ok ρ away far h (s.safe a ma) e⟩
    intro q m
    obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
    exact (e p (h.1 u)).1
  refine ⟨(List.replicate t fs).flatten,⟨pos,fun b m => (info b m).1,fun b m => (info b m).2,?_⟩,?_⟩
  · intro R st
    let P := fun x => ∃ p ∈ F, R p ∧ Fold.phase p = x
    have same (q : Point) (m : q ∈ F) : R q ↔ P (Fold.phase q) :=
      ⟨fun v => ⟨q,m,v,rfl⟩,fun ⟨p,u,v,w⟩ => st p u q m w v⟩
    rw [count_congr same,eq P,duplicate]
    have rep (xs : List Sheet) (sub : xs ⊆ bs) :
        count (xs.flatMap Sheet.add) (fun p => P (Fold.phase p)) =
          count ((xs.map (move ρ)).flatMap Sheet.add) R := by
      induction xs with
      | nil => rfl
      | cons b xs ih =>
        rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,cat,cat,
          ih (fun _ u => sub (List.mem_cons_of_mem _ u))]
        apply congrArg (fun x => x + _)
        have h := (s.fits b (sub List.mem_cons_self)).1
        change _ = count (b.add.map ρ) R
        have val (ys : List Point) (d : ys ⊆ E) :
            count ys (fun p => P (Fold.phase p)) = count (ys.map ρ) R := by
          induction ys with
          | nil => rfl
          | cons p ys ih =>
            obtain ⟨m,w⟩ := e p (d List.mem_cons_self)
            rw [List.map_cons,count_cons,count_cons,ih (fun _ u => d (List.mem_cons_of_mem _ u))]
            simp only [same _ m,w]
        exact val _ h
    unfold fs
    rw [← rep bs (fun _ h => h)]
    exact Nat.mul_le_mul_left _ (s.demand _ (by
      intro a _ b _ g
      change P (Fold.phase a) → P (Fold.phase b)
      rw [g]; exact id))
  have h := duplicate fs t Sheet.del (fun _ => True)
  rw [count_true,count_true] at h
  rw [h]
  have q : fs.flatMap Sheet.del = bs.flatMap Sheet.del := by
    rw [show fs = bs.map (move ρ) from rfl,List.flatMap_map]
    rfl
  rw [q]

def Scaled (E F : List Point) (m : Nat) :=
  ∀ P : Int × Nat → Prop, count F (fun p => P (Fold.phase p)) =
    m * count E (fun p => P (Fold.phase p))

theorem Scaled.funding {m d : Nat} (scale : Scaled E F m) (pos : 0 < m)
    (a : Room E B) (b : Room F D) :
    Funded F (m*d) ↔ Funded E d := by
  constructor
  · rintro ⟨C,j,xs,r,s,v⟩
    obtain ⟨ys,z,q⟩ := rescale s r.far a.far (Nat.mul_pos s.pos pos) (by decide : 0<1) (by
      intro P
      rw [scale P,Nat.one_mul,Nat.mul_assoc])
    refine ⟨C,j*m,ys,a.join r,z,?_⟩
    rw [q,Nat.one_mul,Nat.mul_assoc]
    exact v
  rintro ⟨C,j,xs,r,s,v⟩
  obtain ⟨ys,z,q⟩ := rescale s r.far b.far s.pos pos (by
    intro P
    rw [scale P,Nat.mul_left_comm])
  refine ⟨C,j,ys,b.join r,z,?_⟩
  rw [q,Nat.mul_left_comm j m]
  exact Nat.mul_le_mul_left m v

theorem Scaled.tariff {m c : Nat} (scale : Scaled E F m) (pos : 0 < m)
    (a : Far E) (b : Far F)
    (lower : ∀ {C j xs}, Schedule E C j xs → c*j ≤ (xs.flatMap Sheet.del).length)
    (s : Schedule F D k bs) :
    c*m*k ≤ (bs.flatMap Sheet.del).length := by
  obtain ⟨ys,z,q⟩ := rescale s b a (Nat.mul_pos s.pos pos) (by decide : 0<1) (by
    intro P
    rw [scale P,Nat.one_mul,Nat.mul_assoc])
  have h := lower z
  rw [q,Nat.one_mul,Nat.mul_comm k m,← Nat.mul_assoc] at h
  exact h

end GuardStrips.SquareHall.Layer
