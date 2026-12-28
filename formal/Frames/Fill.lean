import Frames.Rectangular

/-! Complete a frame with three new points. Coordinate j in the missing
group receives the three triples (0,j+k), (1,j-k), infinity k.
The two layers in each group and the three new points form the last class. -/

namespace Frames.Fill
open Fintype
variable {I : Type} [Fintype I] (d : Plan I J)

abbrev V (I : Type) := Cell I J ⊕ J
abbrev C (I : Type) := Option (Slot I J)
abbrev B := d.B ⊕ (Slot I J × J) ⊕ (I × Bool) ⊕ Unit

def dist : V I → Prop
  | .inl x => x.1 = false
  | .inr _ => False

def round : B d → C I
  | .inl b => some (d.r b)
  | .inr (.inl p) => some p.1
  | .inr (.inr _) => none

def block : B d → Tri (V I)
  | .inl b => fun i => Sum.inl (d.p b i)
  | .inr (.inl ((i,a),k)) =>
    tri (.inl (false,i,a+k)) (.inl (true,i,a-k)) (.inr k)
  | .inr (.inr (.inl (i,b))) => fun k => .inl (b,i,(k.val : J))
  | .inr (.inr (.inr _)) => fun k => .inr (k.val : J)

def fin (j : J) : Fin 3 := ⟨j.val,j.val_lt⟩

theorem marked (b : B d) : MarkedTriple dist (block d b) := by
  rcases b with b|⟨⟨g,a⟩,k⟩|⟨i,b⟩|u
  · exact d.mark b
  · have one (j : Fin 3) : dist (block d (.inr (.inl ((g,a),k))) j) → j = 0 := by
      fin_cases j <;> simp [block,tri,dist]
    intro i j _ ne hi hj
    exact (ne ((one i hi).trans (one j hj).symm)).elim
  · exact fun _ _ _ _ hi _ => hi
  · exact fun _ _ _ _ hi _ => hi

theorem points (c : C I) (x : V I) : ∃ b i, round d b = c ∧ block d b i = x := by
  rcases c with _|⟨i,a⟩
  · rcases x with ⟨b,j,k⟩|k
    · exact ⟨.inr (.inr (.inl (j,b))),fin k,rfl,by simp [block,fin,J]⟩
    · exact ⟨.inr (.inr (.inr ())),fin k,rfl,by simp [block,fin,J]⟩
  · rcases x with ⟨b,j,k⟩|k
    · by_cases eq : i = j
      · subst j
        cases b
        · refine ⟨.inr (.inl ((i,a),k-a)),0,rfl,?_⟩
          simp [block,tri]
        · refine ⟨.inr (.inl ((i,a),a-k)),1,rfl,?_⟩
          simp [block,tri]
      obtain ⟨w,t,hr,hp⟩ := d.points (i,a) (b,j,k) eq
      exact ⟨.inl w,t,congrArg some hr,congrArg Sum.inl hp⟩
    · exact ⟨.inr (.inl ((i,a),k)),2,rfl,rfl⟩

def meet (x y : V I) := ∃ b i j, block d b i = x ∧ block d b j = y

theorem flip {x y : V I} (h : meet d x y) : meet d y x := by
  obtain ⟨b,i,j,hi,hj⟩ := h
  exact ⟨b,j,i,hj,hi⟩

theorem extra (x : Cell I J) (k : J) : meet d (.inl x) (.inr k) := by
  rcases x with ⟨_|_,i,a⟩
  · exact ⟨.inr (.inl ((i,a-k),k)),0,2,by simp [block,tri],rfl⟩
  · exact ⟨.inr (.inl ((i,a+k),k)),1,2,by simp [block,tri],rfl⟩

theorem same (i : I) (b : Bool) (x y : J) :
    meet d (.inl (b,i,x)) (.inl (b,i,y)) := by
  exact ⟨.inr (.inr (.inl (i,b))),fin x,fin y,by simp [block,fin,J],by simp [block,fin,J]⟩

theorem both (i : I) (x y : J) : meet d (.inl (false,i,x)) (.inl (true,i,y)) := by
  have eq : ∀ a b : J, a-(b-a) + (b-a) = a ∧ a-(b-a)-(b-a) = b := by decide
  refine ⟨.inr (.inl ((i,x-(y-x)),y-x)),0,1,?_,?_⟩
  · exact congrArg (fun z => Sum.inl (false,i,z)) (eq x y).1
  · exact congrArg (fun z => Sum.inl (true,i,z)) (eq x y).2

theorem pair (x y : V I) : meet d x y := by
  rcases x with x|k <;> rcases y with y|l
  · rcases x with ⟨a,i,u⟩
    rcases y with ⟨b,j,v⟩
    by_cases e : i = j
    · subst j
      cases a <;> cases b
      · exact same d i false u v
      · exact both d i u v
      · exact flip d (both d i v u)
      · exact same d i true u v
    obtain ⟨w,s,t,hs,ht⟩ := d.pairs (a,i,u) (b,j,v) e
    exact ⟨.inl w,s,t,congrArg Sum.inl hs,congrArg Sum.inl ht⟩
  · exact extra d x l
  · exact flip d (extra d y k)
  · exact ⟨.inr (.inr (.inr ())),fin k,fin l,by simp [block,fin,J],by simp [block,fin,J]⟩

theorem subCard : Nat.card {x : V I // dist x} = 3*card I := by
  let e : Slot I J ≃ {x : V I // dist x} := {
    toFun := fun u => ⟨.inl (false,u),rfl⟩
    invFun := fun u => match u with
      | ⟨.inl x,_⟩ => x.2
      | ⟨.inr _,h⟩ => False.elim h
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨_|_,x⟩|y,h⟩
      · rfl
      · exact (Bool.noConfusion (show true = false from h))
      · exact False.elim h }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card]
  simp [Slot,J,ZMod.card,mul_comm]

include d in
theorem complete : ExistsKTS (6*card I+3) (3*card I) := by
  have cv : card (V I) = 6*card I+3 := by
    simp [V,Cell,Slot,J,ZMod.card]; ring
  have cc : card (C I) = 3*card I+1 := by
    simp [C,Slot,J,ZMod.card,mul_comm]
  have k := reshape (round d) (block d) dist
    (by
      rw [cv,cc]
      have h := d.num
      norm_num [B,Slot,J,ZMod.card] at h ⊢
      ring_nf at h ⊢
      omega)
    (by rw [cv,cc]; omega)
    (by
      rw [cv,cc,show (6*card I+3)/3 = 2*card I+1 by omega]
      apply Nat.eq_sub_of_add_eq; ring)
    (points d) (fun x y _ => pair d x y) (marked d) (by rw [subCard,cv]; omega)
  rwa [cv,subCard] at k

end Frames.Fill
