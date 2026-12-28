import Frames.Rectangular
import Frames.OneBasis

/-! Complete a frame with two points per group by adding one unmarked point.
Each hole is filled by its two missing points and the new point. -/
namespace Frames.One
open Fintype
variable {I : Type} [Fintype I] (d : Plan I Unit)

abbrev V (I : Type) := Option (Cell I Unit)
abbrev B := d.B ⊕ I

def dist : V I → Prop
  | none => False
  | some x => x.1 = false

def round : B d → I
  | .inl b => (d.r b).1
  | .inr i => i

def block : B d → Tri (V I)
  | .inl b => fun i => some (d.p b i)
  | .inr i => tri (some (false,i,())) (some (true,i,())) none

theorem marked (b : B d) : MarkedTriple dist (block d b) := by
  rcases b with b|i
  · exact d.mark b
  · have one (j : Fin 3) : dist (block d (.inr i) j) → j = 0 := by
      fin_cases j <;> simp [block,tri,dist]
    intro j k _ ne hj hk
    exact (ne ((one j hj).trans (one k hk).symm)).elim

theorem points (c : I) (x : V I) : ∃ b i, round d b = c ∧ block d b i = x := by
  rcases x with _|⟨a,h,⟨⟩⟩
  · exact ⟨.inr c,2,rfl,rfl⟩
  by_cases eq : c = h
  · subst h
    cases a
    · exact ⟨.inr c,0,rfl,rfl⟩
    · exact ⟨.inr c,1,rfl,rfl⟩
  obtain ⟨b,i,hr,hp⟩ := d.points (c,()) (a,h,()) eq
  exact ⟨.inl b,i,congrArg Prod.fst hr,congrArg some hp⟩

theorem lift (i : I) (a : Bool) : ∃ j, block d (.inr i) j = some (a,i,()) := by
  cases a
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem pairs (x y : V I) (ne : x ≠ y) : ∃ b i j, block d b i = x ∧ block d b j = y := by
  rcases x with _|⟨a,r,⟨⟩⟩ <;> rcases y with _|⟨b,s,⟨⟩⟩
  · exact (ne rfl).elim
  · obtain ⟨j,h⟩ := lift d s b
    exact ⟨.inr s,2,j,rfl,h⟩
  · obtain ⟨i,h⟩ := lift d r a
    exact ⟨.inr r,i,2,h,rfl⟩
  · by_cases eq : r = s
    · subst s
      obtain ⟨i,hi⟩ := lift d r a
      obtain ⟨j,hj⟩ := lift d r b
      exact ⟨.inr r,i,j,hi,hj⟩
    obtain ⟨w,i,j,hi,hj⟩ := d.pairs (a,r,()) (b,s,()) eq
    exact ⟨.inl w,i,j,congrArg some hi,congrArg some hj⟩

theorem subCard : Nat.card {x : V I // dist x} = card I := by
  let e : I ≃ {x : V I // dist x} := {
    toFun := fun i => ⟨some (false,i,()),rfl⟩
    invFun := fun u => match u with
      | ⟨some x,_⟩ => x.2.1
      | ⟨none,h⟩ => False.elim h
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨_|⟨_|_,i,⟨⟩⟩,h⟩
      · exact False.elim h
      · rfl
      · exact (Bool.noConfusion (show true = false from h)) }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card]

include d in
theorem complete {k : ℕ} (size : card I = 6*k+1) : ExistsKTS (12*k+3) (6*k+1) := by
  have cv : card (V I) = 12*k+3 := by
    simp [V,Cell,Slot,size]; ring
  have h := d.num
  norm_num [size] at h
  have result := reshape (round d) (block d) dist
    (by
      rw [cv,size,show card (B d) = card d.B + card I from card_sum,size]
      ring_nf at h ⊢
      omega)
    (by rw [cv,size]; omega)
    (by
      rw [cv,size,show (12*k+3)/3 = 4*k+1 by omega]
      apply Nat.eq_sub_of_add_eq; ring)
    (points d) (pairs d) (marked d) (by rw [subCard,cv,size]; omega)
  rwa [cv,subCard,size] at result

end Frames.One
