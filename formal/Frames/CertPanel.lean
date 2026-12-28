import Frames.CheckPatch
import Frames.Panels

/-! A finite frame table uses consecutive labels within each group.
The offset (measured in units of six points) of every group is supplied
explicitly. Disjointness and the total size certify the numbering. -/
namespace Frames.Embedding.Serial
open Fintype Packed

variable {l m n : ℕ} {w a o : Fin l → ℕ}

def bands (o a : Fin l → ℕ) : Bands :=
  (List.finRange l).map (fun i => (6*o i,6*o i+a i))

def boxes (b : ℕ) (o w : Fin l → ℕ) :=
  (List.finRange l).map (fun i => Rect.mk (b*o i) (b*w i) (6*o i) (6*w i))

structure Fits (m : ℕ) (w o : Fin l → ℕ) : Prop where
  sum : ∑ i,w i = m
  le : ∀ i, o i+w i ≤ m
  sep : ∀ i j, i<j → o i+w i ≤ o j

abbrev Local (d : ℕ) (w : Fin l → ℕ) := Σ i, Fin (d*w i)

variable (h : Fits m w o)
include h

theorem limit (b : ℕ) (x : Local b w) : b*o x.1+x.2.val < b*m := by
  have t := Nat.mul_le_mul_left b (h.le x.1)
  rw [mul_add] at t
  exact lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) t

theorem same (b : ℕ) (x : Local b w) (i : Fin l)
    (lo : b*o i ≤ b*o x.1+x.2.val)
    (up : b*o x.1+x.2.val < b*o i+b*w i) : i=x.1 := by
  rcases lt_trichotomy i x.1 with lt|eq|gt
  · have t := Nat.mul_le_mul_left b (h.sep _ _ lt)
    rw [mul_add] at t;omega
  · exact eq
  have t := Nat.mul_le_mul_left b (h.sep _ _ gt)
  rw [mul_add] at t
  have u := x.2.isLt
  omega

noncomputable def code (h : Fits m w o) (b : ℕ) : Local b w ≃ Fin (b*m) := by
  let f : Local b w → Fin (b*m) := fun x => ⟨b*o x.1+x.2.val,limit h b x⟩
  apply Equiv.ofBijective f
  apply (bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq : b*o i+x.val=b*o j+y.val := congrArg Fin.val e
    have ij : i=j := same h b ⟨j,y⟩ i
      (show b*o i ≤ b*o j+y.val by omega) (show b*o j+y.val < b*o i+b*w i by omega)
    subst j
    rw [show x=y from Fin.ext (by omega)]
  · simp only [card_sigma,card_fin,←Finset.mul_sum,h.sum]

theorem shade (le : ∀ i, a i ≤ 6*w i) (x : Vert w) :
    marked w a x ↔ tint (bands o a) (code h 6 x).val := by
  change x.2.val < a x.1 ↔ tint _ (6*o x.1+x.2.val)
  constructor
  · intro hx
    refine ⟨(6*o x.1,6*o x.1+a x.1),List.mem_map.mpr ⟨x.1,List.mem_finRange _,rfl⟩,?_,?_⟩
    · exact Nat.le_add_right _ _
    · exact Nat.add_lt_add_left hx _
  rintro ⟨p,hp,lo,up⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  have v := same h 6 x i lo (lt_of_lt_of_le up (Nat.add_le_add_left (le i) _))
  subst i
  exact Nat.lt_of_add_lt_add_left up

theorem diff (b : ℕ) (x : Local b w) (y : Vert w) (ne : x.1 ≠ y.1) :
    Outside (boxes b o w) (code h b x).val (code h 6 y).val := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rintro ⟨a,b₁,c,d⟩
  exact ne ((same h b x i a b₁).symm.trans (same h 6 y i c d))

theorem certify (le : ∀ i, a i ≤ 6*w i)
    (size : n*3+(∑ i,18*(w i)^2)=18*m^2)
    (table : Verified n (6*m) (3*m) 0 (boxes 3 o w) (boxes 6 o w) (bands o a)) : Ready w a := by
  obtain ⟨R,P,co,pa,cl⟩ := transfer table (code h 6) (code h 3) (marked w a) (shade h le)
  refine ⟨⟨Fin n,R,P,?_,le,?_,?_,cl⟩⟩
  · rw [card_fin,h.sum];exact size
  · exact fun r x ne => co r x (diff h 3 r x ne)
  · exact fun x y ne => pa x y (fun e => ne (congrArg Sigma.fst e)) (diff h 6 x y ne)

end Frames.Embedding.Serial
