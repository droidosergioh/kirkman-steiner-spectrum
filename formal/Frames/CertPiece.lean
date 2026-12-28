import Frames.CheckPatch
import Frames.Parts

/-! A finite hole certificate lists just the triples outside the hole. -/
namespace Frames.Embedding
open Fintype Packed

def plusCode (n m : ℕ) : Fin n ⊕ Fin m → Fin (n+m)
  | .inl x => x.castAdd m
  | .inr y => Fin.natAdd n y

noncomputable def sumCode (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n+m) :=
  Equiv.ofBijective (plusCode n m) ((bijective_iff_injective_and_card _).mpr ⟨by
    rintro (x|x) (y|y) e <;> have c := congrArg Fin.val e <;>
      simp only [plusCode,Fin.val_castAdd,Fin.val_natAdd] at c
    · exact congrArg Sum.inl (Fin.ext c)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega)),by simp⟩)

def holeRounds (s c : ℕ) : List Rect := [⟨3*s,c/2,6*s,c⟩]
def holePairs (s c : ℕ) : List Rect := [⟨6*s,c,6*s,c⟩]
def holeMarks (s a t : ℕ) : Bands := [(0,a),(6*s,6*s+t)]

theorem inHole {u v c d : ℕ} (x : Fin u ⊕ Fin c) (y : Fin v ⊕ Fin d)
    (h : needed 0 x y) :
    Outside [⟨u,c,v,d⟩] ((sumCode u c) x).val ((sumCode v d) y).val := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  change ¬InRect _ (plusCode u c x).val (plusCode v d y).val
  rcases x with x|x <;> rcases y with y|y <;>
    simp [plusCode,needed,InRect] at h ⊢

theorem certifyPiece {s a c t n : ℕ}
    (h : Verified n (6*s+c) (3*s+c/2) (6*s) (holeRounds s c) (holePairs s c) (holeMarks s a t))
    (size : n*3=cost (6*s) (3*s) c 0) (ha : a ≤ 6*s) (ht : t ≤ c) :
    Piece s a c t 0 := by
  let M := Sum.elim (Init (v:=6*s) a) (Init (v:=c) t)
  have ink : ∀ x, M x ↔ tint (holeMarks s a t) ((sumCode (6*s) c) x).val := by
    intro x
    change M x ↔ tint _ (plusCode _ _ x).val
    rcases x with x|x <;> simp [M,Init,Small.marked,tint,holeMarks,plusCode]
    omega
  obtain ⟨R,P,co,pa,cl⟩ := transfer h (sumCode (6*s) c) (sumCode (3*s) (c/2)) M ink
  refine ⟨ha,ht,⟨⟨Fin n,R,P,?_,?_,?_,cl⟩⟩⟩
  · simpa only [card_fin] using size
  · exact fun r x h => co _ _ (inHole r x h)
  · exact fun x y ne h => pa _ _ ne (inHole x y h)

end Frames.Embedding
