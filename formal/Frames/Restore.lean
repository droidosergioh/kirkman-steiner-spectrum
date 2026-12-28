import Frames.Cut

namespace Frames.Fano.Cut
open Fintype
variable {X : Type} [Fintype X]

theorem restore (d : Cut X) (proper : d.weight < 6*card X+3) :
    ExistsKTS (6*card X+3) d.weight := by
  let r : Option d.B → C X := fun b => b.bind d.r
  let p : Option d.B → Tri (V X) := fun b =>
    match b with | some a => d.p a | none => Sum.inr
  have num : card (V X) = 6*card X+3 := by simp [V,Old,mul_comm]
  have rc : card (C X) = 3*card X+1 := by simp [C,Round,mul_comm]
  have size : card (Option d.B)*3 = card (C X)*card (V X) := by
    rw [card_option,add_mul,d.num,rc,num]; ring
  have count : card (C X) = (card (V X)-1)/2 := by rw [rc,num]; omega
  have total : card (C X)*(card (V X)/3)*6 = card (V X)*card (V X)-card (V X) := by
    rw [rc,num,show (6*card X+3)/3 = 2*card X+1 by omega]
    apply Nat.eq_sub_of_add_eq
    ring
  have pts (c : C X) (x : V X) : ∃ b i, r b = c ∧ p b i = x := by
    rcases x with x|j
    · obtain ⟨b,i,hr,hp⟩ := d.old c x
      exact ⟨some b,i,hr,hp⟩
    rcases c with _|c
    · exact ⟨none,j,rfl,rfl⟩
    obtain ⟨b,i,hr,hp⟩ := d.new c j
    exact ⟨some b,i,hr,hp⟩
  have pair (x y : V X) (ne : x ≠ y) : ∃ b i j, p b i = x ∧ p b j = y := by
    rcases x with x|x
    · obtain ⟨b,i,j,a,e⟩ := d.pairs x y ne
      exact ⟨some b,i,j,a,e⟩
    rcases y with y|y
    · obtain ⟨b,i,j,a,e⟩ := d.pairs y (.inr x) ne.symm
      exact ⟨some b,j,i,e,a⟩
    exact ⟨none,x,y,rfl,rfl⟩
  have cl (b) : MarkedTriple d.M (p b) := by
    rcases b with _|b
    · exact fun _ _ i _ _ _ => d.shared i
    exact d.mark b
  rw [← num] at proper ⊢
  exact reshape r p d.M size count total pts pair cl proper

end Frames.Fano.Cut
