import Frames.Separation

namespace Frames.Embedding
open Fintype
variable {s a c t : ℕ}

theorem Piece.erase (h : Piece s a c t 0) {u : ℕ} (le : u ≤ c) (res : c%6=3) :
    Piece s 0 c u 0 := by
  classical
  obtain ⟨_,_,⟨d⟩⟩ := h
  let V := Plus (Points s) c
  let E := fun x y : V => x≠y ∧ needed 0 x y
  have num : cnt (fun q : V × V => E q.1 q.2) = card d.B*6 := by
    let f : V ⊕ {z : Fin c × Fin c // z.1≠z.2} ≃
        {q : V × V // ¬ E q.1 q.2} := by
      let g : V ⊕ {z : Fin c × Fin c // z.1≠z.2} → {q : V × V // ¬ E q.1 q.2}
        | .inl x => ⟨(x,x),fun bad => bad.1 rfl⟩
        | .inr z => ⟨(.inr z.val.1,.inr z.val.2),by simp [E,needed]⟩
      apply Equiv.ofBijective g
      constructor
      · rintro (x|⟨⟨x,y⟩,xy⟩) (z|⟨⟨z,w⟩,zw⟩) h
        · exact congrArg Sum.inl (congrArg (fun q => q.val.1) h)
        · obtain ⟨h1,h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
          exact (zw (Sum.inr_injective (h1.symm.trans h2))).elim
        · obtain ⟨h1,h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
          exact (xy (Sum.inr_injective (h1.trans h2.symm))).elim
        · obtain ⟨h1,h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
          exact congrArg Sum.inr (Subtype.ext (Prod.ext (Sum.inr_injective h1) (Sum.inr_injective h2)))
      · rintro ⟨⟨x,y⟩,ne⟩
        by_cases e : x=y
        · subst y; exact ⟨.inl x,rfl⟩
        have hn : ¬needed 0 x y := fun n => ne ⟨e,n⟩
        rcases x with x|x
        · exact (hn (.inl rfl)).elim
        rcases y with y|y
        · exact (hn (.inr (.inl rfl))).elim
        exact ⟨.inr ⟨(x,y),fun h => e (congrArg Sum.inr h)⟩,rfl⟩
    have e := cnt.compl (fun q : V × V => E q.1 q.2)
    rw [cnt.card,← card_congr f,card_prod,card_sum,offCard,card_fin,
      show card V=6*s+c by rw [card_sum,card_fin,card_fin]] at e
    have aux := d.num
    rw [cost,card_fin,card_fin] at aux
    have add : c*c-c+c = c*c :=
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))
    have mult : 2*(c/2)*s+c%2*s=c*s := by rw [←add_mul];congr 1;omega
    rw [show c%2=1 by omega] at mult
    simp only [zero_mul,add_zero,one_mul] at mult aux
    have formula : (6*s+c)*(6*s+c) = 2*(3*s*(6*s)+3*s*c+(c/2)*(6*s)) +
        (6*s+c)+(c*c-c) := by
      calc
        _ = 2*(3*s*(6*s)+3*s*c)+c*c+6*(c*s) := by ring
        _ = _ := by
          conv_lhs => rw [← mult,←add]
          ring
    rw [formula] at e
    omega
  have sep := tight d.p E (fun _ _ h => h.1) num
    (fun x y h => d.pairs x y h.1 h.2)
  refine ⟨by omega,le,⟨⟨d.B,d.r,d.p,d.num,d.cover,d.pairs,?_⟩⟩⟩
  intro b i j _ ne hi hj
  have n := (sep b i j ne).2
  rcases n with n|n|n
  · cases e : d.p b i with
    | inl x => rw [e] at hi;exact (Nat.not_lt_zero _ hi).elim
    | inr x => rw [e] at n;contradiction
  · cases e : d.p b j with
    | inl x => rw [e] at hj;exact (Nat.not_lt_zero _ hj).elim
    | inr x => rw [e] at n;contradiction
  · contradiction

end Frames.Embedding
