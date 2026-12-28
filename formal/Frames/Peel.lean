import Frames.CompletePart

/-! Removing one triple. Its three labels become the shared points,
and the round in which it occurred becomes the shared round. -/
namespace Frames.Embedding
open Fintype Function

variable {U R : Type} [Fintype U] [Fintype R] {s a t b : ℕ}
    {f : R → Fin b → Tri U} {S : U → Prop}

theorem lineWith (d : IsKirkmanWithSubsystem (6*s+3) (a+t) f S)
    (ht : t=1 ∨ t=3) :
    ∃ z : R × Fin b, cnt (fun i => S (f z.1 z.2 i)) = t := by
  classical
  have n : cnt S = a+t := d.subpoints
  rcases ht with rfl|rfl
  · have c := cnt.compl S
    rw [d.points,n] at c
    have := d.proper
    rw [cnt.card] at n c
    obtain ⟨x⟩ := card_pos_iff.mp (show 0<card {x // S x} by omega)
    obtain ⟨y⟩ := card_pos_iff.mp (show 0<card {x // ¬S x} by omega)
    have ne : x.val ≠ y.val := fun h => y.property (h ▸ x.property)
    obtain ⟨z,⟨⟨i,hi⟩,⟨j,hj⟩⟩,_⟩ := d.pairs _ _ ne
    have eq (k : Fin 3) : S (f z.1 z.2 k) ↔ k=i := by
      constructor
      · intro sm
        by_contra e
        have out := d.closed _ _ _ _ ((d.blockInjective z).ne e) sm
          (show S (f z.1 z.2 i) by rw [hi];exact x.property) ⟨k,rfl⟩ ⟨i,rfl⟩ j
        exact y.property (hj ▸ out)
      · rintro rfl
        rw [hi]; exact x.property
    refine ⟨z,?_⟩
    rw [cnt.card,card_congr (Equiv.subtypeEquivRight eq),card_subtype_eq]
  · rw [cnt.card] at n
    obtain ⟨x,y,ne⟩ := one_lt_card_iff.mp (show 1<card {x // S x} by omega)
    have diff : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    obtain ⟨z,⟨h1,h2⟩,_⟩ := d.pairs _ _ diff
    have all := d.closed _ _ _ _ diff x.property y.property h1 h2
    refine ⟨z,?_⟩
    have e : {i // S (f z.1 z.2 i)} ≃ Fin 3 := Equiv.subtypeUnivEquiv all
    rw [cnt.card,card_congr e,card_fin]

theorem peel (d : IsKirkmanWithSubsystem (6*s+3) (a+t) f S)
    (ht : t=1 ∨ t=3) : Piece s a 3 t 0 := by
  classical
  obtain ⟨z,sz⟩ := lineWith d ht
  let L := f z.1 z.2
  let H := fun x => x ∈ Set.range L
  let X := {x // ¬H x}
  let C := {r : R // r ≠ z.1}
  let W := {w : R × Fin b // w ≠ z}
  let V := fun i => S (L i)
  let M := fun x : X => S x.val
  let j : Fin 3 ≃ {x // H x} := Equiv.ofInjective L (d.blockInjective z)
  have sx : card X = 6*s := by
    unfold X
    rw [card_subtype_compl H,←card_congr j,d.points,card_fin]
    omega
  have nr : card R = 3*s+1 := by rw [d.rounds]; omega
  have nb : b = 2*s+1 := by rw [d.blocksPerRound]; omega
  have sc : card C = 3*s := by
    unfold C
    rw [card_subtype_compl (fun r => r=z.1),card_subtype_eq,nr];omega
  obtain ⟨g,hg⟩ := nameInit (card_fin 3) (P:=V) sz
  let F : Plus X 3 ≃ U :=
    ((Equiv.sumComm X (Fin 3)).trans (Equiv.sumCongr (g.symm.trans j) (Equiv.refl X))).trans
      (Equiv.sumCompl H)
  have hf (x) : Sum.elim M (Init t) x ↔ S (F x) := by
    rcases x with x|i
    · exact Iff.rfl
    · change Init t i ↔ V (g.symm i)
      rw [hg,g.apply_symm_apply]
  have count : cnt M = a := by
    have cc := cnt.congr F hf
    rw [cnt.sum,cnt.init (show t ≤ 3 by omega)] at cc
    exact Nat.add_right_cancel (cc.trans d.subpoints)
  let G : Extra C 3 ≃ R :=
    { toFun := Sum.elim Subtype.val (fun _ => z.1)
      invFun := fun r => if h : r ≠ z.1 then .inl ⟨r,h⟩ else .inr 0
      left_inv := by
        rintro (r|r)
        · simp [r.property]
        · simp;exact Fin.ext (by omega)
      right_inv := by
        intro r
        by_cases h : r = z.1 <;> simp [h] }
  let rnd := fun w : W => G.symm w.val.1
  let p := fun (w : W) i => F.symm (f w.val.1 w.val.2 i)
  have size : card W*3 = cost (card X) (card C) 3 0 := by
    unfold W
    rw [card_subtype_compl (fun w => w=z),card_subtype_eq,card_prod,card_fin,cost,sx,sc,nr,nb,
      show (3*s+1)*(2*s+1)=6*s^2+5*s+1 by ring,Nat.add_sub_cancel]
    norm_num
    ring
  have out (x : Plus X 3) (h : x.isLeft) : ¬ H (F x) := by
    rcases x with x|x
    · exact x.property
    · contradiction
  have cover : ∀ r x, needed 0 r x → ∃ w i, rnd w = r ∧ p w i = x := by
    intro r x need
    obtain ⟨⟨k,i⟩,hp⟩ := (d.parallel (G r)).surjective (F x)
    have ne : (G r,k) ≠ z := by
      intro e
      rcases need with h|h|h
      · have n := congrArg Prod.fst e
        rcases r with r|r
        · exact r.property n
        · contradiction
      · have he := congrArg (fun w : R × Fin b => f w.1 w.2 i) e
        exact out x h ⟨i,he.symm.trans hp⟩
      · contradiction
    exact ⟨⟨(G r,k),ne⟩,i,G.symm_apply_apply _,F.symm_apply_eq.mpr hp⟩
  have pairs : ∀ x y, x≠y → needed 0 x y → ∃ w i j, p w i=x ∧ p w j=y := by
    intro x y ne need
    obtain ⟨w,⟨⟨i,hi⟩,⟨k,hk⟩⟩,_⟩ := d.pairs _ _ (F.injective.ne ne)
    have nz : w ≠ z := by
      intro e;subst w
      rcases need with h|h|h
      · exact out x h ⟨i,hi⟩
      · exact out y h ⟨k,hk⟩
      · contradiction
    exact ⟨⟨w,nz⟩,i,k,F.symm_apply_eq.mpr hi,F.symm_apply_eq.mpr hk⟩
  have mark (w : W) : MarkedTriple (Sum.elim M (Init t)) (p w) := by
    intro i k l ne hi hk
    rw [hf] at hi hk ⊢
    simp only [p,Equiv.apply_symm_apply] at hi hk ⊢
    exact d.closed _ _ _ _ ((d.blockInjective w.val).ne ne) hi hk ⟨i,rfl⟩ ⟨k,rfl⟩ l
  exact Stock.wrap ⟨W,rnd,p,size,cover,pairs,mark⟩ sx sc count (by omega)

theorem Piece.cut (d : ExistsKTS (6*s+3) (a+t)) (ht : t=1 ∨ t=3) : Piece s a 3 t 0 := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := d
  exact peel d ht

end Frames.Embedding
