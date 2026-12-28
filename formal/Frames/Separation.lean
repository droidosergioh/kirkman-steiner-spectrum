import Frames.Panels

/-! Equality in the elementary incidence counts. In particular a frame
can be used with an arbitrary set of marks in any one group. -/
namespace Frames.Embedding
open Fintype Function

theorem tight {U B : Type} [Fintype U] [Fintype B] (p : B → Tri U) (E : U → U → Prop)
    (diff : ∀ x y, E x y → x ≠ y)
    (num : cnt (fun q : U × U => E q.1 q.2) = card B*6)
    (cover : ∀ x y, E x y → ∃ b i j, p b i=x ∧ p b j=y) :
    ∀ b i j, i ≠ j → E (p b i) (p b j) := by
  classical
  let L := {q : U × U // E q.1 q.2}
  let Z := {q : Fin 3 × Fin 3 // q.1≠q.2}
  choose b i j hi hj using fun q : L => cover q.val.1 q.val.2 q.property
  have ne (q : L) : i q ≠ j q := by
    intro e
    exact diff _ _ q.property ((hi q).symm.trans ((congrArg (p (b q)) e).trans (hj q)))
  let f (q : L) : B × Z := (b q,⟨(i q,j q),ne q⟩)
  let g (z : B × Z) := (p z.1 z.2.val.1,p z.1 z.2.val.2)
  have gf (q : L) : g (f q) = q.val := Prod.ext (hi q) (hj q)
  have inj : Injective f := by
    intro x y he
    exact Subtype.ext ((gf x).symm.trans ((congrArg g he).trans (gf y)))
  have eq : card L = card (B × Z) := by
    have sz : card Z = 6 := by rw [offCard,card_fin]
    rw [card_prod,sz,←num,cnt.card]
  have onto := ((bijective_iff_injective_and_card _).mpr ⟨inj,eq⟩).surjective
  intro u s t st
  obtain ⟨q,hq⟩ := onto (u,⟨(s,t),st⟩)
  have H := q.property
  change E (g (u,⟨(s,t),st⟩)).1 (g (u,⟨(s,t),st⟩)).2
  rw [← hq,gf]
  exact H

variable {I : Type} [Fintype I] {w a : I → ℕ}

theorem Panel.apart (d : Panel w a) (b : d.B) (i j : Fin 3) (ne : i ≠ j) :
    (d.p b i).1 ≠ (d.p b j).1 := by
  classical
  let E := fun x y : Vert w => x.1 ≠ y.1
  refine tight d.p E (fun x y h e => h (congrArg Sigma.fst e)) ?_ d.pairs b i j ne
  let same := fun z : Vert w × Vert w => z.1.1=z.2.1
  let f (z : Σ k, Points (w k) × Points (w k)) : {z // same z} :=
    ⟨(⟨z.1,z.2.1⟩,⟨z.1,z.2.2⟩),rfl⟩
  have bij : Bijective f := by
    constructor
    · rintro ⟨l,x,y⟩ ⟨k,s,t⟩ he
      simp only [f,Subtype.mk.injEq,Prod.mk.injEq,Sigma.mk.injEq] at he
      rcases he with ⟨⟨rfl,hx⟩,_,hy⟩
      rw [eq_of_heq hx,eq_of_heq hy]
    · rintro ⟨⟨⟨l,x⟩,⟨k,y⟩⟩,h⟩
      change l=k at h
      subst k
      exact ⟨⟨l,x,y⟩,rfl⟩
  have aux : cnt same = 2*∑ k, 18*(w k)^2 := by
    rw [cnt.card,← card_congr (Equiv.ofBijective f bij),card_sigma,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [card_prod,card_fin]
    ring
  have e := cnt.compl same
  rw [aux,card_prod,countVert] at e
  have ar : 6*(∑ i, w i)*(6*∑ i, w i) = 2*(18*(∑ i,w i)^2) := by ring
  rw [ar,← d.num] at e
  change cnt (fun z => ¬same z) = _
  omega

theorem Ready.only (h : Ready w a) {m : I → ℕ} (le : ∀ i, m i ≤ 6*w i)
    (one : ∀ i j, 0<m i → 0<m j → i=j) : Ready w m := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.B,d.r,d.p,d.num,le,d.cover,d.pairs,?_⟩⟩
  intro b i j _ ne hi hj
  exact (d.apart b i j ne (one _ _ (Nat.zero_lt_of_lt hi) (Nat.zero_lt_of_lt hj))).elim

theorem Ready.blank (h : Ready w a) : Ready w (fun _ => 0) :=
  h.only (by simp) (by simp)

end Frames.Embedding
