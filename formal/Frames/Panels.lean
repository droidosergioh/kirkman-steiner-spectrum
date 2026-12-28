import Frames.Parts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A Kirkman frame with possibly unequal group sizes. Each weight is
one unit of six points and three missing rounds. The mark count, in
contrast, counts individual points. A zero weight denotes an empty group. -/
namespace Frames.Embedding
open Fintype Function

abbrev Vert {I : Type} (w : I → ℕ) := Σ i, Points (w i)
abbrev Round {I : Type} (w : I → ℕ) := Σ i, Days (w i)
def marked {I : Type} (w a : I → ℕ) (x : Vert w) := Init (a x.1) x.2

structure Panel {I : Type} [Fintype I] (w a : I → ℕ) where
  B : Type
  [enum : Fintype B]
  r : B → Round w
  p : B → Tri (Vert w)
  num : card B*3 + ∑ i, 18*(w i)^2 = 18*(∑ i, w i)^2
  limit : ∀ i, a i ≤ 6*w i
  cover : ∀ j x, j.1 ≠ x.1 → ∃ b i, r b = j ∧ p b i = x
  pairs : ∀ x y, x.1 ≠ y.1 → ∃ b i j, p b i=x ∧ p b j=y
  closed : ∀ b, MarkedTriple (marked w a) (p b)

attribute [instance] Panel.enum
def Ready {I : Type} [Fintype I] (w a : I → ℕ) := Nonempty (Panel w a)

variable {I : Type} [Fintype I] {w a : I → ℕ}

theorem countVert (w : I → ℕ) : card (Vert w) = 6*∑ i, w i := by
  simp only [card_sigma,card_fin,Finset.mul_sum]

theorem countRound (w : I → ℕ) : card (Round w) = 3*∑ i, w i := by
  simp only [card_sigma,card_fin,Finset.mul_sum]

theorem marks (h : ∀ i, a i ≤ 6*w i) : cnt (marked w a) = ∑ i, a i := by
  unfold marked
  rw [cnt.sigma (fun i => Init (v:=6*w i) (a i))]
  exact Finset.sum_congr rfl fun i _ => cnt.init (h i)

theorem Ready.move {J : Type} [Fintype J] (h : Ready w a)
    {u m : J → ℕ} (e : J ≃ I) (hw : ∀ i, u i=w (e i)) (ha : ∀ i, m i=a (e i)) :
    Ready u m := by
  obtain ⟨d⟩ := h
  have us : u=w ∘ e := funext hw
  have ms : m=a ∘ e := funext ha
  subst u;subst m
  let F : Vert (w ∘ e) ≃ Vert w := Equiv.sigmaCongrLeft (β:=fun i => Points (w i)) e
  let G : Round (w ∘ e) ≃ Round w := Equiv.sigmaCongrLeft (β:=fun i => Days (w i)) e
  refine ⟨⟨d.B,fun b => G.symm (d.r b),fun b i => F.symm (d.p b i),?_,
    fun i => d.limit (e i),?_,?_,?_⟩⟩
  · rw [show (∑ i, (w ∘ e) i) = ∑ i, w i from e.sum_comp w,
      show (∑ i, 18*((w ∘ e) i)^2) = ∑ i, 18*(w i)^2 from e.sum_comp (fun i => 18*(w i)^2)]
    exact d.num
  · intro j x ne
    obtain ⟨b,i,hr,hp⟩ := d.cover (G j) (F x) (e.injective.ne ne)
    exact ⟨b,i,G.symm_apply_eq.mpr hr,F.symm_apply_eq.mpr hp⟩
  · intro x y ne
    obtain ⟨b,i,j,hp,hq⟩ := d.pairs (F x) (F y) (e.injective.ne ne)
    exact ⟨b,i,j,F.symm_apply_eq.mpr hp,F.symm_apply_eq.mpr hq⟩
  · intro b
    refine liftMark F.symm ?_ (d.closed b)
    intro x
    obtain ⟨y,rfl⟩ := F.surjective x
    rw [F.symm_apply_apply]
    exact Iff.rfl

theorem Ready.bundle {X C : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (C i)]
    (M : ∀ i, X i → Prop)
    (sx : ∀ i, card (X i)=6*w i) (sc : ∀ i, card (C i)=3*w i)
    (mass : ∀ i, cnt (M i)=a i)
    {B : Type} [Fintype B] (r : B → Sigma C) (p : B → Tri (Sigma X))
    (num : card B*3 + ∑ i, 18*(w i)^2 = 18*(∑ i,w i)^2)
    (cover : ∀ (j : Sigma C) (x : Sigma X), j.1 ≠ x.1 → ∃ b i, r b=j ∧ p b i=x)
    (pairs : ∀ x y : Sigma X, x.1 ≠ y.1 → ∃ b i j, p b i=x ∧ p b j=y)
    (closed : ∀ b, MarkedTriple (fun z => M z.1 z.2) (p b)) :
    Ready w a := by
  classical
  choose f hf using fun i => nameInit (sx i) (mass i)
  let g (i) : C i ≃ Days (w i) := equivOfCardEq ((sc i).trans (card_fin _).symm)
  let F : Sigma X ≃ Vert w := Equiv.sigmaCongrRight f
  let G : Sigma C ≃ Round w := Equiv.sigmaCongrRight g
  refine ⟨⟨B,fun b => G (r b),fun b i => F (p b i),num,?_,?_,?_,?_⟩⟩
  · intro i
    rw [← mass i,←sx i]
    exact cnt.le _
  · intro j x ne
    obtain ⟨j,rfl⟩ := G.surjective j
    obtain ⟨x,rfl⟩ := F.surjective x
    obtain ⟨b,i,h1,h2⟩ := cover j x ne
    exact ⟨b,i,congrArg G h1,congrArg F h2⟩
  · intro x y ne
    obtain ⟨x,rfl⟩ := F.surjective x
    obtain ⟨y,rfl⟩ := F.surjective y
    obtain ⟨b,i,j,h1,h2⟩ := pairs x y ne
    exact ⟨b,i,j,congrArg F h1,congrArg F h2⟩
  · exact fun b => liftMark F (fun z => hf z.1 z.2) (closed b)

end Frames.Embedding
