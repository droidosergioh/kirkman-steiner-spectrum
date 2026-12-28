import Frames.Plan

/-! A list with an arbitrary block type can be reshaped into rectangular
classes when incidence covers every point once per round by counting. -/

namespace Frames
open Function Fintype
variable {U C B : Type} [Fintype U] [Fintype C] [Fintype B]

theorem reshape (r : B → C) (p : B → Tri U) (mark : U → Prop)
    (size : card B*3 = card C * card U)
    (rounds : card C = (card U - 1)/2)
    (pairsSize : card C * (card U/3) * 6 = card U*card U-card U)
    (points : ∀ c x, ∃ b i, r b = c ∧ p b i = x)
    (pairs : ∀ x y, x ≠ y → ∃ b i j, p b i = x ∧ p b j = y)
    (closed : ∀ b, MarkedTriple mark (p b))
    (proper : Nat.card {x : U // mark x} < card U) :
    ExistsKTS (card U) (Nat.card {x : U // mark x}) := by
  classical
  let f (z : B × Fin 3) := (r z.1,p z.1 z.2)
  have bf : Bijective f := by
    refine (bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
    · rintro ⟨c,x⟩
      obtain ⟨b,i,hr,hp⟩ := points c x
      exact ⟨(b,i),Prod.ext hr hp⟩
    · simp only [card_prod,card_fin]; exact size
  let F (c : C) := {b : B // r b = c}
  let _ : ∀ c, Fintype (F c) := fun c => inferInstanceAs (Fintype {b : B // r b = c})
  let eval (c : C) (z : F c × Fin 3) := p z.1.val z.2
  have be (c : C) : Bijective (eval c) := by
    constructor
    · rintro ⟨⟨b,hb⟩,i⟩ ⟨⟨w,hw⟩,j⟩ h
      have eq : f (b,i) = f (w,j) := Prod.ext (hb.trans hw.symm) h
      obtain ⟨h1,h2⟩ := Prod.mk.inj (bf.injective eq)
      exact Prod.ext (Subtype.ext h1) h2
    · intro x
      obtain ⟨b,i,hr,hp⟩ := points c x
      exact ⟨(⟨b,hr⟩,i),hp⟩
  have fs (c : C) : card (F c) = card (Fin (card U/3)) := by
    have e := card_congr (Equiv.ofBijective _ (be c))
    rw [card_prod,card_fin] at e
    rw [card_fin]; omega
  let e (c : C) := equivOfCardEq (fs c).symm
  let sched (c : C) (i : Fin (card U/3)) := p (e c i).val
  have par (c : C) : Bijective (fun z : Fin (card U/3) × Fin 3 => sched c z.1 z.2) :=
    (be c).comp ((e c).prodCongr (Equiv.refl (Fin 3))).bijective
  refine ⟨U,C,inferInstance,inferInstance,_,sched,mark,rfl,rfl,proper,rounds,rfl,par,?_,
    fun c i => (closed _).inside⟩
  apply pairCounting sched pairsSize (fun c => (par c).injective)
  intro x y ne
  obtain ⟨b,i,j,hi,hj⟩ := pairs x y ne
  let a : F (r b) := ⟨b,rfl⟩
  refine ⟨(r b,(e (r b)).symm a),?_,?_⟩
  · exact ⟨i,by simp [sched,a,hi]⟩
  · exact ⟨j,by simp [sched,a,hj]⟩

end Frames
