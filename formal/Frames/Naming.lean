import Frames.Small

/-! Relabeling finite sets with a specified subset. The private points
of a group are always numbered with all marked points first. -/
namespace Frames.Embedding
open Fintype Function

abbrev Init {v : ℕ} (a : ℕ) : Fin v → Prop := Small.marked a

noncomputable def cnt {X : Type} (P : X → Prop) := Nat.card {x // P x}

variable {X Y I : Type} {V : I → Type} {v a : ℕ}

theorem cnt.init (le : a ≤ v) : cnt (Init (v:=v) a) = a := Small.innerCount le

theorem cnt.card [Fintype X] (P : X → Prop) [Fintype {x // P x}] :
    cnt P = Fintype.card {x // P x} := Nat.card_eq_fintype_card

theorem cnt.congr {P : X → Prop} {Q : Y → Prop} (e : X ≃ Y) (h : ∀ x, P x ↔ Q (e x)) :
    cnt P = cnt Q := Nat.card_congr (Equiv.subtypeEquiv e h)

theorem cnt.sum [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    cnt (Sum.elim P Q) = cnt P + cnt Q := by
  classical
  have E : {z // Sum.elim P Q z} ≃ {x // P x} ⊕ {y // Q y} := Equiv.subtypeSum
  rw [cnt.card,cnt.card P,cnt.card Q,card_congr E,card_sum]

theorem cnt.sigma [Fintype I] [∀ i, Fintype (V i)] (P : ∀ i, V i → Prop) :
    cnt (fun x : Sigma V => P x.1 x.2) = ∑ i, cnt (P i) := by
  classical
  let e : {x : Sigma V // P x.1 x.2} ≃ (Σ i, {y : V i // P i y}) := {
    toFun x := ⟨x.val.1,x.val.2,x.property⟩
    invFun y := ⟨⟨y.1,y.2.val⟩,y.2.property⟩
    left_inv x := rfl
    right_inv y := rfl }
  rw [cnt.card,card_congr e,card_sigma]
  exact Finset.sum_congr rfl fun i _ => (cnt.card _).symm

theorem cnt.le [Fintype X] (P : X → Prop) : cnt P ≤ Fintype.card X := by
  classical
  rw [cnt.card]
  exact card_subtype_le _

theorem cnt.none [Fintype X] : cnt (fun _ : X => False) = 0 := by
  classical
  rw [cnt.card]
  simp

theorem cnt.compl [Fintype X] (P : X → Prop) :
    cnt (fun x => ¬P x) + cnt P = Fintype.card X := by
  classical
  rw [cnt.card,cnt.card P,card_subtype_compl P]
  exact Nat.sub_add_cancel (card_subtype_le _)

theorem names [Fintype X] [Fintype Y] {P : X → Prop} {Q : Y → Prop}
    (size : card X = card Y) (count : cnt P = cnt Q) :
    ∃ e : X ≃ Y, ∀ x, P x ↔ Q (e x) := by
  classical
  rw [cnt.card,cnt.card Q] at count
  have rest : card {x // ¬P x} = card {y // ¬Q y} := by
    rw [card_subtype_compl P,card_subtype_compl Q,size,count]
  let f := equivOfCardEq count
  let g := equivOfCardEq rest
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl Q))
  refine ⟨e,?_⟩
  intro x
  obtain ⟨w,rfl⟩ := (Equiv.sumCompl P).surjective x
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases w with y|y
  · exact iff_of_true y.property (f y).property
  · exact iff_of_false y.property (g y).property

theorem nameInit [Fintype X] {P : X → Prop} (sz : card X = v) (num : cnt P = a) :
    ∃ e : X ≃ Fin v, ∀ x, P x ↔ Init a (e x) := by
  have le : a ≤ v := num ▸ sz ▸ cnt.le P
  exact names (sz.trans (card_fin _).symm) (num.trans (cnt.init le).symm)

theorem liftMark {P : X → Prop} {Q : Y → Prop} {p : Tri X}
    (e : X → Y) (ok : ∀ x, P x ↔ Q (e x)) (h : MarkedTriple P p) :
    MarkedTriple Q (fun i => e (p i)) :=
  fun i j k ne hi hj => (ok _).mp (h i j k ne ((ok _).mpr hi) ((ok _).mpr hj))

end Frames.Embedding
