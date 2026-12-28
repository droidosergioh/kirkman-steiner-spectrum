import Frames.Universal

/-! No larger proper subsystem is possible. An outside point needs
different rounds to meet distinct marked points. At a marked point the
other marked points are paired by the blocks through it. -/

namespace Frames
open Fintype Function

namespace IsKirkmanWithSubsystem
variable {U C : Type} [Fintype U] [Fintype C] {v u b : ℕ}
    {f : C → Fin b → Tri U} {S : U → Prop}
    (d : IsKirkmanWithSubsystem v u f S)

include d

theorem upperBound : u ≤ (v-1)/2 := by
  classical
  have count : card {x : U // S x} = u := by rw [← Nat.card_eq_fintype_card,d.subpoints]
  have pos : 0 < card {x : U // ¬ S x} := by
    rw [card_subtype_compl S,d.points,count]
    exact Nat.sub_pos_of_lt d.proper
  obtain ⟨⟨a,ha⟩⟩ := card_pos_iff.mp pos
  have meets (x : {x : U // S x}) : ∃ z, Meet f a x.val z :=
    (d.pairs a x.val (by intro h; exact ha (h.symm ▸ x.property))).exists
  choose z hz using meets
  have inj : Injective (fun x => (z x).1) := by
    intro x y he
    change (z x).1 = (z y).1 at he
    obtain ⟨i,hi⟩ := (hz x).1
    obtain ⟨j,hj⟩ := (hz y).1
    rw [← he] at hj
    have eq := (d.parallel (z x).1).injective
      (a₁ := ((z x).2,i)) (a₂ := ((z y).2,j)) (hi.trans hj.symm)
    have ez : z x = z y := Prod.ext he (congrArg Prod.fst eq)
    apply Subtype.ext
    by_contra ne
    have hy := (hz y).2
    rw [← ez] at hy
    have closed := d.closed _ _ _ _ ne x.property y.property (hz x).2 hy
    exact ha (hi ▸ closed i)
  rw [← count,← d.rounds]
  exact card_le_of_injective _ inj

theorem blockInjective (z : C × Fin b) : Injective (f z.1 z.2) := by
  intro i j h
  have eq := (d.parallel z.1).injective (a₁ := (z.2,i)) (a₂ := (z.2,j)) h
  exact congrArg Prod.snd eq

theorem odd (positive : 0 < u) : u%2 = 1 := by
  classical
  let W := {x : U // S x}
  have count : card W = u := by rw [← Nat.card_eq_fintype_card]; exact d.subpoints
  obtain ⟨a⟩ := card_pos_iff.mp (count.symm ▸ positive : 0 < card W)
  let T := {z : C × Fin b // Has (f z.1 z.2) a.val ∧ ∀ j, S (f z.1 z.2 j)}
  have existsPos (t : T) : ∃ i, f t.val.1 t.val.2 i = a.val := t.property.1
  choose p hp using existsPos
  let partner (t : T) (j : Fin 2) := f t.val.1 t.val.2 ((p t).succAbove j)
  have different (t : T) (j : Fin 2) : partner t j ≠ a.val := by
    intro h
    exact Fin.succAbove_ne (p t) j (d.blockInjective t.val (h.trans (hp t).symm))
  let m : T × Fin 2 → {x : W // x ≠ a} := fun z =>
    ⟨⟨partner z.1 z.2,z.1.property.2 _⟩,fun e => different z.1 z.2 (congrArg Subtype.val e)⟩
  have bij : Bijective m := by
    constructor
    · rintro ⟨t,i⟩ ⟨w,j⟩ h
      have hh : partner t i = partner w j :=
        congrArg Subtype.val (congrArg Subtype.val h)
      have tw : t = w := by
        apply Subtype.ext
        exact (d.pairs a.val (partner t i) (Ne.symm (different t i))).unique
          ⟨t.property.1,⟨_,rfl⟩⟩ ⟨w.property.1,⟨_,hh.symm⟩⟩
      subst w
      exact Prod.ext rfl (Fin.succAbove_right_injective (d.blockInjective t.val hh))
    · rintro ⟨y,ne⟩
      have h : a.val ≠ y.val := fun e => ne (Subtype.ext e.symm)
      obtain ⟨z,⟨ha,hy⟩,_⟩ := d.pairs _ _ h
      let t : T := ⟨z,ha,d.closed _ _ _ _ h a.property y.property ha hy⟩
      obtain ⟨j,hj⟩ := hy
      have hne : j ≠ p t := by
        intro e
        have hh := (congrArg (f z.1 z.2) e).symm.trans hj
        exact h ((hp t).symm.trans hh)
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hne
      refine ⟨(t,k),Subtype.ext (Subtype.ext ?_)⟩
      change f z.1 z.2 ((p t).succAbove k) = y.val
      rw [hk,hj]
  have num := card_congr (Equiv.ofBijective m bij)
  rw [card_prod,card_fin,card_subtype_compl (fun x : W => x = a),card_subtype_eq,count] at num
  omega

end IsKirkmanWithSubsystem

/-- Attainment and optimality over every system of this order. -/
theorem maximum (k : ℕ) :
    ExistsKTS (12*k+9) (6*k+3) ∧ ∀ u, ExistsKTS (12*k+9) u → u ≤ 6*k+3 := by
  refine ⟨everyK k,?_⟩
  rintro u ⟨V,R,a,b,t,f,S,h⟩
  have bound := h.upperBound
  by_cases pos : 0 < u
  · have odd := h.odd pos
    omega
  · omega

end Frames
