import Frames.Spectra
import Frames.Full

/-! Count ordered pairs inside the distinguished subsystem. -/
namespace Frames
open Fintype Function

namespace IsKirkmanWithSubsystem
variable {U C : Type} [Fintype U] [Fintype C] {v u b : ℕ}
    {f : C → Fin b → Tri U} {S : U → Prop}
    (d : IsKirkmanWithSubsystem v u f S)
include d

theorem internal : ∃ n, u*u = u+n*6 := by
  classical
  let W := {x : U // S x}
  let T := {z : C × Fin b // ∀ i, S (f z.1 z.2 i)}
  let P (z : T) (i : Fin 3) : W := ⟨f z.val.1 z.val.2 i,z.property i⟩
  let D := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let F : T × D → {p : W × W // p.1 ≠ p.2} := fun a =>
    ⟨(P a.1 a.2.val.1,P a.1 a.2.val.2),fun e =>
      a.2.property (d.blockInjective a.1.val (congrArg Subtype.val e))⟩
  have bij : Bijective F := by
    constructor
    · rintro ⟨z,⟨⟨i,j⟩,ij⟩⟩ ⟨w,⟨⟨k,l⟩,_⟩⟩ hh
      have eq : (P z i,P z j) = (P w k,P w l) := congrArg Subtype.val hh
      have e : (P z i).val = (P w k).val := congrArg Subtype.val (congrArg Prod.fst eq)
      have t : (P z j).val = (P w l).val := congrArg Subtype.val (congrArg Prod.snd eq)
      have ne : (P z i).val ≠ (P z j).val := fun h => ij (d.blockInjective z.val h)
      have zw : z=w := Subtype.ext ((d.pairs _ _ ne).unique
        ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ ⟨⟨k,e.symm⟩,⟨l,t.symm⟩⟩)
      subst w
      exact Prod.ext rfl (Subtype.ext (Prod.ext (d.blockInjective z.val e)
        (d.blockInjective z.val t)))
    · rintro ⟨⟨x,y⟩,ne⟩
      have h : x.val ≠ y.val := fun e => ne (Subtype.ext e)
      obtain ⟨z,⟨hi,hj⟩,_⟩ := d.pairs _ _ h
      let a : T := ⟨z,d.closed _ _ _ _ h x.property y.property hi hj⟩
      obtain ⟨i,ei⟩ := hi
      obtain ⟨j,ej⟩ := hj
      have w : i ≠ j := by rintro rfl; exact h (ei.symm.trans ej)
      exact ⟨(a,⟨(i,j),w⟩),Subtype.ext (Prod.ext (Subtype.ext ei) (Subtype.ext ej))⟩
  have count : card W=u := by rw [← Nat.card_eq_fintype_card]; exact d.subpoints
  have num := card_congr (Equiv.ofBijective F bij)
  have size : card D=6 := by unfold D; rw [offCard,card_fin]
  rw [card_prod,size,offCard,count] at num
  have z : u ≤ u*u := Nat.le_mul_self _
  exact ⟨card T,by omega⟩

theorem residues (p : 0 < u) : u%6=1 ∨ u%6=3 := by
  have h := d.odd p
  obtain ⟨n,e⟩ := d.internal
  have g : (u*u)%3=u%3 := by omega
  rw [Nat.mul_mod] at g
  by_cases a : u%3=2
  · rw [a] at g
    contradiction
  omega

end IsKirkmanWithSubsystem

theorem subsystemNecessary {v u : ℕ} (p : 0 < u) (h : ExistsKTS v u) :
    v%6=3 ∧ (u%6=1 ∨ u%6=3) ∧ 2*u+1 ≤ v := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := id h
  have e := d.upperBound
  exact ⟨admissible h (by omega),d.residues p,by omega⟩

end Frames
