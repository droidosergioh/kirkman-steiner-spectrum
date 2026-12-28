import Frames.Tile
import Frames.Maximum

/-! Delete one block of a subsystem. Its three points become common points
and its class becomes the last (partial) class in a filling. The other
classes can now be matched with holes of a frame. -/
namespace Frames.Fano
open Fintype Function

abbrev V (X : Type) := Old X ⊕ Fin 3
abbrev C (X : Type) := Option (Round X)

structure Cut (X : Type) [Fintype X] where
  B : Type
  [enum : Fintype B]
  r : B → C X
  p : B → Tri (V X)
  M : V X → Prop
  num : card B*3 = 18*card X^2 + 15*card X
  old : ∀ (c : C X) (x : Old X), ∃ b i, r b = c ∧ p b i = .inl x
  new : ∀ (c : Round X) (j : Fin 3), ∃ b i, r b = some c ∧ p b i = .inr j
  pairs : ∀ (x : Old X) (y : V X), Sum.inl x ≠ y →
    ∃ b i j, p b i = .inl x ∧ p b j = y
  apart : ∀ b i j a e, p b i = .inr a → p b j = .inr e → i = j
  mark : ∀ b, MarkedTriple M (p b)
  shared : ∀ a, M (.inr a)
attribute [instance] Cut.enum

namespace Cut

variable {X : Type} [Fintype X]

noncomputable def weight (d : Cut X) := Nat.card {x : V X // d.M x}

def empty (X : Type) [Fintype X] (z : card X = 0) : Cut X where
  B := Fin 0
  r := Fin.elim0
  p := Fin.elim0
  M _ := True
  num := by simp [z]
  old _ x := False.elim ((card_eq_zero_iff.mp z).false x.1)
  new c _ := False.elim ((card_eq_zero_iff.mp z).false c.1)
  pairs x _ _ := False.elim ((card_eq_zero_iff.mp z).false x.1)
  apart b := Fin.elim0 b
  mark b := Fin.elim0 b
  shared _ := trivial

variable {U R : Type} [Fintype U] [Fintype R] {k u : ℕ}
    {f : R → Fin k → Tri U} {S : U → Prop}

/-- Name the three points in a specified block, with the other points
parametrized by the six-point bundles in X. -/
theorem pointEquiv (sz : card U = 6*card X+3) (b : Tri U) (bi : Injective b) :
    ∃ e : V X ≃ U, (∀ a, e (.inr a) = b a) ∧ (∀ x i, e (.inl x) ≠ b i) := by
  classical
  let W := Set.range b
  let p := fun u => u ∈ W
  let j : Fin 3 ≃ {u // p u} := Equiv.ofInjective b bi
  have num : card {u // ¬p u} = card (Old X) := by
    rw [card_subtype_compl p,← card_congr j,sz,card_fin,card_prod,card_fin]
    omega
  let a := equivOfCardEq num.symm
  let e := ((Equiv.sumComm (Old X) (Fin 3)).trans (Equiv.sumCongr j a)).trans (Equiv.sumCompl p)
  refine ⟨e,fun _ => rfl,?_⟩
  intro x i eq
  exact (a x).property ⟨i,eq.symm⟩

theorem remove (d : IsKirkmanWithSubsystem (6*card X+3) u f S)
    (lo : 2 ≤ u) : ∃ t : Cut X, t.weight = u := by
  classical
  have hcard : card {x : U // S x} = u := by rw [← Nat.card_eq_fintype_card,d.subpoints]
  obtain ⟨a,b,ab⟩ := one_lt_card_iff.mp (show 1 < card {x : U // S x} by omega)
  have ne : a.val ≠ b.val := fun h => ab (Subtype.ext h)
  obtain ⟨z,⟨ha,hb⟩,_⟩ := d.pairs _ _ ne
  let line := f z.1 z.2
  have inside (i) : S (line i) := d.closed _ _ _ _ ne a.property b.property ha hb i
  obtain ⟨E,hi,ho⟩ := pointEquiv (X:=X) d.points line (d.blockInjective z)
  have cr : card R = 3*card X+1 := by rw [d.rounds]; omega
  have nk : k = 2*card X+1 := by rw [d.blocksPerRound]; omega
  have size : card (Round X) = card {c : R // c ≠ z.1} := by
    rw [card_prod,card_fin,card_subtype_compl (fun c => c = z.1),card_subtype_eq,cr]
    omega
  let H : C X ≃ R := (Equiv.optionCongr (equivOfCardEq size)).trans (Equiv.optionSubtypeNe z.1)
  have first : H none = z.1 := rfl
  let B := {w : R × Fin k // w ≠ z}
  let round := fun w : B => H.symm w.val.1
  let block := fun (w : B) (i : Fin 3) => E.symm (f w.val.1 w.val.2 i)
  have num : card B*3 = 18*card X^2 + 15*card X := by
    unfold B
    rw [card_subtype_compl (fun w => w = z),card_subtype_eq,card_prod,card_fin,cr,nk]
    rw [show (3*card X+1)*(2*card X+1) = 6*card X^2+5*card X+1 by ring,Nat.add_sub_cancel]
    ring
  have old (c : C X) (x : Old X) : ∃ w i, round w = c ∧ block w i = .inl x := by
    obtain ⟨⟨j,l⟩,hp⟩ := (d.parallel (H c)).surjective (E (.inl x))
    have nz : (H c,j) ≠ z := by
      intro h
      have hh := congrArg (fun w : R × Fin k => f w.1 w.2 l) h
      exact ho x l (hp.symm.trans hh)
    exact ⟨⟨(H c,j),nz⟩,l,H.symm_apply_apply _,E.symm_apply_eq.mpr hp⟩
  have extra (c : Round X) (a : Fin 3) : ∃ w i, round w = some c ∧ block w i = .inr a := by
    obtain ⟨⟨j,l⟩,hp⟩ := (d.parallel (H (some c))).surjective (E (.inr a))
    have nz : (H (some c),j) ≠ z := by
      intro h
      have bad : some c = none := H.injective ((congrArg Prod.fst h).trans first.symm)
      contradiction
    exact ⟨⟨(H (some c),j),nz⟩,l,H.symm_apply_apply _,E.symm_apply_eq.mpr hp⟩
  have pair (x : Old X) (y : V X) (h : Sum.inl x ≠ y) :
      ∃ w i j, block w i = .inl x ∧ block w j = y := by
    obtain ⟨w,⟨⟨i,hx⟩,⟨j,hy⟩⟩,_⟩ := d.pairs _ _ (E.injective.ne h)
    have nz : w ≠ z := by
      intro e
      subst w
      exact ho x i hx.symm
    exact ⟨⟨w,nz⟩,i,j,E.symm_apply_eq.mpr hx,E.symm_apply_eq.mpr hy⟩
  have apart (w : B) (i j a e : Fin 3)
      (g : block w i = .inr a) (l : block w j = .inr e) : i = j := by
    have qa := (E.symm_apply_eq.mp g).trans (hi a)
    have qe := (E.symm_apply_eq.mp l).trans (hi e)
    by_contra hn
    have diff : line a ≠ line e :=
      fun h => hn (d.blockInjective w.val (qa.trans (h.trans qe.symm)))
    exact w.property ((d.pairs _ _ diff).unique
      ⟨⟨i,qa⟩,⟨j,qe⟩⟩ ⟨⟨a,rfl⟩,⟨e,rfl⟩⟩)
  let M := fun x => S (E x)
  have mark (w : B) : MarkedTriple M (block w) := by
    intro i j l hn h1 h2
    simp only [M,block,Equiv.apply_symm_apply] at h1 h2 ⊢
    exact d.closed _ _ _ _ ((d.blockInjective w.val).ne hn)
      h1 h2 ⟨i,rfl⟩ ⟨j,rfl⟩ l
  have sh (a) : M (.inr a) := by simp only [M,hi]; exact inside a
  refine ⟨⟨B,round,block,M,num,old,extra,pair,apart,mark,sh⟩,?_⟩
  exact (Nat.card_congr (Equiv.subtypeEquiv E (p:=M) (q:=S) (fun _ => Iff.rfl))).trans d.subpoints

theorem ofKTS (h : ExistsKTS (6*card X+3) u) (lo : 2 ≤ u) : ∃ d : Cut X, d.weight = u := by
  obtain ⟨_,_,_,_,_,_,_,d⟩ := h
  exact remove d lo

end Cut
end Frames.Fano
