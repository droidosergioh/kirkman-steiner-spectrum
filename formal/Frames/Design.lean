import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! A Kirkman triple system is specified as a rectangular schedule of triples.
Each round lists every point once. Every two different points occur together
in exactly one block of the entire schedule. The specified subsystem contains
the whole of any block in which two of its points occur. -/

namespace Frames
open Function Fintype

abbrev Tri (U : Type) := Fin 3 → U

def tri {U : Type} (x y z : U) : Tri U :=
  fun i => if i = 0 then x else if i = 1 then y else z

def Has {U : Type} (b : Tri U) (x : U) : Prop := ∃ i, b i = x

@[simp] theorem has_tri {U : Type} (a b c x : U) :
    Has (tri a b c) x ↔ a = x ∨ b = x ∨ c = x := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [tri] at hi <;> simp [hi]
  · rintro (ha|hb|hc)
    · exact ⟨0,ha⟩
    · exact ⟨1,hb⟩
    · exact ⟨2,hc⟩

/-- The diagonal of the full product is a copy of the ground set. -/
theorem offCard (U : Type) [Fintype U] [DecidableEq U] :
    card {p : U × U // p.1 ≠ p.2} = card U * card U - card U := by
  let e : U ≃ {p : U × U // p.1 = p.2} :=
    { toFun := fun u => ⟨(u,u),rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.property) }
  rw [card_subtype_compl (fun p : U × U => p.1 = p.2), card_prod, ← card_congr e]

variable {U C : Type} {b : ℕ}

def Meet (f : C → Fin b → Tri U) (x y : U) (z : C × Fin b) : Prop :=
  Has (f z.1 z.2) x ∧ Has (f z.1 z.2) y

def Inside (S : U → Prop) (t : Tri U) : Prop :=
  ∀ x y, x ≠ y → S x → S y → Has t x → Has t y → ∀ i, S (t i)

/-- The standard incidence conditions, including uniqueness, for a resolution
with a distinguished proper Steiner triple subsystem. -/
structure IsKirkmanWithSubsystem [Fintype U] [Fintype C]
    (v u : ℕ) (f : C → Fin b → Tri U) (S : U → Prop) : Prop where
  points : card U = v
  subpoints : Nat.card {x : U // S x} = u
  proper : u < v
  rounds : card C = (v-1)/2
  blocksPerRound : b = v/3
  parallel : ∀ c, Bijective (fun z : Fin b × Fin 3 => f c z.1 z.2)
  pairs : ∀ x y : U, x ≠ y → ∃! z : C × Fin b, Meet f x y z
  closed : ∀ c i, Inside S (f c i)

/-- Existence statement in terms of orders alone. -/
def ExistsKTS (v u : ℕ) : Prop :=
  ∃ (V R : Type) (_ : Fintype V) (_ : Fintype R) (k : ℕ)
    (F : R → Fin k → Tri V) (S : V → Prop), IsKirkmanWithSubsystem v u F S

theorem pairCounting [Fintype U] [Fintype C] (f : C → Fin b → Tri U)
    (size : card C * b * 6 = card U * card U - card U)
    (rounds : ∀ c, Injective (fun z : Fin b × Fin 3 => f c z.1 z.2))
    (cover : ∀ x y : U, x ≠ y → ∃ z, Meet f x y z) :
    ∀ x y : U, x ≠ y → ∃! z, Meet f x y z := by
  classical
  let D := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let phi : (C × Fin b) × D → {p : U × U // p.1 ≠ p.2} :=
    fun z => ⟨(f z.1.1 z.1.2 z.2.val.1,f z.1.1 z.1.2 z.2.val.2), by
      intro h
      have hh := @rounds z.1.1 (z.1.2,z.2.val.1) (z.1.2,z.2.val.2) h
      exact z.2.property (congrArg Prod.snd hh)⟩
  have cardEq : card ((C × Fin b) × D) = card {p : U × U // p.1 ≠ p.2} := by
    simp only [card_prod, D, offCard, card_fin]
    exact size
  have sur : Surjective phi := by
    rintro ⟨⟨x,y⟩,hne⟩
    obtain ⟨z,⟨i,hi⟩,⟨j,hj⟩⟩ := cover x y hne
    have ne : i ≠ j := fun e => hne (hi.symm.trans ((congrArg (f z.1 z.2) e).trans hj))
    exact ⟨(z,⟨(i,j),ne⟩),Subtype.ext (Prod.ext hi hj)⟩
  have inj := ((bijective_iff_surjective_and_card phi).mpr ⟨sur,cardEq⟩).injective
  intro x y hne
  obtain ⟨z,hz⟩ := cover x y hne
  refine ⟨z,hz,?_⟩
  rintro w ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hz
  have ne : i ≠ j := fun e => hne (hi.symm.trans ((congrArg (f z.1 z.2) e).trans hj))
  have ne' : k ≠ l := fun e => hne (hk.symm.trans ((congrArg (f w.1 w.2) e).trans hl))
  have eq : phi (w,⟨(k,l),ne'⟩) = phi (z,⟨(i,j),ne⟩) :=
    Subtype.ext (Prod.ext (hk.trans hi.symm) (hl.trans hj.symm))
  exact congrArg Prod.fst (inj eq)

end Frames
