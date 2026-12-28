import Frames.Erase
import Frames.Full

/-! The gap-three construction has a useful nine-point part. Pick one
of its groups, together with the three new points, and omit just the
twelve blocks on those points. This leaves three marks in the hole. -/
namespace Frames.Embedding.Reserve
open Fintype
open Fill (V C B)
variable {I : Type} [Fintype I]

def proj (e : V Unit ≃ Fin 9) : V (Option I) → Plus (Cell I J) 9
  | .inl (b,some i,j) => .inl (b,i,j)
  | .inl (b,none,j) => .inr (e (.inl (b,(),j)))
  | .inr x => .inr (e (.inr x))

def slot (g : Option J ≃ Fin (9/2)) : C (Option I) → Extra (Slot I J) 9
  | some (some i,j) => .inl (i,j)
  | some (none,j) => .inr (g (some j))
  | none => .inr (g none)

omit [Fintype I] in
theorem ontoP (e : V Unit ≃ Fin 9) : Function.Surjective (proj (I:=I) e) := by
  rintro (⟨b,i,j⟩|k)
  · exact ⟨.inl (b,some i,j),rfl⟩
  obtain ⟨⟨b,_,j⟩|l,rfl⟩ := e.surjective k
  · exact ⟨.inl (b,none,j),rfl⟩
  · exact ⟨.inr l,rfl⟩

omit [Fintype I] in
theorem ontoR (g : Option J ≃ Fin (9/2)) : Function.Surjective (slot (I:=I) g) := by
  rintro (⟨i,j⟩|k)
  · exact ⟨some (some i,j),rfl⟩
  obtain ⟨_|j,rfl⟩ := g.surjective k
  · exact ⟨none,rfl⟩
  · exact ⟨some (none,j),rfl⟩

abbrev Lost := (J × J) ⊕ Bool ⊕ Unit

variable (d : Plan (Option I) J)
def omitBlock : Lost → B d
  | .inl (j,k) => .inr (.inl ((none,j),k))
  | .inr (.inl b) => .inr (.inr (.inl (none,b)))
  | .inr (.inr u) => .inr (.inr (.inr u))

theorem inj : Function.Injective (omitBlock d) := by
  rintro (⟨a,b⟩|s|u) (⟨x,y⟩|t|v) <;> simp [omitBlock]

def keep (b : B d) := b ∉ Set.range (omitBlock d)
abbrev Left := {b // keep d b}

theorem size [Fintype (Left d)] :
    card (Left d)*3 = cost (card (Cell I J)) (card (Slot I J)) 9 0 := by
  classical
  let e : Lost ≃ {b // b ∈ Set.range (omitBlock d)} := Equiv.ofInjective _ (inj d)
  have cut : card (Left d)+card Lost=card (B d) := by
    have hh := cnt.compl (fun b => b ∈ Set.range (omitBlock d))
    change cnt (keep d) + _ = _ at hh
    rw [cnt.card,cnt.card,← card_congr e] at hh
    exact hh
  have hd := d.num
  norm_num [B,Lost,Cell,Slot,J,ZMod.card,cost] at cut hd ⊢
  ring_nf at cut hd ⊢
  omega

variable (e : V Unit ≃ Fin 9) (g : Option J ≃ Fin (9/2))

theorem privateP (b : B d) (i : Fin 3)
    (h : (proj e (Fill.block d b i)).isLeft) : keep d b := by
  rintro ⟨z,rfl⟩
  rcases z with ⟨j,k⟩|w|u
  · fin_cases i <;> simp [Fill.block,omitBlock,tri,proj] at h
  · simp [Fill.block,omitBlock,proj] at h
  · simp [Fill.block,omitBlock,proj] at h

theorem privateR (b : B d) (h : (slot g (Fill.round d b)).isLeft) : keep d b := by
  rintro ⟨z,rfl⟩
  rcases z with ⟨j,k⟩|w|u <;> simp [Fill.round,omitBlock,slot] at h

def r (b : Left d) := slot g (Fill.round d b.val)
def p (b : Left d) (i : Fin 3) := proj e (Fill.block d b.val i)

theorem cover : ∀ j x, needed 0 j x → ∃ b i, r d g b=j ∧ p d e b i=x := by
  intro j x need
  obtain ⟨u,rfl⟩ := ontoR g j
  obtain ⟨v,rfl⟩ := ontoP e x
  obtain ⟨b,i,hr,hp⟩ := Fill.points d u v
  have ok : keep d b := by
    rcases need with h|h|h
    · exact privateR d g b (by rw [hr];exact h)
    · exact privateP d e b i (by rw [hp];exact h)
    · contradiction
  exact ⟨⟨b,ok⟩,i,congrArg (slot g) hr,congrArg (proj e) hp⟩

theorem pairs : ∀ x y, x≠y → needed 0 x y → ∃ b i j, p d e b i=x ∧ p d e b j=y := by
  intro x y _ need
  obtain ⟨u,rfl⟩ := ontoP e x
  obtain ⟨v,rfl⟩ := ontoP e y
  obtain ⟨b,i,j,hi,hj⟩ := Fill.pair d u v
  have ok : keep d b := by
    rcases need with h|h|h
    · exact privateP d e b i (by rw [hi];exact h)
    · exact privateP d e b j (by rw [hj];exact h)
    · contradiction
  exact ⟨⟨b,ok⟩,i,j,congrArg (proj e) hi,congrArg (proj e) hj⟩

def shade (x : Cell I J) := x.1=false

theorem amount : cnt (shade (I:=I)) = 3*card I := by
  let E : Slot I J ≃ {x : Cell I J // shade x} := {
    toFun x := ⟨(false,x),rfl⟩
    invFun x := x.val.2
    left_inv x := rfl
    right_inv := by
      rintro ⟨⟨_|_,i,j⟩,h⟩
      · rfl
      · contradiction }
  unfold cnt
  rw [← Nat.card_congr E,Nat.card_eq_fintype_card,card_prod]
  simp [J,ZMod.card,mul_comm]

include d in
theorem part : Piece (card I) (3*card I) 9 3 0 := by
  classical
  have c0 : cnt (Fill.dist (I:=Unit)) = 3 := by
    unfold cnt
    rw [Fill.subCard,card_unit,mul_one]
  obtain ⟨E,hE⟩ := nameInit (v:=9) (by simp [V,Cell,Slot,J,ZMod.card]) c0
  let G : Option J ≃ Fin (9/2) := equivOfCardEq (by simp [J,ZMod.card])
  have tag : ∀ x : V (Option I), Fill.dist x ↔ Sum.elim shade (Init 3) (proj E x) := by
    rintro (⟨b,_|i,j⟩|k)
    · exact hE (.inl (b,(),j))
    · exact Iff.rfl
    · exact hE (.inr k)
  exact Stock.wrap ⟨Left d,r d G,p d E,size d,cover d E G,pairs d E,
      fun b => liftMark (proj E) tag (Fill.marked d b.val)⟩
    (by simp [Cell,Slot,J,ZMod.card];ring) (by simp [Slot,J,ZMod.card,mul_comm]) amount (by decide)

theorem low (q : ℕ) (hq : 2 ≤ q) : Piece (2*q) (6*q) 9 3 0 := by
  obtain ⟨d⟩ := oddPlans (2*q+1) (by omega) (by omega)
  have h := part (d.toGroups (Option (Fin (2*q))) (by simp))
  rwa [card_fin,show 3*(2*q) = 6*q by omega] at h

end Frames.Embedding.Reserve
