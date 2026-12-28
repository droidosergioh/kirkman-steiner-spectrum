import Frames.Pairs

namespace Frames.Starter
open Function Fintype
variable {G : Type} [AddCommGroup G] {l : ℕ}
variable (d : Starter l G)

omit [AddCommGroup G] in
theorem oneOrNone {t : Tri (Point G)} (x : Point G)
    (h : ∀ u, isInner u → Has t u → x = u) : Inside isInner t := by
  intro u v huv hu hv tu tv
  exact (huv ((h u hu tu).symm.trans (h v hv tv))).elim

theorem closes (a : Option G) (r : Fin (blockCount l)) :
    Inside isInner (d.schedule a r) := by
  cases a with
  | none =>
    simp only [schedule,comp_apply]
    generalize (equivOfCardEq (numLast l)).symm r = i
    rcases i with ⟨⟨_|_,i⟩⟩|u
    · exact fun _ _ _ _ _ _ _ _ => ⟨_,rfl⟩
    · apply oneOrNone (extra 0)
      rintro _ ⟨x,rfl⟩ ⟨k,hk⟩
      simp [lastRound,fibre,inner,outer] at hk
    · apply oneOrNone (extra 0)
      rintro _ ⟨x,rfl⟩ ⟨k,hk⟩
      simp [lastRound,inner,extra] at hk
  | some a =>
    simp only [schedule,comp_apply]
    generalize (equivOfCardEq (num l)).symm r = i
    rcases i with i|i|j
    · apply oneOrNone (inner (d.s i + d.t i + a))
      rintro _ ⟨x,rfl⟩
      simp [ordinary,mixed,inner,outer]
    · exact fun _ _ _ _ _ _ _ _ => ⟨_,rfl⟩
    · apply oneOrNone (inner (a + d.h j))
      rintro _ ⟨x,rfl⟩
      simp [ordinary,joint,inner,outer,extra]

omit [AddCommGroup G] in
theorem numInner [Fintype G] :
    Nat.card {u : Point G // isInner u} = card G := by
  let e : G ≃ {u : Point G // isInner u} :=
    Equiv.ofInjective inner (fun _ _ h => Sum.inl.inj h)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card]

theorem design [Fintype G] (sz : card G = 3*(2*l+1)) :
    IsKirkmanWithSubsystem (6*(2*l+1)+3) (3*(2*l+1)) d.schedule isInner where
  points := by simp [Point,J,sz,ZMod.card]; omega
  subpoints := by rw [numInner,sz]
  proper := by omega
  rounds := by simp [sz]; omega
  blocksPerRound := by unfold blockCount; omega
  parallel := d.parallel sz
  pairs := by
    refine pairCounting d.schedule ?_ (fun a => (d.parallel sz a).injective)
      (fun x y _ => d.allTogether x y)
    simp only [card_option, Point, card_sum,J,ZMod.card,sz,blockCount]
    apply Nat.eq_sub_of_add_eq
    ring
  closed := d.closes

include d in
theorem existsKTS [Fintype G] (sz : card G = 3*(2*l+1)) :
    ExistsKTS (6*(2*l+1)+3) (3*(2*l+1)) :=
  ⟨Point G,Option G,inferInstance,inferInstance,_,d.schedule,isInner,d.design sz⟩

end Frames.Starter
