import Frames.Parts
import Frames.Full

/-! Any full system with the required number of marks supplies the
last group. Its common set need not be a closed subsystem. -/
namespace Frames.Embedding
open Fintype Function
variable {s a c t : ℕ}

theorem Piece.last (h : ExistsKTS (6*s+c) (a+t)) (ha : a ≤ 6*s) (ht : t ≤ c)
    (odd : c%6=3) : Piece s a c t 1 := by
  classical
  obtain ⟨U,R,_,_,b,f,S,d⟩ := h
  let P := Sum.elim (Init (v:=6*s) a) (Init (v:=c) t)
  have size : card U = card (Plus (Points s) c) := by
    rw [d.points,card_sum,card_fin,card_fin]
  have count : cnt S = cnt P := by
    rw [cnt.sum,cnt.init ha,cnt.init ht]
    exact d.subpoints
  obtain ⟨F,ok⟩ := names size count
  have nr : card R = 3*s+c/2 := by rw [d.rounds]; omega
  have per : b*3 = 6*s+c := by rw [d.blocksPerRound]; omega
  let G : R ≃ Extra (Days s) c := equivOfCardEq (by rw [nr,card_sum,card_fin,card_fin])
  refine ⟨ha,ht,⟨⟨R × Fin b,fun z => G z.1,fun z i => F (f z.1 z.2 i),?_,?_,?_,?_⟩⟩⟩
  · rw [card_prod,card_fin,mul_assoc,per,nr,cost,card_fin,card_fin]
    ring
  · intro j x _
    obtain ⟨⟨w,i⟩,h⟩ := (d.parallel (G.symm j)).surjective (F.symm x)
    exact ⟨(G.symm j,w),i,G.apply_symm_apply _,F.eq_symm_apply.mp h⟩
  · intro x y ne _
    obtain ⟨z,⟨⟨i,p⟩,⟨j,q⟩⟩,_⟩ := d.pairs _ _ (F.symm.injective.ne ne)
    exact ⟨z,i,j,F.eq_symm_apply.mp p,F.eq_symm_apply.mp q⟩
  · intro z
    apply liftMark F ok
    intro i j k ne hi hj
    exact d.closed _ _ _ _ ((d.blockInjective z).ne ne) hi hj ⟨i,rfl⟩ ⟨j,rfl⟩ k

theorem Piece.base (ht : t=1 ∨ t=3) : Piece 0 0 3 t 1 := by
  let f (i : Fin 3) : Plus (Points 0) 3 := .inr i
  let r : Extra (Days 0) 3 := .inr 0
  refine ⟨by decide,by omega,⟨⟨Unit,fun _ => r,fun _ => f,?_,?_,?_,?_⟩⟩⟩
  · simp [cost]
  · rintro (j|j) (x|x) _ <;> try exact Fin.elim0 j
    · exact Fin.elim0 x
    exact ⟨(),x,congrArg Sum.inr (Fin.ext (by omega)),rfl⟩
  · rintro (x|x) (y|y) _ _ <;> try exact Fin.elim0 x
    · exact Fin.elim0 y
    exact ⟨(),x,y,rfl,rfl⟩
  · intro _ i j k ne hi hj
    change i.val<t at hi
    change j.val<t at hj
    change k.val<t
    omega

/-- Single points and individual triples give trivial subsystems. -/
theorem tiny (pos : 0 < s) (ht : t=1 ∨ t=3) : ExistsKTS (6*s+3) t := by
  classical
  obtain ⟨U,R,_,_,b,f,S,d⟩ := (maximumAll (6*s+3) (by omega) (by omega)).1
  obtain ⟨r⟩ := card_pos_iff.mp (show 0 < card R by rw [d.rounds];omega)
  have hb : 0 < b := by rw [d.blocksPerRound];omega
  let z : R × Fin b := (r,⟨0,hb⟩)
  let line := f z.1 z.2
  rcases ht with rfl|rfl
  · let Q := fun x => x = line 0
    refine ⟨U,R,inferInstance,inferInstance,b,f,Q,d.points,?_,by omega,d.rounds,
      d.blocksPerRound,d.parallel,d.pairs,?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact card_subtype_eq _
    · intro _ _ _ _ ne hx hy
      exact (ne (hx.trans hy.symm)).elim
  · let P := Set.range line
    let j : Fin 3 ≃ {x // x ∈ P} := Equiv.ofInjective line (d.blockInjective z)
    refine ⟨U,R,inferInstance,inferInstance,b,f,fun x => x ∈ P,d.points,?_,by omega,d.rounds,
      d.blocksPerRound,d.parallel,d.pairs,?_⟩
    · rw [← Nat.card_congr j,Nat.card_eq_fintype_card,card_fin]
    · intro c k x y ne hx hy h1 h2 i
      have eq := (d.pairs x y ne).unique (y₁:=(c,k)) (y₂:=z) ⟨h1,h2⟩ ⟨hx,hy⟩
      exact ⟨i,congrArg (fun w : R × Fin b => f w.1 w.2 i) eq.symm⟩

end Frames.Embedding
