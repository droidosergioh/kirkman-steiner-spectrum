import Frames.Erase
import Frames.CompletePart

/-! The Cartesian construction. Two copies of a resolution, together
with the cyclic transversal triples, leave a hole of the original order.
Inserting a third resolution in the hole preserves any distinguished
Steiner subsystem there. -/
namespace Frames.Embedding
open Fintype
variable {s c a t : ℕ}

theorem Piece.cap (f : Piece s a c t 0) (h : ExistsKTS c t) (res : c%6=3) :
    Piece s a c t 1 := by
  obtain ⟨le,lt,⟨d⟩⟩ := f
  obtain ⟨V,R,_,_,b,F,S,g⟩ := h
  obtain ⟨e,he⟩ := nameInit g.points (show cnt S=t from g.subpoints)
  have size : card R = c/2 := by rw [g.rounds]; omega
  have n : b*3=c := by rw [g.blocksPerRound]; omega
  let G : R ≃ Fin (c/2) := equivOfCardEq (size.trans (card_fin _).symm)
  let r : d.B ⊕ (R × Fin b) → Extra (Days s) c :=
    Sum.elim d.r (fun z => .inr (G z.1))
  let p : d.B ⊕ (R × Fin b) → Tri (Plus (Points s) c) :=
    Sum.elim d.p (fun z i => .inr (e (F z.1 z.2 i)))
  refine ⟨le,lt,⟨⟨_,r,p,?_,?_,?_,?_⟩⟩⟩
  · rw [card_sum,add_mul,d.num,card_prod,card_fin b,mul_assoc,size,n]
    simp [cost]
  · intro j x _
    by_cases h : needed 0 j x
    · obtain ⟨w,i,h1,h2⟩ := d.cover j x h
      exact ⟨.inl w,i,h1,h2⟩
    rcases j with j|j
    · exact (h (.inl rfl)).elim
    rcases x with x|x
    · exact (h (.inr (.inl rfl))).elim
    obtain ⟨⟨l,i⟩,hp⟩ := (g.parallel (G.symm j)).surjective (e.symm x)
    exact ⟨.inr (G.symm j,l),i,congrArg Sum.inr (G.apply_symm_apply _),
      congrArg Sum.inr (e.eq_symm_apply.mp hp)⟩
  · intro x y ne _
    by_cases h : needed 0 x y
    · obtain ⟨w,i,j,h1,h2⟩ := d.pairs x y ne h
      exact ⟨.inl w,i,j,h1,h2⟩
    rcases x with x|x
    · exact (h (.inl rfl)).elim
    rcases y with y|y
    · exact (h (.inr (.inl rfl))).elim
    have hh : e.symm x ≠ e.symm y := fun q => ne (congrArg Sum.inr (e.symm.injective q))
    obtain ⟨w,⟨⟨i,h1⟩,⟨j,h2⟩⟩,_⟩ := g.pairs _ _ hh
    exact ⟨.inr w,i,j,congrArg Sum.inr (e.eq_symm_apply.mp h1),
      congrArg Sum.inr (e.eq_symm_apply.mp h2)⟩
  · rintro (w|w)
    · exact d.closed w
    intro i j k ne hi hj
    exact (he _).mp (g.closed _ _ _ _ ((g.blockInjective w).ne ne)
      ((he _).mpr hi) ((he _).mpr hj) ⟨i,rfl⟩ ⟨j,rfl⟩ k)

namespace Trip

abbrev X (c : ℕ) := Bool × ZMod c

theorem midpoint [NeZero c] (res : c%6=3) (x y : ZMod c) :
    ∃ j k, k+j=x ∧ k-j=y := by
  have co : Nat.Coprime 2 c := Nat.coprime_two_left.mpr (by exact ⟨c/2,by omega⟩)
  have un : IsUnit (2 : ZMod c) := by
    simpa using (ZMod.isUnit_iff_coprime 2 c).mpr co
  obtain ⟨u,hu⟩ := un
  let j := ↑(u⁻¹)*(x-y)
  have eq : (2 : ZMod c)*j = x-y := by rw [←hu,←mul_assoc,Units.mul_inv,one_mul]
  rw [two_mul] at eq
  refine ⟨j,y+j,?_,by abel⟩
  rw [add_assoc,eq]
  abel

theorem shell (h : ExistsKTS c a) (res : c%6=3) (ht : t ≤ c)
    (n : 3*s=c) : Piece s 0 c t 0 := by
  classical
  let _ : NeZero c := ⟨by omega⟩
  obtain ⟨U,R,_,_,b,f,S,d⟩ := h
  have nc : card (ZMod c)=c := ZMod.card _
  have sr : card R = c/2 := by rw [d.rounds];omega
  have per : b*3=c := by rw [d.blocksPerRound];omega
  let E : U ≃ ZMod c := equivOfCardEq (d.points.trans nc.symm)
  let G : R ≃ Fin (c/2) := equivOfCardEq (sr.trans (card_fin _).symm)
  let A : ZMod c ≃ Fin c := equivOfCardEq (nc.trans (card_fin _).symm)
  let B := (ZMod c × ZMod c) ⊕ (Bool × (R × Fin b))
  let rounds : B → Extra (ZMod c) c :=
    Sum.elim (fun z => .inl z.1) (fun z => .inr (G z.2.1))
  let line (j k : ZMod c) : Tri (Plus (X c) c) :=
    tri (.inl (false,k+j)) (.inl (true,k-j)) (.inr (A k))
  let blocks : B → Tri (Plus (X c) c) :=
    Sum.elim (fun z => line z.1 z.2) (fun z i => .inl (z.1,E (f z.2.1 z.2.2 i)))
  have size : card B*3=cost (card (X c)) (card (ZMod c)) c 0 := by
    simp only [B,X,card_sum,card_prod,card_fin,card_bool,nc,sr,cost]
    rw [add_mul,mul_assoc 2,mul_assoc (c/2),per]
    ring
  have mark : ∀ b, MarkedTriple (Sum.elim (fun _ => False) (Init t)) (blocks b) := by
    rintro (⟨j,k⟩|w)
    · have only (i) : Sum.elim (fun _ => False) (Init t) (line j k i) → i=2 := by
        fin_cases i <;> simp [line,tri]
      intro i l _ ne hi hl
      exact (ne ((only i hi).trans (only l hl).symm)).elim
    exact fun _ _ _ _ h _ => h.elim
  have cover : ∀ j x, needed 0 j x → ∃ b i, rounds b=j ∧ blocks b i=x := by
    rintro (j|j) (⟨u,x⟩|x) need
    · cases u
      · exact ⟨.inl (j,x-j),0,rfl,by simp [blocks,line,tri]⟩
      · exact ⟨.inl (j,x+j),1,rfl,by simp [blocks,line,tri]⟩
    · exact ⟨.inl (j,A.symm x),2,rfl,by simp [blocks,line,tri]⟩
    · obtain ⟨⟨w,i⟩,hp⟩ := (d.parallel (G.symm j)).surjective (E.symm x)
      exact ⟨.inr (u,G.symm j,w),i,congrArg Sum.inr (G.apply_symm_apply _),
        congrArg (fun y => Sum.inl (u,y)) (E.eq_symm_apply.mp hp)⟩
    simp [needed] at need
  let hit (x y) := ∃ b i j, blocks b i=x ∧ blocks b j=y
  have flip {x y} : hit x y → hit y x := by
    rintro ⟨w,i,j,h1,h2⟩;exact ⟨w,j,i,h2,h1⟩
  have same (u : Bool) (x y : ZMod c) (ne : Sum.inl (β:=Fin c) (u,x) ≠ .inl (u,y)) :
      hit (.inl (u,x)) (.inl (u,y)) := by
    have diff : E.symm x ≠ E.symm y :=
      fun h => ne (congrArg (fun z => Sum.inl (u,z)) (E.symm.injective h))
    obtain ⟨w,⟨⟨i,hi⟩,⟨j,hj⟩⟩,_⟩ := d.pairs _ _ diff
    exact ⟨.inr (u,w),i,j,congrArg (fun z => Sum.inl (u,z)) (E.eq_symm_apply.mp hi),
      congrArg (fun z => Sum.inl (u,z)) (E.eq_symm_apply.mp hj)⟩
  have both (x y : ZMod c) : hit (.inl (false,x)) (.inl (true,y)) := by
    obtain ⟨j,k,p,q⟩ := midpoint res x y
    exact ⟨.inl (j,k),0,1,congrArg (fun z => Sum.inl (false,z)) p,
      congrArg (fun z => Sum.inl (true,z)) q⟩
  have extra (u : Bool) (x : ZMod c) (y : Fin c) : hit (.inl (u,x)) (.inr y) := by
    obtain ⟨k,rfl⟩ := A.surjective y
    cases u
    · exact ⟨.inl (x-k,k),0,2,by simp [blocks,line,tri],rfl⟩
    · exact ⟨.inl (k-x,k),1,2,by simp [blocks,line,tri],rfl⟩
  have pairs : ∀ x y, x≠y → needed 0 x y → hit x y := by
    rintro (⟨u,x⟩|x) (⟨v,y⟩|y) ne need
    · cases u <;> cases v
      · exact same false x y ne
      · exact both x y
      · exact flip (both y x)
      · exact same true x y ne
    · exact extra u x y
    · exact flip (extra v y x)
    simp [needed] at need
  exact Stock.wrap ⟨B,rounds,blocks,size,cover,pairs,mark⟩
    (by rw [card_prod,card_bool,nc];omega) (nc.trans n.symm) cnt.none ht

theorem full (h : ExistsKTS (6*s+3) a) :
    ExistsKTS (6*(3*s+1)+3) a := by
  have lt : a < 6*s+3 := by obtain ⟨_,_,_,_,_,_,_,d⟩ := h;exact d.proper
  have w := (shell h (by omega) lt.le (s:=2*s+1) (by omega)).cap h (by omega)
  have g := w.finish (by omega) (by omega)
  rwa [show 6*(2*s+1)+(6*s+3)=6*(3*s+1)+3 by omega,zero_add] at g

end Trip
end Frames.Embedding
