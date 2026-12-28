import Frames.FanoUniversal

/-! Necessity as well as sufficiency for the frame spectrum and the
possible ambient orders of a seven-point subsystem. -/
namespace Frames
open Fintype Function

/-- Pair the other points on each block through a fixed point. -/
theorem paired {U B : Type} [Fintype U] [Fintype B] (t : B → Tri U) (x : U) (S : U → Prop)
    (out : ¬S x) (inj : ∀ b, Injective (t b))
    (pairs : ∀ y, S y → ∃! b, Has (t b) x ∧ Has (t b) y)
    (close : ∀ b i j k, t b i = x → S (t b j) → k ≠ i → S (t b k)) :
    Nat.card {y // S y} % 2 = 0 := by
  classical
  let T := {b : B // Has (t b) x ∧ ∃ j, S (t b j)}
  have there (a : T) : ∃ i, t a.val i = x := a.property.1
  choose i hi using there
  let f (z : T × Fin 2) := t z.1.val ((i z.1).succAbove z.2)
  have ok (z) : S (f z) := by
    obtain ⟨j,hj⟩ := z.1.property.2
    exact close _ _ j _ (hi z.1) hj (Fin.succAbove_ne _ _)
  let g (z) : {y // S y} := ⟨f z,ok z⟩
  have bi : Bijective g := by
    constructor
    · rintro ⟨a,p⟩ ⟨b,q⟩ he
      have eq : f (a,p) = f (b,q) := congrArg Subtype.val he
      have ab : a = b := by
        apply Subtype.ext
        exact (pairs _ (ok (a,p))).unique ⟨a.property.1,⟨_,rfl⟩⟩ ⟨b.property.1,⟨_,eq.symm⟩⟩
      subst b
      exact Prod.ext rfl (Fin.succAbove_right_injective (inj a.val eq))
    · rintro ⟨y,hy⟩
      obtain ⟨b,⟨h,⟨j,hj⟩⟩,_⟩ := pairs y hy
      let a : T := ⟨b,h,j,hj.symm ▸ hy⟩
      have ne : j ≠ i a := by
        intro e
        have eq : x = y := (hi a).symm.trans ((congrArg (t b) e.symm).trans hj)
        exact out (eq.symm ▸ hy)
      obtain ⟨p,hp⟩ := Fin.exists_succAbove_eq ne
      exact ⟨(a,p),Subtype.ext (by change t b _ = y; rw [hp,hj])⟩
  rw [Nat.card_eq_fintype_card,← card_congr (Equiv.ofBijective g bi),card_prod,card_fin]
  omega

theorem admissible {v u : ℕ} (h : ExistsKTS v u) (lo : 3 ≤ v) : v%6 = 3 := by
  classical
  obtain ⟨U,C,_,_,b,t,S,d⟩ := h
  obtain ⟨x⟩ : Nonempty U := card_pos_iff.mp (by rw [d.points]; omega)
  obtain ⟨c⟩ : Nonempty C := card_pos_iff.mp (by rw [d.rounds]; omega)
  have mult := card_congr (Equiv.ofBijective _ (d.parallel c))
  rw [card_prod,card_fin,card_fin,d.points] at mult
  have par := paired (fun z : C × Fin b => t z.1 z.2) x (fun y => y ≠ x)
    (by simp) d.blockInjective (fun y hy => d.pairs x y hy.symm)
    (by
      intro z i _ k hi _ ne he
      exact ne (d.blockInjective z (he.trans hi.symm)))
  rw [Nat.card_eq_fintype_card,card_subtype_compl (fun y => y = x),card_subtype_eq,d.points] at par
  omega

theorem fanoSpectrum (v : ℕ) : ExistsKTS v 7 ↔ 15 ≤ v ∧ v%6 = 3 := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,_,d⟩ := id h
    have hu := d.upperBound
    exact ⟨by omega,admissible h (by omega)⟩
  rintro ⟨lo,ok⟩
  exact (Fano.spectrum v ok).mpr lo

theorem framesNecessary (n : ℕ) (lo : 2 ≤ n) (h : ExistsFrame 3 n) :
    5 ≤ n ∧ n%2 = 1 := by
  classical
  obtain ⟨B,_,r,p,d⟩ := h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let X := Cell (Fin n) (Fin 3)
  let x : X := (false,a,0)
  obtain ⟨⟨w,i⟩,_,_⟩ := d.partition (b,0) x (by simp [x,a,b,Fin.ext_iff])
  have lower : 4 ≤ n := by
    let g : Option (Fin 3) → Fin n := fun i =>
      match i with | none => (r w).1 | some j => (p w j).2.1
    have inj : Injective g := by
      rintro (_|j) (_|k) he
      · rfl
      · exact (d.misses w k he).elim
      · exact (d.misses w j he.symm).elim
      · by_cases eq : j = k
        · rw [eq]
        exact (d.transversal w j k eq he).elim
    simpa using card_le_of_injective g inj
  let S := fun y : X => y.1 = false ∧ y.2.1 ≠ a
  have inj (w) : Injective (p w) := by
    intro i j he
    by_contra hn
    exact d.transversal _ _ _ hn (congrArg (fun y : X => y.2.1) he)
  have par := paired p x S (by simp [S,x]) inj
    (fun y hy => d.pairs x y hy.2.symm)
    (by
      intro w i j k hi hj ne
      have hxy : x ≠ p w j :=
        fun e => hj.2 (congrArg (fun y : X => y.2.1) e.symm)
      refine ⟨d.closed w _ _ hxy rfl hj.1 ⟨i,hi⟩ ⟨j,rfl⟩ k,?_⟩
      have hh := d.transversal w k i ne
      rw [hi] at hh
      exact hh)
  let e : {y : X // S y} ≃ {j : Fin n // j ≠ a} × Fin 3 := {
    toFun := fun y => (⟨y.val.2.1,y.property.2⟩,y.val.2.2)
    invFun := fun y => ⟨(false,y.1.val,y.2),rfl,y.1.property⟩
    left_inv := fun y => Subtype.ext (Prod.ext y.property.1.symm rfl)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,card_prod,card_subtype_compl (fun j => j = a),
    card_subtype_eq,card_fin,card_fin] at par
  omega

theorem frameSpectrum (n : ℕ) (lo : 2 ≤ n) :
    ExistsFrame 3 n ↔ 5 ≤ n ∧ n%2 = 1 :=
  ⟨framesNecessary n lo,fun h => frames3 _ h.1 h.2⟩

end Frames
