import Frames.Embedding

/-!
A separate statement using unordered blocks on an arbitrary fixed finite set.
No order on a block or on a parallel class is given. Neither the number of
rounds nor the number of blocks in a round occurs in the definition.
-/

namespace Review
open Fintype Function
abbrev ClassOf (X : Type) := Finset (Finset X)
abbrev Family (X : Type) := Finset (ClassOf X)

variable {X : Type}

/-- A resolution is a set of classes of unordered triples. Every class
partitions X, and every distinct pair has a unique class and a unique block. -/
def IsKirkman (R : Family X) : Prop :=
  (∀ c ∈ R, ∀ b ∈ c, b.card = 3) ∧
  (∀ c ∈ R, ∀ x : X, ∃! b, b ∈ c ∧ x ∈ b) ∧
  (∀ x y : X, x ≠ y → ∃! z : ClassOf X × Finset X,
    z.1 ∈ R ∧ z.2 ∈ z.1 ∧ x ∈ z.2 ∧ y ∈ z.2)

/-- The triples wholly in S cover every pair of its points exactly once. -/
def IsSubsystem (R : Family X) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃! b : Finset X, (∃ c ∈ R, b ∈ c) ∧ b ⊆ S ∧ x ∈ b ∧ y ∈ b

section Sizes

variable [Fintype X] {R : Family X}

/-- Count positions in a single parallel class. -/
theorem classSize (K : IsKirkman R) (c : ClassOf X) (hc : c ∈ R) :
    card X = c.card * 3 := by
  classical
  have dis : (c : Set (Finset X)).PairwiseDisjoint id := by
    intro b hb e he ne
    apply Finset.disjoint_left.mpr
    intro x hxb hxe
    exact ne ((K.2.1 c hc x).unique ⟨hb,hxb⟩ ⟨he,hxe⟩)
  have covers : c.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact (K.2.1 c hc x).exists
  rw [← Finset.card_univ, ← covers, Finset.card_biUnion dis]
  exact Finset.sum_const_nat (K.1 c hc)

/-- Count the partners of one point, two per class. -/
theorem roundCount (K : IsKirkman R) (x : X) :
    card X - 1 = R.card * 2 := by
  classical
  let B (c : ↥R) := Classical.choose (K.2.1 c.val c.property x).exists
  have spec (c : ↥R) : B c ∈ c.val ∧ x ∈ B c :=
    Classical.choose_spec (K.2.1 c.val c.property x).exists
  let M (c : ↥R) := (B c).erase x
  have dis : (↑(Finset.univ : Finset ↥R) : Set ↥R).PairwiseDisjoint M := by
    intro c _ e _ ne
    apply Finset.disjoint_left.mpr
    intro y yc ye
    obtain ⟨yx,p⟩ := Finset.mem_erase.mp yc
    have q := (Finset.mem_erase.mp ye).2
    have same : (c.val, B c) = (e.val, B e) :=
      (K.2.2 x y (Ne.symm yx)).unique
        ⟨c.property,(spec c).1,(spec c).2,p⟩
        ⟨e.property,(spec e).1,(spec e).2,q⟩
    exact ne (Subtype.ext (congrArg Prod.fst same))
  have covers : Finset.univ.biUnion M = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨c,h,_⟩
      exact h
    · intro ne
      obtain ⟨⟨c,b⟩,hc,hb,hx,hy⟩ := (K.2.2 x y (Ne.symm ne)).exists
      let z : ↥R := ⟨c,hc⟩
      have eq : B z = b := (K.2.1 c hc x).unique (spec z) ⟨hb,hx⟩
      exact ⟨z,ne,eq.symm ▸ hy⟩
  have size (c : ↥R) (_ : c ∈ (Finset.univ : Finset ↥R)) : (M c).card = 2 := by
    rw [show M c = (B c).erase x from rfl,Finset.card_erase_of_mem (spec c).2,
      K.1 c.val c.property (B c) (spec c).1]
  have z := congrArg Finset.card covers
  rw [Finset.card_biUnion dis, Finset.sum_const_nat size, Finset.card_univ,
      Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at z
  exact z.symm

end Sizes

section ToOrdered

open Frames

/-- Enumerate each finite class and each triple in that class. -/
theorem toOrdered [Fintype X] {R : Family X} {S : Finset X} (K : IsKirkman R)
    (J : IsSubsystem R S) (ne : S.Nonempty) (lt : S.card < card X) :
    ExistsKTS (card X) S.card := by
  classical
  have nblock (c : ↥R) : card ↥c.val = card X / 3 := by
    rw [Fintype.card_coe]
    have := classSize K c.val c.property
    omega
  let B (c : ↥R) := (Fintype.equivFinOfCardEq (nblock c)).symm
  have nlabel (c : ↥R) (i : Fin (card X / 3)) : card ↥(B c i).val = 3 := by
    rw [Fintype.card_coe]
    exact K.1 c.val c.property _ (B c i).property
  let T (c : ↥R) (i : Fin (card X / 3)) := (Fintype.equivFinOfCardEq (nlabel c i)).symm
  let f (c : ↥R) (i : Fin (card X / 3)) (j : Fin 3) : X := (T c i j).val
  have inside (c : ↥R) (i : Fin (card X / 3)) (x : X) :
      Has (f c i) x ↔ x ∈ (B c i).val := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (T c i j).property
    · intro hx
      obtain ⟨j,h⟩ := (T c i).surjective ⟨x,hx⟩
      exact ⟨j,congrArg Subtype.val h⟩
  have locate (c : ↥R) (b : Finset X) (hb : b ∈ c.val) :
      ∃ i, (B c i).val = b := by
    obtain ⟨i,h⟩ := (B c).surjective ⟨b,hb⟩
    exact ⟨i,congrArg Subtype.val h⟩
  have meet (c : ↥R) (i : Fin (card X / 3)) {x y : X}
      (h : Meet f x y (c,i)) :
      c.val ∈ R ∧ (B c i).val ∈ c.val ∧ x ∈ (B c i).val ∧ y ∈ (B c i).val :=
    ⟨c.property,(B c i).property,(inside c i x).mp h.1,(inside c i y).mp h.2⟩
  refine ⟨X,↥R,_,_,card X/3,f,(fun x => x ∈ S),rfl,?_,lt,?_,rfl,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe S
  · obtain ⟨x,_⟩ := ne
    rw [Fintype.card_coe]
    have := roundCount K x
    omega
  · intro c
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro x
      obtain ⟨b,hb,hx⟩ := (K.2.1 c.val c.property x).exists
      obtain ⟨i,h⟩ := locate c b hb
      obtain ⟨j,hj⟩ := (inside c i x).mpr (h.symm ▸ hx)
      exact ⟨(i,j),hj⟩
    · rw [card_prod,card_fin,card_fin]
      have := classSize K c.val c.property
      omega
  · intro x y hxy
    obtain ⟨⟨c,b⟩,⟨hc,hb,hx,hy⟩,uniq⟩ := K.2.2 x y hxy
    let a : ↥R := ⟨c,hc⟩
    obtain ⟨i,hi⟩ := locate a b hb
    refine ⟨(a,i),⟨(inside a i x).mpr (hi.symm ▸ hx),
      (inside a i y).mpr (hi.symm ▸ hy)⟩,?_⟩
    rintro ⟨r,j⟩ hr
    have eq : (r.val,(B r j).val) = (c,b) := uniq _ (meet r j hr)
    have h : r = a := Subtype.ext (congrArg Prod.fst eq)
    subst r
    have h' : (B a j).val = b := congrArg Prod.snd eq
    exact Prod.ext rfl ((B a).injective (Subtype.ext (h'.trans hi.symm)))
  · intro c i x y hxy hx hy xb yb j
    obtain ⟨b,⟨r,hr,hb⟩,sub,hxb,hyb⟩ := (J x hx y hy hxy).exists
    have eq : (c.val,(B c i).val) = (r,b) :=
      (K.2.2 x y hxy).unique (meet c i ⟨xb,yb⟩) ⟨hr,hb,hxb,hyb⟩
    have h : (B c i).val = b := congrArg Prod.snd eq
    apply sub
    rw [← h]
    exact (T c i j).property

end ToOrdered

section ToSets

open Frames

/-- Bijection of two finite point sets preserving the two prescribed colours. -/
theorem relabel {V : Type} [Fintype V] [Fintype X] (p : V → Prop) (S : Finset X)
    (all : card V = card X) (marked : Nat.card {x : V // p x} = S.card) :
    ∃ e : V ≃ X, ∀ x, e x ∈ S ↔ p x := by
  classical
  let q : X → Prop := fun x => x ∈ S
  have eq : card {x : V // p x} = card {x : X // q x} := by
    rw [← Nat.card_eq_fintype_card,marked]
    exact (Fintype.card_coe S).symm
  have compl : card {x : V // ¬p x} = card {x : X // ¬q x} := by
    rw [Fintype.card_subtype_compl p, Fintype.card_subtype_compl q, all, eq]
  let a := Fintype.equivOfCardEq eq
  let b := Fintype.equivOfCardEq compl
  let e := (Equiv.sumCompl p).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl q))
  refine ⟨e,fun x => ?_⟩
  change q ((Equiv.sumCompl q) ((Equiv.sumCongr a b) ((Equiv.sumCompl p).symm x))) ↔ p x
  by_cases h : p x
  · rw [Equiv.sumCompl_symm_apply_of_pos h]
    exact iff_of_true (a ⟨x,h⟩).property h
  · rw [Equiv.sumCompl_symm_apply_of_neg h]
    exact iff_of_false (b ⟨x,h⟩).property h

/-- Forget the order of every triple, every class and the family of classes. -/
theorem toSets [Fintype X] (S : Finset X) (h : ExistsKTS (card X) S.card) :
    ∃ R : Family X, IsKirkman R ∧ IsSubsystem R S := by
  classical
  obtain ⟨V,C,iV,iC,b,f,p,D⟩ := h
  obtain ⟨e,marks⟩ := relabel p S D.points D.subpoints
  let B (r : C) (i : Fin b) : Finset X := Finset.univ.image (fun j => e (f r i j))
  let L (r : C) : ClassOf X := Finset.univ.image (B r)
  let R : Family X := Finset.univ.image L
  have out (r : C) : L r ∈ R := Finset.mem_image.mpr ⟨r, Finset.mem_univ _,rfl⟩
  have hit (r : C) (i : Fin b) : B r i ∈ L r :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩
  have enter (c : ClassOf X) (hc : c ∈ R) : ∃ r, L r = c := by
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hc
    exact ⟨r,hr⟩
  have block (r : C) (s : Finset X) (hs : s ∈ L r) : ∃ i, B r i = s := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs
    exact ⟨i,hi⟩
  have get (r : C) (i : Fin b) (x : X) :
      x ∈ B r i ↔ Has (f r i) (e.symm x) := by
    simp only [B,Finset.mem_image,Finset.mem_univ,true_and,Has,
      Equiv.eq_symm_apply]
  have conv (r : C) (i : Fin b) (x y : X) :
      x ∈ B r i ∧ y ∈ B r i ↔ Meet f (e.symm x) (e.symm y) (r,i) :=
    and_congr (get r i x) (get r i y)
  have size (r : C) (i : Fin b) : (B r i).card = 3 := by
    have inj : Injective (fun j => e (f r i j)) := by
      intro j k eq
      have z : ((i,j) : Fin b × Fin 3) = (i,k) := (D.parallel r).injective (e.injective eq)
      exact congrArg Prod.snd z
    rw [show B r i = _ from rfl,Finset.card_image_of_injective _ inj,Finset.card_univ,card_fin]
  have K : IsKirkman R := by
    refine ⟨?_,?_,?_⟩
    · intro c hc s hs
      obtain ⟨r,rfl⟩ := enter c hc
      obtain ⟨i,rfl⟩ := block r s hs
      exact size r i
    · intro c hc x
      obtain ⟨r,rfl⟩ := enter c hc
      obtain ⟨⟨i,j⟩,hj⟩ := (D.parallel r).surjective (e.symm x)
      refine ⟨B r i,⟨hit r i,(get r i x).mpr ⟨j,hj⟩⟩,?_⟩
      rintro s ⟨hs,hx⟩
      obtain ⟨a,rfl⟩ := block r s hs
      obtain ⟨k,hk⟩ := (get r a x).mp hx
      have h : ((a,k) : Fin b × Fin 3) = (i,j) :=
        (D.parallel r).injective (hk.trans hj.symm)
      exact congrArg (B r) (congrArg Prod.fst h)
    · intro x y ne
      obtain ⟨⟨r,i⟩,hri,unique⟩ :=
        D.pairs (e.symm x) (e.symm y) (e.symm.injective.ne ne)
      refine ⟨(L r,B r i),⟨out r,hit r i,(conv r i x y).mpr hri⟩,?_⟩
      rintro ⟨c,s⟩ ⟨hc,hs,hx,hy⟩
      obtain ⟨w,rfl⟩ := enter c hc
      obtain ⟨a,rfl⟩ := block w s hs
      have eq := unique (w,a) ((conv w a x y).mp ⟨hx,hy⟩)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl
  refine ⟨R,K,?_⟩
  intro x hx y hy ne
  have x' : p (e.symm x) := (marks _).mp (by rwa [e.apply_symm_apply])
  have y' : p (e.symm y) := (marks _).mp (by rwa [e.apply_symm_apply])
  have neq := e.symm.injective.ne ne
  obtain ⟨⟨r,i⟩,hi⟩ := (D.pairs _ _ neq).exists
  have inner : B r i ⊆ S := by
    intro z hz
    obtain ⟨j,hj⟩ := (get r i z).mp hz
    have a : p (f r i j) := D.closed r i _ _ neq x' y' hi.1 hi.2 j
    rw [hj] at a
    have ee := (marks _).mpr a
    rwa [e.apply_symm_apply] at ee
  obtain ⟨hx',hy'⟩ := (conv r i x y).mpr hi
  refine ⟨B r i,⟨⟨L r,out r,hit r i⟩,inner,hx',hy'⟩,?_⟩
  rintro s ⟨⟨c,hc,hs⟩,_,sx,sy⟩
  have same : (c,s) = (L r, B r i) :=
    (K.2.2 x y ne).unique ⟨hc,hs,sx,sy⟩ ⟨out r,hit r i,hx',hy'⟩
  exact congrArg Prod.snd same

end ToSets

/-- The order-only predicate and the usual unordered formulation agree, even
when the ambient point set and the precise subset have been specified. -/
theorem formulations [Fintype X] (S : Finset X) (nonempty : S.Nonempty)
    (proper : S.card < card X) :
    (∃ R : Family X, IsKirkman R ∧ IsSubsystem R S) ↔
      Frames.ExistsKTS (card X) S.card := by
  constructor
  · rintro ⟨R,K,J⟩
    exact toOrdered K J nonempty proper
  · exact toSets S

/-- The spectrum on a given labelled point set, in standard set terminology.
The order of the subsystem and even its point set may be prescribed, but
its triples are chosen as part of this existence theorem. -/
theorem setSpectrum [Fintype X] (S : Finset X) (nonempty : S.Nonempty)
    (proper : S.card < card X) :
    (∃ R : Finset (Finset (Finset X)), IsKirkman R ∧ IsSubsystem R S) ↔
      card X % 6 = 3 ∧ (S.card % 6 = 1 ∨ S.card % 6 = 3) ∧
        2 * S.card + 1 ≤ card X :=
  (formulations S nonempty proper).trans
    (Frames.subsystemSpectrum (card X) S.card (Finset.card_pos.mpr nonempty))

/-- Properness is part of the existence assertion. No assumption on the
size of the complement is needed. The subset may be chosen in advance. -/
theorem labelledSpectrum [Fintype X] (S : Finset X) (nonempty : S.Nonempty) :
    (∃ R : Finset (Finset (Finset X)), IsKirkman R ∧ S.card < card X ∧ IsSubsystem R S) ↔
      card X % 6 = 3 ∧ (S.card % 6 = 1 ∨ S.card % 6 = 3) ∧
        2 * S.card + 1 ≤ card X := by
  constructor
  · rintro ⟨R,H,proper,J⟩
    exact (setSpectrum S nonempty proper).mp ⟨R,H,J⟩
  · intro h
    have proper : S.card < card X := by omega
    obtain ⟨R,H,J⟩ := (setSpectrum S nonempty proper).mpr h
    exact ⟨R,H,proper,J⟩

/-- The order spectrum stated using only unordered blocks, classes
and sets of classes. The strict inequality belongs to the left side. -/
theorem orderSpectrum (v u : ℕ) (pos : 0 < u) :
    (∃ (R : Finset (Finset (Finset (Fin v)))) (S : Finset (Fin v)),
       IsKirkman R ∧ S.card = u ∧ S.card < v ∧ IsSubsystem R S) ↔
      v % 6 = 3 ∧ (u % 6 = 1 ∨ u % 6 = 3) ∧ 2 * u + 1 ≤ v := by
  constructor
  · rintro ⟨R,S,H,sz,proper,J⟩
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    have h := (labelledSpectrum S ne).mp
      ⟨R,H,by rwa [Fintype.card_fin],J⟩
    simpa only [Fintype.card_fin,sz] using h
  · intro h
    have bound : u ≤ (Finset.univ : Finset (Fin v)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S,_,sz⟩ := Finset.exists_subset_card_eq bound
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨R,H,p,J⟩ := (labelledSpectrum S ne).mpr (by
      simpa only [Fintype.card_fin,sz] using h)
    exact ⟨R,S,H,sz,by rwa [Fintype.card_fin] at p,J⟩

end Review
