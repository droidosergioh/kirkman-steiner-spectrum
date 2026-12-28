import Frames.Design

/-! The construction is stated over a finite abelian group of order 3n.
The subgroup consists of the three images of ZMod 3. No field or residue
assumptions enter the construction. -/

namespace Frames
open Function Fintype
abbrev J := ZMod 3
abbrev Point (G : Type) := G ⊕ G ⊕ J
variable {G : Type} [AddCommGroup G] {l : ℕ}

def inner (x : G) : Point G := Sum.inl x
def outer (x : G) : Point G := Sum.inr (Sum.inl x)
def extra (i : J) : Point G := Sum.inr (Sum.inr i)
def isInner (x : Point G) : Prop := ∃ y, inner y = x

structure Starter (l : ℕ) (G : Type) [AddCommGroup G] where
  h : J →+ G
  rep : Fin (2*l+1) → G
  decomposes : ∀ x : G, ∃ i j, x = rep i + h j
  s : Fin (3*l) → G
  t : Fin (3*l) → G
  triple : Fin l → Tri G
  endpoints : ∀ x : G, (¬ ∃ j, x = h j) → ∃ i, s i = x ∨ t i = x
  upper : ∀ x : G, (¬ ∃ j, x = h j) →
    (∃ i, s i + t i = x) ∨ ∃ i, Has (triple i) x
  lowerDiff : ∀ x : G, (¬ ∃ j, x = h j) →
    ∃ i, s i - t i = x ∨ t i - s i = x
  upperDiff : ∀ x : G, (¬ ∃ j, x = h j) →
    ∃ i j k, triple i j - triple i k = x

namespace Starter
variable (d : Starter l G)
abbrev ordinaryIdx (l : ℕ) := Fin (3*l) ⊕ Fin l ⊕ J
abbrev finalIdx (l : ℕ) := (Bool × Fin (2*l+1)) ⊕ Unit
abbrev blockCount (l : ℕ) := 4*l + 3
theorem num (l : ℕ) : Fintype.card (ordinaryIdx l) = card (Fin (blockCount l)) := by
  simp [ordinaryIdx,blockCount,J,ZMod.card]
  omega
theorem numLast (l : ℕ) : Fintype.card (finalIdx l) = card (Fin (blockCount l)) := by
  simp [finalIdx,blockCount]
  omega

def mixed (a : G) (i : Fin (3*l)) :=
  tri (inner (d.s i + d.t i + a)) (outer (d.s i + a)) (outer (d.t i + a))
def pureBlock (a : G) (i : Fin l) : Tri (Point G) := fun j => inner (d.triple i j + a)
def joint (a : G) (j : J) :=
  tri (inner (a + d.h j)) (outer (a - d.h j)) (extra j)

def ordinary (a : G) : ordinaryIdx l → Tri (Point G)
  | .inl i => d.mixed a i
  | .inr (.inl i) => d.pureBlock a i
  | .inr (.inr j) => d.joint a j

def fibre (f : G → Point G) (i : Fin (2*l+1)) : Tri (Point G) :=
  fun k => f (d.rep i + d.h (k.val : J))

def lastRound : finalIdx l → Tri (Point G)
  | .inl (false,i) => d.fibre inner i
  | .inl (true,i) => d.fibre outer i
  | .inr _ => fun k => extra (k.val : J)

noncomputable def schedule : Option G → Fin (blockCount l) → Tri (Point G)
  | some a => d.ordinary a ∘ (equivOfCardEq (num l)).symm
  | none => d.lastRound ∘ (equivOfCardEq (numLast l)).symm

theorem ordinaryUsed (a : G) (i : ordinaryIdx l) :
    ∃ r, d.schedule (some a) r = d.ordinary a i := by
  exact ⟨equivOfCardEq (num l) i, by simp [schedule]⟩
theorem lastUsed (i : finalIdx l) :
    ∃ r, d.schedule none r = d.lastRound i := by
  exact ⟨equivOfCardEq (numLast l) i, by simp [schedule]⟩

theorem fibreHit (f : G → Point G) (i : Fin (2*l+1)) (j : J) :
    Has (d.fibre f i) (f (d.rep i + d.h j)) := by
  refine ⟨⟨j.val,j.val_lt⟩,?_⟩
  simp [fibre, J]

theorem ordinaryHits (a : G) (x : Point G) : ∃ t, Has (d.ordinary a t) x := by
  rcases x with (u|v|w)
  · change ∃ t, Has (d.ordinary a t) (inner u)
    by_cases h : ∃ j, u-a = d.h j
    · obtain ⟨j,hj⟩ := h
      refine ⟨.inr (.inr j),0,?_⟩
      change inner (a + d.h j) = inner u
      rw [← hj,add_sub_cancel]
    rcases d.upper _ h with ⟨i,hi⟩|⟨i,j,hj⟩
    · exact ⟨.inl i,0,congrArg inner (sub_eq_iff_eq_add.mp hi.symm).symm⟩
    · exact ⟨.inr (.inl i),j,congrArg inner (sub_eq_iff_eq_add.mp hj.symm).symm⟩
  · change ∃ t, Has (d.ordinary a t) (outer v)
    by_cases h : ∃ j, v-a = d.h j
    · obtain ⟨j,hj⟩ := h
      refine ⟨.inr (.inr (-j)),1,?_⟩
      change outer (a - d.h (-j)) = outer v
      rw [map_neg,sub_neg_eq_add,← hj,add_sub_cancel]
    obtain ⟨i,h1|h2⟩ := d.endpoints _ h
    · exact ⟨.inl i,1,congrArg outer (sub_eq_iff_eq_add.mp h1.symm).symm⟩
    · exact ⟨.inl i,2,congrArg outer (sub_eq_iff_eq_add.mp h2.symm).symm⟩
  · exact ⟨.inr (.inr w),2,rfl⟩

theorem lastHits (x : Point G) : ∃ t, Has (d.lastRound t) x := by
  rcases x with (u|v|w)
  · obtain ⟨i,j,hj⟩ := d.decomposes u
    rw [hj]
    exact ⟨.inl (false,i), d.fibreHit inner i j⟩
  · obtain ⟨i,j,hj⟩ := d.decomposes v
    rw [hj]
    exact ⟨.inl (true,i), d.fibreHit outer i j⟩
  · refine ⟨.inr (),⟨w.val,w.val_lt⟩,?_⟩
    change extra (G:=G) (w.val : J) = extra w
    rw [ZMod.natCast_zmod_val]

theorem parallel [Fintype G] (sz : card G = 3*(2*l+1)) (c : Option G) :
    Bijective (fun z : Fin (blockCount l) × Fin 3 => d.schedule c z.1 z.2) := by
  apply (bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp [blockCount,Point,sz,J,ZMod.card]; ring⟩
  intro x
  cases c with
  | none =>
    obtain ⟨i,j,hj⟩ := d.lastHits x
    obtain ⟨r,hr⟩ := d.lastUsed i
    exact ⟨(r,j), (congrFun hr j).trans hj⟩
  | some a =>
    obtain ⟨i,j,hj⟩ := d.ordinaryHits a x
    obtain ⟨r,hr⟩ := d.ordinaryUsed a i
    exact ⟨(r,j), (congrFun hr j).trans hj⟩

end Starter
end Frames
