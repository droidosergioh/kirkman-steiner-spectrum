import Frames.RectKeys
import Frames.Bands
import Frames.Naming

/-! Common finite verifier for frame and hole ingredients. The
rectangle lists account for the incidences which are not required. -/
namespace Frames.Packed
open Table Fintype
variable {v n r k hp he : ℕ} {d : Data} {P0 E0 : List Rect} {L : Bands}

def testData (n v r k : ℕ) (d : Data) (P0 E0 : List Rect) (L : Bands) : Prop :=
  v*v < base ∧ v ≤ half ∧ r ≤ v ∧ k ≤ v ∧
  (∀ p ∈ P0, Safe v p) ∧ (∀ p ∈ E0, Safe v p) ∧ proper L ∧
  fits n v d.a ∧ fits n v d.b ∧ fits n v d.c ∧ fits n r d.r ∧ checkMarks n d L

instance (n v r k : ℕ) (d : Data) (P0 E0 : List Rect) (L : Bands) :
    Decidable (testData n v r k d P0 E0 L) := by
  unfold testData
  infer_instance

def levels (n v : ℕ) (d : Data) (P0 : List Rect) :=
  strip n v (pads v 0 P0) (pcols d)

def links (n v k : ℕ) (d : Data) (E0 : List Rect) :=
  strip n v (pads v (diagN v k) E0) (ecols d)

def Verified (n v r k : ℕ) (P0 E0 : List Rect) (L : Bands) :=
  ∃ (R : Fin n → Fin r) (P : Fin n → Tri (Fin v)),
    (∀ s y, Outside P0 s.val y.val → ∃ i j, R i=s ∧ P i j=y) ∧
    (∀ x y, x≠y → Outside E0 x.val y.val → ∃ i j l, P i j=x ∧ P i l=y) ∧
    (∀ j, MarkedTriple (fun w : Fin v => tint L w.val) (P j)) ∧ k≤v

theorem verifyData (ok : testData n v r k d P0 E0 L)
    (par : sort hp (levels n v d P0) = descending (r*v))
    (ord : sort he (links n v k d E0) = descending (v*v)) :
    Verified n v r k P0 E0 L := by
  obtain ⟨small,vh,rv,le,hp,he,hl,a,b,c,f,cl⟩ := ok
  have ha : bnd n v d.a := fun _ h => value_lt a h vh
  have hb : bnd n v d.b := fun _ h => value_lt b h vh
  have hc : bnd n v d.c := fun _ h => value_lt c h vh
  have hfr : bnd n r d.r := fun _ h => value_lt f h (rv.trans vh)
  have hf : bnd n v d.r := fun j h => lt_of_lt_of_le (hfr j h) rv
  let A (i : Fin n) : Fin v := ⟨digit d.a i,ha _ i.isLt⟩
  let B (i : Fin n) : Fin v := ⟨digit d.b i,hb _ i.isLt⟩
  let C (i : Fin n) : Fin v := ⟨digit d.c i,hc _ i.isLt⟩
  let P (i : Fin n) := tri (A i) (B i) (C i)
  let R (i : Fin n) : Fin r := ⟨digit d.r i,hfr _ i.isLt⟩
  have marks : ∀ j, MarkedTriple ((fun w : Fin v => tint L w.val)) (P j) := by
    intro j
    exact band_closed j.isLt hl a.1 b.1 c.1 cl _ _ _ rfl rfl rfl
  have points : ∀ (s : Fin r) (y : Fin v), Outside P0 s.val y.val → ∃ i j, R i=s ∧ P i j=y := by
    intro s y out
    have w0 : 1+(s.val*v+y.val) ≤ r*v := by
      have := combine s.isLt y.isLt
      omega
    have hn : r*v < base := lt_of_le_of_lt (Nat.mul_le_mul_right _ rv) small
    obtain ⟨i,e⟩ := covered par hn (by omega) w0
    have hh : ∀ w ∈ pcols d, bnd n v w.1 ∧ bnd n v w.2 := by
      simp only [pcols,List.mem_cons,List.not_mem_nil,or_false]
      rintro w (rfl|rfl|rfl)
      · exact ⟨hf,ha⟩
      · exact ⟨hf,hb⟩
      · exact ⟨hf,hc⟩
    rcases origin (pcols d) small y.isLt hh e with ⟨i0,e0⟩|⟨j,z,hz,p,q⟩
    · obtain ⟨_,bad⟩ := outside small P0 hp y.isLt out e0
      rw [digit_zero] at bad; omega
    simp only [pcols,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨j,0,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,1,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,2,Fin.ext p,Fin.ext q⟩
  have pairs : ∀ x y : Fin v, x≠y → Outside E0 x.val y.val → ∃ i j l, P i j=x ∧ P i l=y := by
    intro x y ne out
    have w0 : 1+(x.val*v+y.val) ≤ v*v := by
      have := combine x.isLt y.isLt
      omega
    obtain ⟨i,e⟩ := covered ord small (by omega) w0
    have hh : ∀ w ∈ ecols d, bnd n v w.1 ∧ bnd n v w.2 := by
      simp only [ecols,List.mem_cons,List.not_mem_nil,or_false]
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl)
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
      · exact ⟨ha,hc⟩
      · exact ⟨hc,ha⟩
      · exact ⟨hb,hc⟩
      · exact ⟨hc,hb⟩
    rcases origin (ecols d) small y.isLt hh e with ⟨_,e0⟩|⟨j,z,hz,p,q⟩
    · obtain ⟨_,bad⟩ := outside small E0 he y.isLt out e0
      exact (ne (Fin.ext (onDiag small le y.isLt bad))).elim
    simp only [ecols,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨j,0,1,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,1,0,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,0,2,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,2,0,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,1,2,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,2,1,Fin.ext p,Fin.ext q⟩
  exact ⟨R,P,points,pairs,marks,le⟩

theorem transfer {U C : Type} (h : Verified n v r k P0 E0 L)
    (X : U ≃ Fin v) (Y : C ≃ Fin r) (M : U → Prop)
    (ink : ∀ x, M x ↔ tint L (X x).val) :
    ∃ (R : Fin n → C) (P : Fin n → Tri U),
      (∀ s y, Outside P0 (Y s).val (X y).val → ∃ i j, R i=s ∧ P i j=y) ∧
      (∀ x y, x≠y → Outside E0 (X x).val (X y).val → ∃ i j l, P i j=x ∧ P i l=y) ∧
      (∀ j, MarkedTriple M (P j)) := by
  obtain ⟨R,P,pt,pa,cl,_⟩ := h
  refine ⟨fun i => Y.symm (R i),fun i j => X.symm (P i j),?_,?_,?_⟩
  · intro s y out
    obtain ⟨i,j,h1,h2⟩ := pt _ _ out
    exact ⟨i,j,Y.symm_apply_eq.mpr h1,X.symm_apply_eq.mpr h2⟩
  · intro x y ne out
    obtain ⟨i,j,l,h1,h2⟩ := pa _ _ (X.injective.ne ne) out
    exact ⟨i,j,l,X.symm_apply_eq.mpr h1,X.symm_apply_eq.mpr h2⟩
  · intro j
    refine Embedding.liftMark X.symm ?_ (cl j)
    intro x;rw [ink,X.apply_symm_apply]

end Frames.Packed
