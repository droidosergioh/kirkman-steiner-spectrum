import Frames.Panels

/-! Replace each point by three copies. Copies of old marked points
with coordinate zero stay marked. A resolvable transversal design on
three groups of three replaces each block. -/
namespace Frames.Embedding
open Fintype
namespace Scale

def term (r z : J) (i : Fin 3) : J := z+(i.val : J)*r

theorem point : ∀ (i : Fin 3) (r x : J), ∃ z, term r z i=x := by decide
theorem pair : ∀ i j : Fin 3, i≠j → ∀ x y, ∃ r z, term r z i=x ∧ term r z j=y := by decide
theorem closed : ∀ i j k : Fin 3, i≠j → ∀ r z, term r z i=0 → term r z j=0 →
    term r z k=0 := by decide

variable {I : Type} [Fintype I] {w a : I → ℕ} (d : Panel w a)

abbrev B := d.B × J × J
abbrev X (w : I → ℕ) (i : I) := Points (w i) × J
abbrev C (w : I → ℕ) (i : I) := Days (w i) × J

def tag (w a : I → ℕ) (i : I) (x : X w i) := Init (a i) x.1 ∧ x.2=0

include d in
theorem mass (i : I) : cnt (tag w a i) = a i := by
  classical
  have E : {x // tag w a i x} ≃ {x : Points (w i) // Init (a i) x} × {j : J // j=0} :=
    Equiv.subtypeProdEquivProd (p:=Init (v:=6*w i) (a i)) (q:=fun j : J => j=0)
  rw [cnt.card,card_congr E,card_prod,card_subtype_eq,mul_one,←cnt.card]
  exact cnt.init (d.limit i)

def round (b : B d) : Sigma (C w) :=
  ⟨(d.r b.1).1,(d.r b.1).2,b.2.1⟩

def block (b : B d) (i : Fin 3) : Sigma (X w) :=
  ⟨(d.p b.1 i).1,(d.p b.1 i).2,term b.2.1 b.2.2 i⟩

theorem size :
    card (B d)*3 + (∑ i,18*(3*w i)^2) = 18*(∑ i,3*w i)^2 := by
  have h : (∑ i,18*(3*w i)^2) = 9*(∑ i,18*(w i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h,show (∑ i,3*w i) = 3*∑ i,w i by rw [Finset.mul_sum],card_prod,card_prod,show card J=3 by simp [J,ZMod.card]]
  calc
    _ = 9*(card d.B*3+∑ i,18*(w i)^2) := by ring
    _ = _ := by rw [d.num];ring

theorem cover : ∀ (r : Sigma (C w)) (x : Sigma (X w)), r.1≠x.1 →
    ∃ b i, round d b=r ∧ block d b i=x := by
  rintro ⟨l,u,r⟩ ⟨k,v,x⟩ ne
  obtain ⟨b,i,hr,hx⟩ := d.cover ⟨l,u⟩ ⟨k,v⟩ ne
  obtain ⟨z,hz⟩ := point i r x
  refine ⟨(b,r,z),i,congrArg (fun z : Round w => (⟨z.1,z.2,r⟩ : Sigma (C w))) hr,?_⟩
  change (⟨(d.p b i).1,(d.p b i).2,term r z i⟩ : Sigma (X w)) = _
  rw [hx,hz]

theorem pairs : ∀ x y : Sigma (X w), x.1≠y.1 →
    ∃ b i j, block d b i=x ∧ block d b j=y := by
  rintro ⟨l,u,x⟩ ⟨k,v,y⟩ ne
  obtain ⟨b,i,j,hx,hy⟩ := d.pairs ⟨l,u⟩ ⟨k,v⟩ ne
  have ij : i≠j := fun e => (show l≠k from ne) (congrArg (fun z : Vert w => z.1)
    (hx.symm.trans ((congrArg (d.p b) e).trans hy)))
  obtain ⟨r,z,hi,hj⟩ := pair i j ij x y
  refine ⟨(b,r,z),i,j,?_,?_⟩
  · change (⟨(d.p b i).1,(d.p b i).2,term r z i⟩ : Sigma (X w)) = _
    rw [hx,hi]
  · change (⟨(d.p b j).1,(d.p b j).2,term r z j⟩ : Sigma (X w)) = _
    rw [hy,hj]

end Scale
open Scale
variable {I : Type} [Fintype I] {w a : I → ℕ}

theorem Ready.triple (h : Ready w a) : Ready (fun i => 3*w i) a := by
  obtain ⟨d⟩ := h
  refine Ready.bundle (X:=X w) (C:=C w) (tag w a) ?_ ?_ (mass d)
    (round d) (block d) (size d) (cover d) (pairs d) ?_
  · intro i
    simp [X,J,ZMod.card]
    ring
  · intro i
    simp [C,J,ZMod.card]
    ring
  intro b i j k ne hi hj
  exact ⟨d.closed b.1 i j k ne hi.1 hj.1,closed i j k ne _ _ hi.2 hj.2⟩

end Frames.Embedding
