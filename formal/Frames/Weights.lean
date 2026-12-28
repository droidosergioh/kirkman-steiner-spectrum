import Frames.Panels

/-! The fundamental construction with different point weights.
On any two nonempty columns, the rows project bijectively to the
Cartesian product. Empty columns may be present for convenience. -/
namespace Frames.Embedding.Weights
open Fintype Function

variable {I Q : Type} [Fintype I] [Fintype Q]

def tot (w : I → Q → ℕ) (i : I) := ∑ x, w i x
def row (w : I → Q → ℕ) (d : I → Q) (i : I) := w i (d i)
def Orth (w : I → Q → ℕ) (d : Q × Q → I → Q) :=
  ∀ i j, i ≠ j → tot w i ≠ 0 → tot w j ≠ 0 →
    Bijective (fun z => (d z i,d z j))

def cross [DecidableEq I] (w : I → ℕ) : ℕ :=
  ∑ i, ∑ j, if i=j then 0 else w i*w j

theorem square [DecidableEq I] (w : I → ℕ) :
    cross w + ∑ i, (w i)^2 = (∑ i, w i)^2 := by
  rw [cross,←Finset.sum_add_distrib,pow_two,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Fintype.sum_ite_eq i (fun j => (w j)^2),← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases e : i=j
  · subst j; simp [pow_two]
  · simp [e]

variable {w a : I → Q → ℕ} {d : Q × Q → I → Q}

omit [Fintype I] in
theorem single (w : I → Q → ℕ) (i : I) (x : Q) : w i x ≤ tot w i :=
  Finset.single_le_sum (f:=w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

omit [Fintype I] in
theorem product (h : Orth w d) (i j : I) (ne : i ≠ j) :
    (∑ z, row w (d z) i * row w (d z) j) = tot w i * tot w j := by
  by_cases li : tot w i = 0
  · have zero (x : Q) : w i x=0 := Nat.eq_zero_of_le_zero ((single w i x).trans li.le)
    simp [li,row,zero]
  by_cases lj : tot w j = 0
  · have zero (x : Q) : w j x=0 := Nat.eq_zero_of_le_zero ((single w j x).trans lj.le)
    simp [lj,row,zero]
  let e := Equiv.ofBijective _ (h i j ne li lj)
  have f := e.sum_comp (fun p : Q × Q => w i p.1 * w j p.2)
  conv_rhs at f => rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul] at f
  exact f

theorem crossSum [DecidableEq I] (h : Orth w d) :
    (∑ z, cross (row w (d z))) = cross (tot w) := by
  unfold cross
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases e : i=j
  · simp [e]
  · simp only [ite_eq_right e]
    exact product h i j e

variable (f : ∀ z, Panel (row w (d z)) (row a (d z)))

abbrev B := Σ z, (f z).B
abbrev X (w : I → Q → ℕ) := Σ i, Vert (w i)
abbrev C (w : I → Q → ℕ) := Σ i, Round (w i)

def placeR (w : I → Q → ℕ) (u : I → Q) (x : Round (row w u)) : C w :=
  ⟨x.1,u x.1,x.2⟩

def placeP (w : I → Q → ℕ) (u : I → Q) (x : Vert (row w u)) : X w :=
  ⟨x.1,u x.1,x.2⟩

def round (b : B f) : C w := placeR w (d b.1) ((f b.1).r b.2)
def block (b : B f) (i : Fin 3) : X w := placeP w (d b.1) ((f b.1).p b.2 i)

theorem size (h : Orth w d) :
    card (B f)*3 + (∑ i,18*(tot w i)^2) = 18*(∑ i,tot w i)^2 := by
  classical
  have g (z) : card (f z).B*3 = 18*cross (row w (d z)) := by
    have e := (f z).num
    rw [← square,mul_add,← Finset.mul_sum] at e
    exact Nat.add_right_cancel e
  rw [card_sigma,Finset.sum_mul]
  simp only [g,←Finset.mul_sum]
  rw [crossSum h,← square (tot w),mul_add]

theorem points (h : Orth w d) (j : C w) (x : X w) (ne : j.1 ≠ x.1) :
    ∃ b i, round f b=j ∧ block f b i=x := by
  obtain ⟨l,u,j⟩ := j
  obtain ⟨k,v,x⟩ := x
  have hl : tot w l ≠ 0 := by have := single w l u;have := j.isLt; omega
  have hk : tot w k ≠ 0 := by have := single w k v;have := x.isLt; omega
  obtain ⟨z,hz⟩ := (h l k ne hl hk).surjective (u,v)
  obtain ⟨p,q⟩ := Prod.mk.inj hz
  subst u;subst v
  obtain ⟨b,i,r,t⟩ := (f z).cover ⟨l,j⟩ ⟨k,x⟩ ne
  exact ⟨⟨z,b⟩,i,congrArg (placeR w (d z)) r,congrArg (placeP w (d z)) t⟩

theorem pairs (h : Orth w d) (x y : X w) (ne : x.1 ≠ y.1) :
    ∃ b i j, block f b i=x ∧ block f b j=y := by
  obtain ⟨l,u,x⟩ := x
  obtain ⟨k,v,y⟩ := y
  have hl : tot w l ≠ 0 := by have := single w l u;have := x.isLt; omega
  have hk : tot w k ≠ 0 := by have := single w k v;have := y.isLt; omega
  obtain ⟨z,hz⟩ := (h l k ne hl hk).surjective (u,v)
  obtain ⟨p,q⟩ := Prod.mk.inj hz
  subst u;subst v
  obtain ⟨b,i,j,r,t⟩ := (f z).pairs ⟨l,x⟩ ⟨k,y⟩ ne
  exact ⟨⟨z,b⟩,i,j,congrArg (placeP w (d z)) r,congrArg (placeP w (d z)) t⟩

theorem assemble (h : Orth w d) (le : ∀ i x, a i x ≤ 6*w i x)
    (rows : ∀ z, Ready (row w (d z)) (row a (d z))) : Ready (tot w) (tot a) := by
  let f (z) := Classical.choice (rows z)
  refine Ready.bundle (X:=fun i => Vert (w i)) (C:=fun i => Round (w i))
    (fun i => marked (w i) (a i)) (fun i => countVert _) (fun i => countRound _)
    (fun i => marks (le i)) (round f) (block f) (size f h) (points f h) (pairs f h) ?_
  exact fun b => (f b.1).closed b.2

end Frames.Embedding.Weights
