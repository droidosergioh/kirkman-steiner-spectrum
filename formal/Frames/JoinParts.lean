import Frames.Panels

/-! Filling a frame. The common rounds and common points are identified
across groups. Exactly one complete filling gives a complete system,
and taking only partial fillings gives another partial filling. -/
namespace Frames.Embedding
open Fintype
namespace Join
variable {I : Type} [Fintype I] {w a : I → ℕ} {c t : ℕ} {e : I → ℕ}
    (d : Panel w a) (f : ∀ i, Stock (Points (w i)) (Days (w i)) (Init (a i)) c t (e i))

abbrev B := d.B ⊕ Σ i, (f i).B

def rx (i : I) : Extra (Days (w i)) c → Extra (Round w) c :=
  Sum.map (fun x => ⟨i,x⟩) id

def px (i : I) : Plus (Points (w i)) c → Plus (Vert w) c :=
  Sum.map (fun x => ⟨i,x⟩) id

def round : B d f → Extra (Round w) c
  | .inl b => .inl (d.r b)
  | .inr ⟨i,b⟩ => rx i ((f i).r b)

def block : B d f → Tri (Plus (Vert w) c)
  | .inl b => fun j => .inl (d.p b j)
  | .inr ⟨i,b⟩ => fun j => px i ((f i).p b j)

theorem tag (b : B d f) :
    MarkedTriple (Sum.elim (marked w a) (Init t)) (block d f b) := by
  rcases b with b|⟨i,b⟩
  · exact d.closed b
  · refine liftMark (px i) ?_ ((f i).closed b)
    rintro (x|x) <;> exact Iff.rfl

theorem size :
    card (B d f)*3 = cost (card (Vert w)) (card (Round w)) c (∑ i, e i) := by
  have C : (∑ i, card (f i).B)*3 = (∑ i,18*(w i)^2) +
      (3*(∑ i,w i))*c + c/2*(6*∑ i,w i)+(∑ i,e i)*(c/2*c) := by
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(f i).num,cost,card_fin,card_fin];ring
  rw [card_sum,card_sigma,add_mul,C,cost,countVert,countRound]
  have h := d.num
  calc
    _ = (card d.B*3+∑ i,18*(w i)^2) + (3*(∑ i,w i))*c +
        c/2*(6*∑ i,w i)+(∑ i,e i)*(c/2*c) := by ring
    _ = _ := by rw [h];ring

theorem inGroup (i : I) (r : Extra (Days (w i)) c) (x : Plus (Points (w i)) c)
    (h : needed (e i) r x) :
    ∃ b j, round d f b = rx i r ∧ block d f b j = px i x := by
  obtain ⟨b,j,hr,hx⟩ := (f i).cover r x h
  exact ⟨.inr ⟨i,b⟩,j,congrArg (rx i) hr,congrArg (px i) hx⟩

theorem meet (i : I) (x y : Plus (Points (w i)) c)
    (ne : px (w:=w) i x ≠ px i y) (h : needed (e i) x y) :
    ∃ b j k, block d f b j=px i x ∧ block d f b k=px i y := by
  obtain ⟨b,j,k,hx,hy⟩ := (f i).pairs x y (fun he => ne (congrArg (px i) he)) h
  exact ⟨.inr ⟨i,b⟩,j,k,congrArg (px i) hx,congrArg (px i) hy⟩

variable (one : (∑ i,e i)=1 → ∃ i,e i=1)
include one

theorem points (r : Extra (Round w) c) (x : Plus (Vert w) c)
    (need : needed (∑ i,e i) r x) :
    ∃ b j, round d f b=r ∧ block d f b j=x := by
  rcases r with ⟨i,r⟩|r <;> rcases x with ⟨k,x⟩|x
  · by_cases eq : i=k
    · subst k
      exact inGroup d f i (.inl r) (.inl x) (.inl rfl)
    · obtain ⟨b,j,hr,hx⟩ := d.cover ⟨i,r⟩ ⟨k,x⟩ eq
      exact ⟨.inl b,j,congrArg Sum.inl hr,congrArg Sum.inl hx⟩
  · exact inGroup d f i (.inl r) (.inr x) (.inl rfl)
  · exact inGroup d f k (.inr r) (.inl x) (.inr (.inl rfl))
  · have ee : (∑ i,e i)=1 := by simpa [needed] using need
    obtain ⟨i,hi⟩ := one ee
    exact inGroup d f i (.inr r) (.inr x) (.inr (.inr hi))

theorem pairs (x y : Plus (Vert w) c) (ne : x≠y)
    (need : needed (∑ i,e i) x y) :
    ∃ b j k, block d f b j=x ∧ block d f b k=y := by
  rcases x with ⟨i,x⟩|x <;> rcases y with ⟨k,y⟩|y
  · by_cases eq : i=k
    · subst k
      exact meet d f i (.inl x) (.inl y) ne (.inl rfl)
    · obtain ⟨b,j,l,hx,hy⟩ := d.pairs ⟨i,x⟩ ⟨k,y⟩ eq
      exact ⟨.inl b,j,l,congrArg Sum.inl hx,congrArg Sum.inl hy⟩
  · exact meet d f i (.inl x) (.inr y) ne (.inl rfl)
  · exact meet d f k (.inr x) (.inl y) ne (.inr (.inl rfl))
  · have ee : (∑ i,e i)=1 := by simpa [needed] using need
    obtain ⟨i,hi⟩ := one ee
    exact meet d f i (.inr x) (.inr y) ne (.inr (.inr hi))

end Join

open Join
variable {I : Type} [Fintype I] {w a : I → ℕ} {c t : ℕ}

theorem Ready.join (d : Ready w a) (ht : t ≤ c) (e : I → ℕ)
    (f : ∀ i, Piece (w i) (a i) c t (e i))
    (one : (∑ i,e i)=1 → ∃ i,e i=1) :
    Piece (∑ i,w i) (∑ i,a i) c t (∑ i,e i) := by
  classical
  obtain ⟨d⟩ := d
  let g (i) := Classical.choice (f i).2.2
  exact Stock.wrap ⟨B d g,round d g,block d g,size d g,points d g one,pairs d g one,tag d g⟩
    (countVert w) (countRound w) (marks d.limit) ht

theorem Ready.all (d : Ready w a) (ht : t ≤ c) (f : ∀ i, Piece (w i) (a i) c t 0) :
    Piece (∑ i,w i) (∑ i,a i) c t 0 := by
  simpa only [Finset.sum_const_zero] using d.join ht (fun _ => 0) f (by simp)

theorem Ready.last (d : Ready w a) (j : I) (g : Piece (w j) (a j) c t 1)
    (f : ∀ i, i≠j → Piece (w i) (a i) c t 0) :
    Piece (∑ i,w i) (∑ i,a i) c t 1 := by
  classical
  let e (i : I) := if i=j then 1 else 0
  have one : (∑ i,e i)=1 := by simp [e]
  rw [←one]
  apply d.join g.2.1
  · intro i
    by_cases h : i=j
    · subst i;simpa [e] using g
    · simpa [e,h] using f i h
  exact fun _ => ⟨j,by simp [e]⟩

end Frames.Embedding
