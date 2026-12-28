import Frames.Spread

namespace Frames.Embedding
abbrev Part (c t : ℕ) (p : Cell) := Piece p.1 (6*p.2) c t 0
abbrev Full (c t : ℕ) (p : Cell) := Piece p.1 (6*p.2) c t 1

variable {a b d e f g : Cell} {c t : ℕ}
theorem sixSum (h : Fin 6 → ℕ) :
    ∑ i,h i=h 0+h 1+h 2+h 3+h 4+h 5 := by
  simp [Fin.sum_univ_succ,←add_assoc]

theorem R6.all (r : R6 a b d e f g) (ha : Part c t a) (hb : Part c t b)
    (hd : Part c t d) (he : Part c t e) (hf : Part c t f) (hg : Part c t g) :
    Piece (a.1+b.1+d.1+e.1+f.1+g.1) (6*(a.2+b.2+d.2+e.2+f.2+g.2)) c t 0 := by
  unfold R6 at r
  have x := r.all ha.2.1 (by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
    · exact he
    · exact hf
    · exact hg)
  rw [sixSum,sixSum] at x
  simp only [Nat.mul_add]
  exact x

theorem R6.last4 (r : R6 a b d e f g) (ha : Part c t a) (hb : Part c t b)
    (hd : Part c t d) (he : Full c t e) (hf : Part c t f) (hg : Part c t g) :
    Piece (a.1+b.1+d.1+e.1+f.1+g.1) (6*(a.2+b.2+d.2+e.2+f.2+g.2)) c t 1 := by
  unfold R6 at r
  have x := r.last 3 he (by
    intro i h
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
    · exact (h rfl).elim
    · exact hf
    · exact hg)
  rw [sixSum,sixSum] at x
  simp only [Nat.mul_add]
  exact x

theorem R6.last5 (r : R6 a b d e f g) (ha : Part c t a) (hb : Part c t b)
    (hd : Part c t d) (he : Part c t e) (hf : Full c t f) (hg : Part c t g) :
    Piece (a.1+b.1+d.1+e.1+f.1+g.1) (6*(a.2+b.2+d.2+e.2+f.2+g.2)) c t 1 := by
  unfold R6 at r
  have x := r.last 4 hf (by
    intro i h
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
    · exact he
    · exact (h rfl).elim
    · exact hg)
  rw [sixSum,sixSum] at x
  simp only [Nat.mul_add]
  exact x

theorem R6.last6 (r : R6 a b d e f g) (ha : Part c t a) (hb : Part c t b)
    (hd : Part c t d) (he : Part c t e) (hf : Part c t f) (hg : Full c t g) :
    Piece (a.1+b.1+d.1+e.1+f.1+g.1) (6*(a.2+b.2+d.2+e.2+f.2+g.2)) c t 1 := by
  unfold R6 at r
  have x := r.last 5 hg (by
    intro i h
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
    · exact he
    · exact hf
    · exact (h rfl).elim)
  rw [sixSum,sixSum] at x
  simp only [Nat.mul_add]
  exact x

theorem R5.last4 (r : R5 a b d e f) (ha : Part c t a) (hb : Part c t b)
    (hd : Part c t d) (he : Full c t e) (hf : Part c t f) :
    Piece (a.1+b.1+d.1+e.1+f.1) (6*(a.2+b.2+d.2+e.2+f.2)) c t 1 :=
  R6.last4 r ha hb hd he hf (Piece.empty ha.2.1)

theorem R5.last5 (r : R5 a b d e f) (ha : Part c t a) (hb : Part c t b)
    (hd : Part c t d) (he : Part c t e) (hf : Full c t f) :
    Piece (a.1+b.1+d.1+e.1+f.1) (6*(a.2+b.2+d.2+e.2+f.2)) c t 1 :=
  R6.last5 r ha hb hd he hf (Piece.empty ha.2.1)

theorem R6.inflate (r : R6 a b d e f g) :
    R6 (3*a.1,a.2) (3*b.1,b.2) (3*d.1,d.2)
       (3*e.1,e.2) (3*f.1,f.2) (3*g.1,g.2) := by
  unfold R6 at r ⊢
  exact r.triple.move (Equiv.refl _) (by intro i; fin_cases i <;> rfl) (fun _ => rfl)

theorem R5.inflate (r : R5 a b d e f) :
    R5 (3*a.1,a.2) (3*b.1,b.2) (3*d.1,d.2) (3*e.1,e.2) (3*f.1,f.2) :=
  R6.inflate r

end Frames.Embedding
