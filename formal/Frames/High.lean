import Frames.Intervals
import Frames.Three
import Frames.Cores

/-! Scale by three. A hole of order fifteen permits a second
residue class for the total. -/
namespace Frames.Embedding
open Inputs
variable {k δ q y j m : ℕ}

abbrev CorePlan (q : ℕ) :=
  Ready (fun _ : Fin q => 2) (fun _ => 6)

theorem CorePlan.fill (p : CorePlan q) (d : δ ≤ 1) :
    Piece (6*q) (6*q) 15 (1+2*δ) 0 := by
  have t : Piece 6 6 15 (1+2*δ) 0 := by
    rcases bit d with e|e <;> rw [e]
    · exact diamond1
    · exact diamond3
  have g := p.triple.all (by omega : 1+2*δ ≤ 15) (fun _ => t)
  simpa [mul_comm] using g

theorem CorePlan.part (p : CorePlan q) (d : δ ≤ 1) (l : 4 ≤ q)
    (a : j=0 ∨ j=2) (u : 6*q < m) (b : Before δ m) :
    Piece (6*q) (6*q) (6*j+3) (1+2*δ) 0 := by
  rcases a with rfl|rfl
  · exact b.cut d u (by omega)
  exact p.fill d

theorem whiteHigh (d : δ ≤ 1) (a : j=0 ∨ j=2)
    (l : j=2 → y=5 ∨ y=8 ∨ y=14) :
    Piece (3*y) 0 (6*j+3) (1+2*δ) 0 := by
  rcases a with rfl|rfl
  · exact white3 _ d
  rcases l rfl with rfl|rfl|rfl
  · exact white5.erase (by omega) (by decide)
  · exact white8.erase (by omega) (by decide)
  · exact white14.erase (by omega) (by decide)

theorem Span.four6 (y j : ℕ) (d : δ ≤ 1) (h : Has q 5) (g : CorePlan q) (p : 4 ≤ q)
    (l : 4*q ≤ k) (u : k ≤ 5*q) (a : j=0 ∨ j=2) (v : 2*(k-4*q) ≤ y) (r : y ≤ 3*q) :
    Span k δ (24*q+3*y+j) (24*q+3*y+j) := by
  intro m lo hi b
  have t := R5.inflate (Four.two h (by omega) v r)
  dsimp only at t
  rw [show 3*(2*q)=6*q by omega] at t
  have f := g.part d p a (by omega) b
  have z := b.last (s:=3*y) (k:=k-4*q) (j:=j) d (by omega) (by omega) (by omega)
  have x := R5.last5 t f f f f z
  exact conclude x d (by omega) (by dsimp; omega) (by dsimp; omega)

theorem Span.tri6 (y j : ℕ) (d : δ ≤ 1) (h : Has q 5) (g : CorePlan q) (p : 4 ≤ q)
    (l : 3*q ≤ k) (u : k ≤ 4*q) (a : j=0 ∨ j=2) (v : q ≤ y) (r : y ≤ 3*q)
    (w : j=2 → y=5 ∨ y=8 ∨ y=14) :
    Span k δ (24*q+3*y+j) (24*q+3*y+j) := by
  intro m lo hi b
  have t := R5.inflate (Three.lift (d:=2) (r:=k-3*q) (s:=y) h (by omega)
    (.inl ⟨rfl,v,r⟩))
  dsimp only at t
  rw [show 3*(2*q)=6*q by omega] at t
  have f := g.part d p a (by omega) b
  have z := b.last (s:=6*q) (k:=k-3*q) (j:=j) d (by omega) (by omega) (by omega)
  have x := R5.last4 t f f f z (whiteHigh d a w)
  exact conclude x d (by omega) (by dsimp; omega) (by dsimp; omega)

end Frames.Embedding
