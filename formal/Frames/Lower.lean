import Frames.Six
import Frames.Intervals

/-! Intervals starting at, or close to, the necessary lower bound. -/
namespace Frames.Embedding.Span
variable {k δ q s m j i : ℕ}

theorem four2 (d : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 4*q ≤ k) (u : k ≤ 5*q) :
    Span k δ (2*k+δ) (11*q+δ) := by
  intro m lo hi b
  let r := k-4*q
  let s := m-8*q-δ
  have t := Four.two (r:=r) (s:=s) h (by omega) (by omega) (by omega)
  have f := b.low d (q:=q) (by omega) (by omega)
  have g := b.last (s:=s) (k:=r) (j:=δ) d (by omega) (by omega) (by omega)
  exact conclude (R5.last5 t f f f f g) d lo (by dsimp; omega) (by dsimp; omega)

theorem six (d : δ ≤ 1) (h : Has q 6) (p : 5 ≤ q) (l : 4*q ≤ k) (u : k ≤ 6*q) :
    Span k δ (2*k+δ) (13*q+δ) := by
  intro m lo hi b
  have f := b.low d (q:=q) (by omega) (by omega)
  by_cases small : k ≤ 5*q
  · by_cases bot : m ≤ 11*q+δ
    · exact four2 d h.left (by omega) l small m lo bot b
    let r := k-4*q
    let s := m-10*q-δ
    have t := Six.left (r:=r) (s:=s) h (by omega) (by omega) (by omega)
    have g := b.last (s:=2*q) (k:=r) (j:=δ) d (by omega) (by omega) (by omega)
    have y := whiteLow (s:=s) (by omega) d
    exact conclude (R6.last5 t f f f f g y) d lo (by dsimp; omega) (by dsimp; omega)
  let r := k-5*q
  let s := m-10*q-δ
  have t := Six.right (r:=r) (s:=s) h (by omega) (by omega) (by omega)
  have g := b.last (s:=s) (k:=r) (j:=δ) d (by omega) (by omega) (by omega)
  exact conclude (R6.last6 t f f f f f g) d lo (by dsimp; omega) (by dsimp; omega)

theorem inter (d : δ ≤ 1) (h : Has q 6) (p : 5 ≤ q) (l : 4*q ≤ k)
    (u : k-4*q+j ≤ q) (v : i ≤ q) :
    Span k δ (12*q+3*(k-4*q+j)+2*i) (12*q+3*(k-4*q+j)+2*i) := by
  intro m lo hi b
  let r := k-4*q
  have t := Six.inter h u v
  have f := b.cut d (s:=3*q) (k:=q) (by omega) (by omega)
  have g := b.last3 (s:=3*(r+j)) (k:=r) d (by omega) (by omega)
  exact conclude (R6.last5 t f f f f g (white3 (2*i) d)) d (by omega)
    (by dsimp; omega) (by dsimp; omega)

end Frames.Embedding.Span
