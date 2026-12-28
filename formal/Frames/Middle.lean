import Frames.Intervals
import Frames.Three

namespace Frames.Embedding.Span
variable {k δ q r s m j d : ℕ}

theorem tri2 (hδ : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 3*q ≤ k) (u : k ≤ 4*q) :
    Span k δ (9*q+δ) (11*q+δ) := by
  intro m lo hi b
  let r := k-3*q
  let s := m-8*q-δ
  have t := Three.lift (r:=r) (d:=2) (s:=s) h (by omega)
    (.inl ⟨rfl,by omega,by omega⟩)
  have f := b.low hδ (q:=q) (by omega) (by omega)
  have g := b.last (s:=2*q) (k:=r) (j:=δ) hδ (by omega) (by omega) (by omega)
  exact conclude (R5.last4 t f f f g (whiteLow (s:=s) (by omega) hδ)) hδ
    (by omega) (by dsimp; omega) (by dsimp; omega)

theorem byThree (hδ : δ ≤ 1) (h : Has q 5) (l : k=3*q+r) (u : r ≤ q)
    (lo : 2*q+δ ≤ d*q) (lt : d*q < m) (hm : 4*(d*q)+s=m) (e : Three.Range d q s)
    (b : Before δ m) : Goal k δ m := by
  have t := Three.lift h u e
  have f := b.cut hδ lt lo
  have g := b.last3 (s:=d*q) (k:=r) hδ lt (by omega)
  exact conclude (R5.last4 t f f f g (white3 s hδ)) hδ
    (by omega) (by dsimp; omega) (by dsimp; omega)

theorem tri3 (hδ : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 3*q ≤ k) (u : k ≤ 4*q) :
    Span k δ (12*q) (16*q) := by
  intro m lo hi b
  exact byThree (s:=m-12*q) (r:=k-3*q) (d:=3) hδ h (by omega) (by omega)
    (by omega) (by omega) (by omega) (.inr (.inl ⟨rfl,by omega⟩)) b

theorem tri4 (hδ : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 3*q ≤ k) (u : k ≤ 4*q) :
    Span k δ (16*q+2) (21*q) := by
  intro m lo hi b
  exact byThree (s:=m-16*q) (r:=k-3*q) (d:=4) hδ h (by omega) (by omega)
    (by omega) (by omega) (by omega) (.inr (.inr ⟨rfl,by omega,by omega⟩)) b

theorem byFour (hδ : δ ≤ 1) (p : 4 ≤ q) (t : Four.Form q d s r) (l : k=4*q+r)
    (lo : 2*q+δ ≤ d*q) (lt : d*q < m) (hm : 4*(d*q)+s=m)
    (u : 2*r+δ ≤ s ∨ s=0 ∧ r=0) (b : Before δ m) : Goal k δ m := by
  have f := b.cut hδ lt lo
  have g := b.last3 hδ (by omega) u
  exact conclude (R5.last5 t f f f f g) hδ
    (by omega) (by dsimp; omega) (by dsimp; omega)

theorem four3 (hδ : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 4*q ≤ k) (u : k ≤ 5*q) :
    Span k δ (4*q+2*k+δ) (16*q) := by
  intro m lo hi b
  have t := Four.three (r:=k-4*q) (s:=m-12*q) h (by omega) (by omega) (by omega)
  exact byFour hδ p t (by omega) (by omega) (by omega) (by omega) (by omega) b

theorem four4 (hδ : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 4*q ≤ k) (u : k ≤ 5*q) :
    Span k δ (8*q+2*k+δ+(if k=4*q then 2 else 0)) (25*q-k) := by
  intro m lo hi b
  split at lo <;>
    exact byFour hδ p (Four.four (r:=k-4*q) (s:=m-16*q) h
      (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) b

theorem four5 (hδ : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 4*q ≤ k)
    (u : k-4*q+j ≤ q) :
    Span k δ (20*q+5*(k-4*q)+4*j) (20*q+5*(k-4*q)+5*j) := by
  intro m lo hi b
  have t := Four.five (s:=m-20*q) h u (by omega) (by omega)
  exact byFour hδ p t (by omega) (by omega) (by omega) (by omega) (by omega) b

end Frames.Embedding.Span
