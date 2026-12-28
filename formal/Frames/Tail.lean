import Frames.Intervals
import Frames.Four

/-! The other groups are now unmarked. In a fully filled last
group any subset of the required size can be assigned to the hole. -/
namespace Frames.Embedding.Span
variable {k δ q s m j : ℕ}

theorem tail (d : δ ≤ 1) (h : Has q 5) (p : 4 ≤ q) (l : 1 ≤ k) :
    Span k δ (8*q+2*k+δ) (11*q+1) := by
  intro m lo hi b
  let s := m-8*q-1
  have t := Four.two (r:=0) (s:=s) h (by omega) (by omega) (by omega)
  have w := R5.focus t k (by dsimp; omega)
  have f := (Reserve.low q (by omega)).erase (u:=1+2*δ) (by omega) (by decide)
  have g := b.last (s:=s) (k:=k) (j:=1) d (by omega) (by omega) (by omega)
  exact conclude (R5.last5 w f f f f g) d (by omega)
    (by dsimp; omega) (by dsimp; omega)

theorem finalSix (d : δ ≤ 1) (h : Has q 6) (p : 5 ≤ q)
    (f : Piece q 0 (6*j+3) (1+2*δ) 0) (l : k ≤ s) (u : s ≤ 2*q)
    (lo : 2*k+δ ≤ s+j) (hm : m=5*q+s+j) (b : Before δ m) : Goal k δ m := by
  have w := R6.focus (Pure.six h u) k l
  have g := b.last (j:=j) d (by omega) l (.inl lo)
  exact conclude (R6.last6 w f f f f f g) d (by omega)
    (by dsimp; omega) (by dsimp; omega)

theorem endRange (d : δ ≤ 1) (h : Has q 6) (p : 5 ≤ q) (l : 1 ≤ k) :
    Span k δ (5*q+2*k+δ) (7*q+(if q%2=1 then q/2 else 1)) := by
  intro m lo hi b
  by_cases small : m ≤ 7*q+1
  · have f := Nines.pure (s:=q) (t:=1+2*δ) (by omega) (by omega)
    exact finalSix (j:=1) (s:=m-5*q-1) d h p f
      (by omega) (by omega) (by omega) (by omega) b
  have odd : q%2=1 := by split at hi <;> omega
  rw [ite_eq_left odd] at hi
  have f := Trip.shell (s:=q) (t:=1+2*δ) (tiny (s:=q/2) (by omega) (bit d))
    (by omega) (by omega) (by omega)
  exact finalSix (j:=q/2) (s:=m-5*q-q/2) d h p f
    (by omega) (by omega) (by omega) (by omega) b

end Frames.Embedding.Span
