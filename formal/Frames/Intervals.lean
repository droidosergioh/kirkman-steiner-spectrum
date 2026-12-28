import Frames.Nines
import Frames.Triple
import Frames.Peel
import Frames.Spectra

/-! We use v=6m+3 and u=6k+(1+2δ), with δ either zero or one.
The induction parameter is m. The inner order is free to change. -/
namespace Frames.Embedding

def Goal (k δ m : ℕ) := ExistsKTS (6*m+3) (6*k+(1+2*δ))
def Before (δ m : ℕ) := ∀ n k, n<m → 2*k+δ ≤ n → Goal k δ n
def Span (k δ a b : ℕ) := ∀ m, a ≤ m → m ≤ b → Before δ m → Goal k δ m

variable {k δ a b s t i j m q n u c : ℕ}

theorem bit (h : δ ≤ 1) : 1+2*δ=1 ∨ 1+2*δ=3 := by omega

namespace Span

theorem link (x : Span k δ a b) (y : Span k δ i j) (ok : i ≤ b+1) :
    Span k δ a j := by
  intro m p r h
  by_cases z : m ≤ b
  · exact x m p z h
  exact y m (by omega) r h

theorem trim (x : Span k δ a b) (l : a ≤ i) (h : j ≤ b) : Span k δ i j :=
  fun _ x₁ x₂ => x _ (l.trans x₁) (x₂.trans h)

theorem direct (x : ExistsKTS (6*m+3) (6*k+(1+2*δ))) : Span k δ m m := by
  intro n l r _
  rw [show n=m by omega]
  exact x

theorem boundary (k : ℕ) (h : δ ≤ 1) : Span k δ (2*k+δ) (2*k+δ) := by
  apply direct
  rcases Nat.eq_zero_or_pos δ with z|p
  · subst δ
    convert everyOne k using 1; omega
  convert allSubsystemsAtGapThree (6*k+3) (by omega) using 1 <;> omega

theorem fano (m : ℕ) : Span 1 0 2 m := by
  intro n a _ _
  exact (fanoSpectrum _).mpr ⟨by omega,by omega⟩

theorem triple (l : 2*k+δ ≤ n) : Span k δ (3*n+1) (3*n+1) := by
  intro m p r h
  rw [show m=3*n+1 by omega]
  exact Trip.full (h n k (by omega) l)

end Span

theorem conclude (h : Piece n (6*u) c (1+2*δ) 1) (d : δ ≤ 1)
    (lo : 2*k+δ ≤ m) (hm : 6*n+c=6*m+3) (hu : u=k) : Goal k δ m := by
  have t := h.finish (by omega) (by omega)
  rwa [hm,hu] at t

namespace Before

theorem last (h : Before δ m) (d : δ ≤ 1)
    (lt : s+j < m) (space : k ≤ s) (lo : 2*k+δ ≤ s+j ∨ s+j=0) :
    Piece s (6*k) (6*j+3) (1+2*δ) 1 := by
  rcases lo with lo|lo
  · apply Piece.last _ (by omega) (by omega) (by omega)
    rw [show 6*s+(6*j+3)=6*(s+j)+3 by omega]
    exact h _ _ lt lo
  rw [show s=0 by omega,show j=0 by omega,show k=0 by omega]
  exact Piece.base (bit d)

theorem last3 (h : Before δ m) (d : δ ≤ 1)
    (lt : s < m) (lo : 2*k+δ ≤ s ∨ s=0 ∧ k=0) :
    Piece s (6*k) 3 (1+2*δ) 1 :=
  h.last (j:=0) d lt (by omega) (by omega)

theorem cut (h : Before δ m) (d : δ ≤ 1)
    (lt : s < m) (lo : 2*k+δ ≤ s) : Piece s (6*k) 3 (1+2*δ) 0 :=
  Piece.cut (h s k lt lo) (bit d)

theorem low (h : Before δ m) (d : δ ≤ 1)
    (l : 2 ≤ q) (lt : 2*q < m) : Piece (2*q) (6*q) (6*δ+3) (1+2*δ) 0 := by
  rcases Nat.eq_zero_or_pos δ with z|p
  · subst δ
    exact h.cut d lt (by omega)
  have e : δ=1 := by omega
  subst δ
  exact Reserve.low q l

end Before

theorem white3 (s : ℕ) (d : δ ≤ 1) : Piece s 0 3 (1+2*δ) 0 := by
  rcases Nat.eq_zero_or_pos s with rfl|a
  · exact Piece.empty (by omega)
  have e := tiny a (bit d)
  exact Piece.cut (a:=0) (by rw [zero_add]; exact e) (bit d)

theorem whiteLow (h : s=0 ∨ 3 ≤ s) (d : δ ≤ 1) :
    Piece s 0 (6*δ+3) (1+2*δ) 0 := by
  rcases Nat.eq_zero_or_pos δ with z|p
  · subst δ; exact white3 _ d
  have e : δ=1 := by omega
  subst δ
  exact Nines.pure h (by decide)

end Frames.Embedding
