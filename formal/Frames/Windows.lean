import Frames.Outer
import Frames.High
import Frames.MaskRange
import Frames.Masks

namespace Frames.Embedding
variable {d a b c e k : ℕ}

def Window (d a b : ℕ) :=
  ∀ k, a ≤ k → k ≤ b → Span k d (2*k+d) (6*k+62)

theorem Window.point (h : Span k d (2*k+d) (6*k+62)) : Window d k k := by
  intro i l u
  rw [show i=k by omega]
  exact h

theorem Window.join (x : Window d a b) (y : Window d c e) (l : c ≤ b+1) :
    Window d a e := by
  intro i lo hi
  by_cases t : i ≤ b
  · exact x i lo t
  exact y i (by omega) hi

end Frames.Embedding
