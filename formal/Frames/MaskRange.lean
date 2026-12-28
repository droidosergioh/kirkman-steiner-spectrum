import Frames.Intervals
import Frames.Pattern

namespace Frames.Embedding
variable {k δ q a b c e r d x y : ℕ}

def MaskFit (k δ q a b c e r d x y : ℕ) :=
  k=a+b+c+e+r ∧ δ ≤ 1 ∧ 0 < d*q ∧ 2 ≤ d ∧ d ≤ 4 ∧
  2*a+δ ≤ d*q ∧ 2*b+δ ≤ d*q ∧ 2*c+δ ≤ d*q ∧ 2*e+δ ≤ d*q ∧
  (2*r+δ ≤ d*r+x ∨ r=0) ∧ Three.Range d (q-r) x ∧ Three.Range d (q-r) y ∧
  (d=4 → y=0 ∨ 2 ≤ x)

instance (k δ q a b c e r d x y : ℕ) : Decidable (MaskFit k δ q a b c e r d x y) := by
  unfold MaskFit; infer_instance

theorem Span.mask (d x y : ℕ) (g : Pattern.Hit q a b c e r)
    (w : MaskFit k δ q a b c e r d x y) :
    Span k δ (4*(d*q)+d*r+x) (4*(d*q)+d*r+y) := by
  intro m lo hi ih
  obtain ⟨eq,hδ,l,ad,bd,ha,hb,hc,he,hr,hx,hy,h4⟩ := w
  let s := m-4*(d*q)-d*r
  have rg : Three.Range d (q-r) s := by
    unfold Three.Range at *
    omega
  have t := Pattern.useHit g ad bd rg
  have f := ih.last3 (s:=d*r+s) (k:=r) hδ (by omega) (by omega)
  have z := R5.last5 t (ih.cut hδ (by omega) ha) (ih.cut hδ (by omega) hb)
    (ih.cut hδ (by omega) hc) (ih.cut hδ (by omega) he) f
  exact conclude z hδ (by omega) (by dsimp; omega) (by dsimp; omega)

end Frames.Embedding
