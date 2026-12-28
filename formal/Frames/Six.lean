import Frames.Four

/-! Six-column profiles, including two truncations at once. -/
namespace Frames.Embedding.Six
open Inputs
variable {q d i j r s : ℕ}

abbrev Core (d : ℕ) (u v : Cell) :=
  R6 (d,1) (d,1) (d,1) (d,1) u v
abbrev Form (q d : ℕ) (u v : Cell) :=
  R6 (d*q,q) (d*q,q) (d*q,q) (d*q,q) u v

theorem lift {P Q : Cell → Prop} {u v : Cell} (h : Has q 6) (p : Allocate P q u)
    (w : Allocate Q q v) (f : ∀ a b, P a → Q b → Core d a b) : Form q d u v := by
  obtain ⟨x,hx,xe⟩ := p
  obtain ⟨y,hy,ye⟩ := w
  let C := plain q d 1
  have a := h.six C C C C x y (fun _ _ _ _ i j => f _ _ (hx i) (hy j))
  simpa only [C,plain_sum,one_mul,xe,ye] using a

theorem yes (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 3) : Core 2 (2,1) (i,1) := by
  interval_cases i
  · exact u2n6
  · exact b5d2e3m

theorem no (i : ℕ) (hi : i ≤ 3) : Core 2 (2,1) (i,0) := by
  interval_cases i
  · exact u2n5
  · exact b5d2e1
  · exact b5d2e2
  · exact b5d2e3

theorem right (h : Has q 6) (l : r ≤ q) (lo : 2*r ≤ s) (hi : s ≤ 3*q) :
    Form q 2 (2*q,q) (s,r) := by
  have p : Allocate (fun a => a=(2,1)) q (2*q,q) := by
    simpa using Allocate.const q (P:=fun a => a=(2,1)) (d:=2) (t:=1) rfl
  exact lift h p (Allocate.weighted q 2 3 3 yes no (by decide) l lo (by omega))
    (fun _ _ e g => e.symm ▸ g)

theorem low (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : Core 2 (2,0) (i,0) := by
  interval_cases i
  · exact b4d2e21
  · exact b4d2e22
  · exact b4d2e23

theorem left (h : Has q 6) (l : r ≤ q) (lo : q ≤ s) (hi : s ≤ 3*q) :
    Form q 2 (2*q,r) (s,0) := by
  have p := Allocate.flags q 2 (P:=fun a => a=(2,0) ∨ a=(2,1))
    (by intro i hi; interval_cases i <;> simp) l
  have w := Allocate.interval q 1 3 (P:=fun b => Core 2 (2,0) b ∧ Core 2 (2,1) b)
    (fun _ i j => ⟨low _ i j,no _ j⟩) (s:=s) (by omega) hi
  apply lift h p w
  rintro a b (rfl|rfl) h
  · exact h.1
  · exact h.2

def P (a : Cell) := a=(0,0) ∨ a=(3,0) ∨ a=(3,1)
def Q (a : Cell) := a=(0,0) ∨ a=(2,0)

theorem inter (h : Has q 6) (l : r+j ≤ q) (hi : i ≤ q) :
    Form q 3 (3*(r+j),r) (2*i,0) := by
  have a := Allocate.const r (show P (3,1) from .inr (.inr rfl))
  have b := Allocate.const j (show P (3,0) from .inr (.inl rfl))
  have u := Allocate.const (q-(r+j)) (show P (0,0) from .inl rfl)
  have x : Allocate P (r+j) (3*(r+j),r) :=
    a.combine b rfl (by omega) (by simp)
  have y : Allocate P q (3*(r+j),r) := x.combine u (by omega) (by simp) (by simp)
  have z : Allocate Q q (2*i,0) :=
    (Allocate.const i (show Q (2,0) from .inr rfl)).combine
      (Allocate.const (q-i) (show Q (0,0) from .inl rfl)) (by omega) (by simp) (by simp)
  apply lift h y z
  rintro a b (rfl|rfl|rfl) (rfl|rfl)
  · exact u3n4
  · have g := b4d3e2
    unfold Core R6
    exact g.move (Equiv.swap 4 5) (by decide) (by decide)
  · exact b4d3e3
  · exact b4d3e32
  · exact u3n5
  · exact b5d3e2

end Frames.Embedding.Six
