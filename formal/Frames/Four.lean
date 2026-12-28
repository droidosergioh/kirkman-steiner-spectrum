import Frames.Allocate
import Frames.Rows

/-! Four columns of constant weight, followed by a variable column. -/
namespace Frames.Embedding.Four
open Inputs
variable {q d r s j : ℕ}

abbrev Core (d : ℕ) (p : Cell) :=
  R5 (d,1) (d,1) (d,1) (d,1) p
abbrev Form (q d s r : ℕ) :=
  R5 (d*q,q) (d*q,q) (d*q,q) (d*q,q) (s,r)

theorem lift (h : Has q 5) (g : Allocate (Core d) q (s,r)) : Form q d s r := by
  obtain ⟨x,hx,xe⟩ := g
  let C := plain q d 1
  have a := h.five C C C C x (fun _ _ _ _ i => hx i)
  simpa only [C,plain_sum,one_mul,xe] using a

theorem twoYes (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 3) : Core 2 (i,1) := by
  interval_cases i
  · exact u2n5
  · exact b4d2e3m

theorem twoNo (i : ℕ) (hi : i ≤ 3) : Core 2 (i,0) := by
  interval_cases i
  · exact u2n4
  · exact b4d2e1
  · exact b4d2e2
  · exact b4d2e3

theorem two (h : Has q 5) (l : r ≤ q) (lo : 2*r ≤ s) (hi : s ≤ 3*q) :
    Form q 2 s r :=
  lift h (Allocate.weighted q 2 3 3 twoYes twoNo (by decide) l lo (by omega))

theorem threeYes (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 4) : Core 3 (i,1) := by
  interval_cases i
  · exact b4d3e2m
  · exact u3n5
  · exact b4d3e4m

theorem threeNo (i : ℕ) (hi : i ≤ 4) : Core 3 (i,0) := by
  interval_cases i
  · exact u3n4
  · exact b4d3e1
  · exact b4d3e2
  · exact b4d3e3
  · exact b4d3e4

theorem three (h : Has q 5) (l : r ≤ q) (lo : 2*r ≤ s) (hi : s ≤ 4*q) :
    Form q 3 s r :=
  lift h (Allocate.weighted q 2 4 4 threeYes threeNo (by decide) l lo (by omega))

theorem fourYes (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 4) : Core 4 (i,1) := by
  interval_cases i
  · exact b4d4e2m
  · exact b4d4e3m
  · exact u4n5

theorem fourNo (i : ℕ) (hi : i ≤ 5) (ne : i ≠ 1) : Core 4 (i,0) := by
  interval_cases i
  · exact u4n4
  · contradiction
  · exact b4d4e2
  · exact b4d4e3
  · exact b4d4e4
  · exact b4d4e5

theorem four (h : Has q 5) (l : r ≤ q) (lo : 2*r ≤ s) (hi : s+r ≤ 5*q)
    (exc : r=0 → s≠1) : Form q 4 s r := by
  by_cases z : r = 0
  · subst r
    exact lift h (Allocate.jump q fourNo (exc rfl) (by omega))
  let p := if s=4*r+1 then 4*r-1 else min s (4*r)
  have f := Allocate.range r 2 4 fourYes (s:=p) (by unfold p; split <;> omega)
    (by unfold p; split <;> omega)
  have g := Allocate.jump (q-r) fourNo (s:=s-p) (by unfold p; split <;> omega)
    (by unfold p; split <;> omega)
  exact lift h (f.combine g (by omega) (by unfold p; split <;> omega) (by simp))

theorem fiveNo (i : ℕ) (lo : 4 ≤ i) (hi : i ≤ 5) : Core 5 (i,0) := by
  interval_cases i
  · exact b4d5e4
  · exact b4d5e5

theorem five (h : Has q 5) (l : r+j ≤ q) (lo : 5*r+4*j ≤ s) (hi : s ≤ 5*r+5*j) :
    Form q 5 s r := by
  have a := Allocate.const r (show Core 5 (5,1) from u5n5)
  have b := Allocate.interval j 4 5 fiveNo (s:=s-5*r) (by omega) (by omega)
  have c := Allocate.const (q-(r+j)) (show Core 5 (0,0) from u5n4)
  have v : Allocate (Core 5) (r+j) (s,r) := a.combine b rfl (by omega) (by simp)
  exact lift h (v.combine c (by omega) (by simp) (by simp))

end Frames.Embedding.Four
