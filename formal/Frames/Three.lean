import Frames.Four

/-! Three constant columns. A fourth has constant weight and selected
cells marked. The last column is unmarked. -/
namespace Frames.Embedding.Three
open Inputs
variable {q d i r s : ℕ}

abbrev Core (d : ℕ) (p : Cell) :=
  R5 (d,1) (d,1) (d,1) (d,0) p
def Both (d : ℕ) (p : Cell) := Core d p ∧ Four.Core d p
abbrev Form (q d s r : ℕ) :=
  R5 (d*q,q) (d*q,q) (d*q,q) (d*q,r) (s,0)
def Allowed (d i : ℕ) :=
  (d=2 ∧ 1 ≤ i ∧ i ≤ 3) ∨ (d=3 ∧ i ≤ 4) ∨ (d=4 ∧ i ≤ 5 ∧ i ≠ 1)
instance (d i : ℕ) : Decidable (Allowed d i) := by unfold Allowed; infer_instance

theorem two (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : Both 2 (i,0) := by
  refine ⟨?_,Four.twoNo _ hi⟩
  interval_cases i
  · exact b3d2e21
  · exact b3d2e22
  · exact b3d2e23

theorem three (i : ℕ) (hi : i ≤ 4) : Both 3 (i,0) := by
  refine ⟨?_,Four.threeNo _ hi⟩
  interval_cases i
  · exact b3d3e3
  · exact b3d3e31
  · exact b3d3e32
  · exact b3d3e33
  · exact b3d3e34

theorem four (i : ℕ) (hi : i ≤ 5) (ne : i ≠ 1) : Both 4 (i,0) := by
  refine ⟨?_,Four.fourNo _ hi ne⟩
  interval_cases i
  · exact b3d4e4
  · contradiction
  · exact b3d4e42
  · exact b3d4e43
  · exact b3d4e44
  · exact b3d4e45

theorem row (h : Allowed d i) : Both d (i,0) := by
  rcases h with ⟨rfl,a,b⟩|⟨rfl,a⟩|⟨rfl,a,b⟩
  · exact two _ a b
  · exact three _ a
  · exact four _ a b

def Range (d q s : ℕ) :=
  (d=2 ∧ q ≤ s ∧ s ≤ 3*q) ∨ (d=3 ∧ s ≤ 4*q) ∨ (d=4 ∧ s ≤ 5*q ∧ s ≠ 1)
instance (d q s : ℕ) : Decidable (Range d q s) := by unfold Range; infer_instance

theorem column (h : Range d q s) :
    Allocate (fun p => Allowed d p.1 ∧ p.2=0) q (s,0) := by
  rcases h with ⟨rfl,a,b⟩|⟨rfl,a⟩|⟨rfl,a,b⟩
  · exact Allocate.interval q 1 3 (fun _ x y => ⟨.inl ⟨rfl,x,y⟩,rfl⟩) (by omega) b
  · exact Allocate.interval q 0 4 (fun _ _ y => ⟨.inr (.inl ⟨rfl,y⟩),rfl⟩) (by simp) a
  · exact Allocate.jump q (fun _ x y => ⟨.inr (.inr ⟨rfl,x,y⟩),rfl⟩) b a

theorem lift (h : Has q 5) (l : r ≤ q) (e : Range d q s) : Form q d s r := by
  obtain ⟨x,hx,xe⟩ := Allocate.flags q d (P:=fun p => p.1=d ∧ p.2≤1)
    (fun _ hi => ⟨rfl,hi⟩) l
  obtain ⟨y,hy,ye⟩ := column e
  let C := plain q d 1
  have t (i j : Fin q) : R5 (d,1) (d,1) (d,1) (x i) (y j) := by
    obtain ⟨h₁,h₂⟩ := hx i
    obtain ⟨h₃,h₄⟩ := hy j
    rw [show x i=(d,(x i).2) by rw [← h₁],show y j=((y j).1,0) by rw [← h₄]]
    rcases Nat.eq_zero_or_pos (x i).2 with e|e
    · rw [e]; exact (row h₃).1
    rw [show (x i).2=1 by omega];exact (row h₃).2
  have p := h.five C C C x y (fun _ _ _ i j => t i j)
  simpa only [C,plain_sum,one_mul,xe,ye] using p

end Frames.Embedding.Three
