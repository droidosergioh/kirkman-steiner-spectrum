import Frames.Slots
import Frames.Rows
import Frames.Allocate

namespace Frames.Embedding
open Inputs
variable {a b d e f g : Cell} {q r s : ℕ}

theorem R6.clean (h : R6 a b d e f g) :
    R6 (a.1,0) (b.1,0) (d.1,0) (e.1,0) (f.1,0) (g.1,0) := by
  unfold R6 at *
  apply h.blank.move (Equiv.refl _) (fun _ => rfl)
  intro i; fin_cases i <;> rfl

theorem R6.focus (h : R6 a b d e f g) (k : ℕ) (l : k ≤ g.1) :
    R6 (a.1,0) (b.1,0) (d.1,0) (e.1,0) (f.1,0) (g.1,k) := by
  unfold R6 at *
  apply h.only
  · intro i
    fin_cases i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left 6 l
  · have nz (i : Fin 6) : 0 < (![0,0,0,0,0,6*k] : Fin 6 → ℕ) i → i=5 := by
      fin_cases i <;> simp
    exact fun i j l r => (nz i l).trans (nz j r).symm

theorem R5.focus (h : R5 a b d e f) (k : ℕ) (l : k ≤ f.1) :
    R5 (a.1,0) (b.1,0) (d.1,0) (e.1,0) (f.1,k) := by
  unfold R5 R6 at *
  apply h.only
  · intro i
    fin_cases i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left 6 l
    · exact Nat.zero_le _
  · have nz (i : Fin 6) : 0 < (![0,0,0,0,6*k,0] : Fin 6 → ℕ) i → i=4 := by
      fin_cases i <;> simp
    exact fun i j l r => (nz i l).trans (nz j r).symm

namespace Pure

def bits (p : Cell) := p.1 ≤ 1 ∧ p.2 = 0

theorem both {a b : Cell} (x : bits a) (y : bits b) :
    R6 (1,0) (1,0) (1,0) (1,0) a b := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  change i ≤ 1 ∧ u = 0 at x
  change j ≤ 1 ∧ v = 0 at y
  obtain ⟨hi,rfl⟩ := x
  obtain ⟨hj,rfl⟩ := y
  interval_cases i <;> interval_cases j
  · exact u1n4.only (by decide) (by decide)
  · have x := u1n5.move (u:=![1,1,1,1,0,1]) (m:=![6,6,6,6,0,6])
      (Equiv.swap (4 : Fin 6) 5) (by decide) (by decide)
    exact x.only (by decide) (by decide)
  · exact u1n5.only (by decide) (by decide)
  · exact u1n6.only (by decide) (by decide)

theorem split (h : Has q 6) (l : r ≤ q) (u : s ≤ q) :
    R6 (q,0) (q,0) (q,0) (q,0) (r,0) (s,0) := by
  have B {i : ℕ} (b : i ≤ q) : Allocate bits q (i,0) :=
    Allocate.interval q 0 1 (fun _ _ h => ⟨h,rfl⟩) (by simp) (by omega)
  obtain ⟨x,hx,xe⟩ := B l
  obtain ⟨y,hy,ye⟩ := B u
  let C := plain q 1 0
  have a := h.six C C C C x y (fun _ _ _ _ i j => both (hx i) (hy j))
  simpa only [C,plain_sum,zero_mul,one_mul,xe,ye] using a

def small (p : Cell) := p.1 ≤ 2 ∧ p.2=0

theorem one {a : Cell} (h : small a) :
    R6 (1,0) (1,0) (1,0) (1,0) (1,0) a := by
  obtain ⟨i,u⟩ := a
  change i ≤ 2 ∧ u = 0 at h
  obtain ⟨hi,rfl⟩ := h
  interval_cases i
  · exact u1n5.only (by decide) (by decide)
  · exact u1n6.only (by decide) (by decide)
  · exact sat

theorem six (h : Has q 6) (l : s ≤ 2*q) :
    R6 (q,0) (q,0) (q,0) (q,0) (q,0) (s,0) := by
  obtain ⟨x,hx,xe⟩ := Allocate.interval q 0 2 (P:=small)
    (fun _ _ h => ⟨h,rfl⟩) (by simp) l
  let C := plain q 1 0
  have a := h.six C C C C C x (fun _ _ _ _ _ i => one (hx i))
  simpa only [C,plain_sum,zero_mul,one_mul,xe] using a

end Pure
end Frames.Embedding
