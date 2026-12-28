import Frames.Columns
import Frames.JoinParts
import Frames.Separation
import Frames.Scale

/-! Six slots, with private point and mark counts both given in units
of six. The last slot can be empty, as can any other slot. -/
namespace Frames.Embedding
open Weights Fintype
abbrev Cell := ℕ × ℕ
abbrev Col (q : ℕ) := Fin q → Cell
def sumC {q : ℕ} (a : Col q) : Cell := (∑ i, (a i).1,∑ i, (a i).2)
def R6 (a b c d e f : Cell) :=
  Ready ![a.1,b.1,c.1,d.1,e.1,f.1] ![6*a.2,6*b.2,6*c.2,6*d.2,6*e.2,6*f.2]
abbrev R5 (a b c d e : Cell) := R6 a b c d e (0,0)

variable {q k : ℕ} {D : Array6 q}

theorem Good.reaches (h : Good D k) (lo : 2 ≤ k) (i : Fin 6)
    (hi : i.val < k) (x : Fin q) : ∃ t, D t i = x := by
  obtain ⟨j,ne,hj⟩ : ∃ j : Fin 6, i ≠ j ∧ j.val < k := by
    by_cases h : i = 0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,h,by omega⟩
  obtain ⟨z,e⟩ := (h i j ne hi hj).2 (x,x)
  exact ⟨z,congrArg Prod.fst e⟩

theorem spread {w a : Fin 6 → Fin q → ℕ} (ok : Good D k) (lo : 2 ≤ k)
    (cut : ∀ i : Fin 6, k ≤ i.val → ∀ x, w i x = 0 ∧ a i x = 0)
    (ht : ∀ z, Ready (row w (D z)) (row a (D z))) :
    Ready (tot w) (tot a) := by
  refine assemble (ok.orth ?_) ?_ ht
  · intro i hi
    exact Finset.sum_eq_zero (fun x _ => (cut i hi x).1)
  · intro i x
    by_cases hi : i.val < k
    · obtain ⟨z,e⟩ := ok.reaches lo i hi x
      obtain ⟨p⟩ := ht z
      rw [← e]
      exact p.limit i
    rw [(cut i (by omega) x).2]
    omega

theorem spread6 {a b c d e f : Col q} (ok : Good D k) (lo : 5 ≤ k)
    (off : k = 5 → f = fun _ => (0,0))
    (rs : ∀ z, R6 (a (D z 0)) (b (D z 1)) (c (D z 2)) (d (D z 3))
      (e (D z 4)) (f (D z 5))) :
    R6 (sumC a) (sumC b) (sumC c) (sumC d) (sumC e) (sumC f) := by
  let L : Fin 6 → Col q := ![a,b,c,d,e,f]
  let w (i : Fin 6) (x : Fin q) := (L i x).1
  let t (i : Fin 6) (x : Fin q) := 6*(L i x).2
  have cut : ∀ i : Fin 6, k ≤ i.val → ∀ x, w i x = 0 ∧ t i x = 0 := by
    intro i hi x
    have e : i = 5 := by omega
    subst i
    change (f x).1 = 0 ∧ 6*(f x).2 = 0
    rw [off (by omega)]
    exact ⟨rfl,rfl⟩
  have h : Ready (tot w) (tot t) := by
    refine spread ok (by omega) cut (fun z => ?_)
    apply (rs z).move (Equiv.refl _) <;> intro i <;> fin_cases i <;> rfl
  apply h.move (Equiv.refl _)
  · intro i; fin_cases i <;> rfl
  · intro i
    change _ = ∑ x, 6*(L i x).2
    rw [← Finset.mul_sum]
    fin_cases i <;> rfl

theorem sumCzero : sumC (q:=q) (fun _ => (0,0)) = (0,0) := by simp [sumC]

theorem spread5 {a b c d e : Col q} (ok : Good D 5)
    (rs : ∀ z, R5 (a (D z 0)) (b (D z 1)) (c (D z 2)) (d (D z 3)) (e (D z 4))) :
    R5 (sumC a) (sumC b) (sumC c) (sumC d) (sumC e) := by
  have h := spread6 (f:=fun _ => (0,0)) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e)
    ok (by decide) (fun _ => rfl) rs
  rw [sumCzero] at h
  exact h

theorem Has.five (h : Has q 5) (a b c d e : Col q)
    (rs : ∀ i j k l p, R5 (a i) (b j) (c k) (d l) (e p)) :
    R5 (sumC a) (sumC b) (sumC c) (sumC d) (sumC e) := by
  obtain ⟨D,h⟩ := h
  exact spread5 h (fun _ => rs _ _ _ _ _)

theorem Has.six (h : Has q 6) (a b c d e f : Col q)
    (rs : ∀ i j k l p r, R6 (a i) (b j) (c k) (d l) (e p) (f r)) :
    R6 (sumC a) (sumC b) (sumC c) (sumC d) (sumC e) (sumC f) := by
  obtain ⟨D,h⟩ := h
  exact spread6 h (by decide) (by simp) (fun _ => rs _ _ _ _ _ _)

end Frames.Embedding
