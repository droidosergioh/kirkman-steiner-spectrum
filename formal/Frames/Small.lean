import Frames.Tabulation
import Frames.Rectangular

/-! Small Kirkman systems checked directly from natural-number columns.
The marked points are the initial interval of the indicated length. -/

namespace Frames.Small
open Fintype Table

def markTest (v u : ℕ) (d : Data) (i : ℕ) : Bool :=
  let f (z : ℕ) := (decide (word z v i < u)).toNat
  decide (f d.a + f d.b + f d.c ≠ 2)

def ok (v u r k : ℕ) (d : Data) : Prop :=
  every (markTest v u d) k = true ∧
  edge v d.r d.a k ||| edge v d.r d.b k ||| edge v d.r d.c k = (1 <<< (r*v)) - 1 ∧
  full v 1 1 (edge v d.a d.b k ||| edge v d.b d.a k ||| edge v d.a d.c k |||
    edge v d.c d.a k ||| edge v d.b d.c k ||| edge v d.c d.b k)

instance (v u r k : ℕ) (d : Data) : Decidable (ok v u r k d) := by
  unfold ok; infer_instance

variable {v u r k : ℕ}

def marked (u : ℕ) (x : Fin v) := x.val < u

theorem innerCount (h : u ≤ v) : Nat.card {x : Fin v // marked u x} = u := by
  let e : Fin u ≃ {x : Fin v // marked u x} := {
    toFun := fun i => ⟨i.castLE h,i.isLt⟩
    invFun := fun x => ⟨x.val.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,card_fin]

theorem test {a b c : Fin v}
    (h : (decide (a.val < u)).toNat + (decide (b.val < u)).toNat +
      (decide (c.val < u)).toNat ≠ 2) :
    MarkedTriple (marked u) (tri a b c) := by
  intro i j k ne hi hj
  fin_cases i <;> fin_cases j <;> simp [marked,tri] at ne hi hj
  all_goals
    fin_cases k <;> simp [marked,tri,hi,hj]
    by_contra ht
    simp [hi,hj,ht] at h

variable [NeZero v]
def letter (n : ℕ) [NeZero n] (c i : ℕ) : Fin n :=
  ⟨word c n i,Nat.mod_lt _ (NeZero.pos n)⟩

theorem hit {w a b : ℕ} [NeZero w] (x : Fin w) (y : Fin v)
    (h : (edge v a b k).testBit (x.val*v+y.val) = true) :
    ∃ i : Fin k, letter w a i.val = x ∧ letter v b i.val = y := by
  obtain ⟨i,hi,hj⟩ := edgeHit y.isLt h
  exact ⟨i,Fin.ext (by simp only [letter,word,hi,Nat.mod_eq_of_lt x.isLt]),Fin.ext hj⟩

theorem certify [NeZero r] {d : Data} (h : ok v u r k d) (hu : u < v)
    (size : k*3 = r*v) (rounds : r = (v-1)/2) (sz : r * (v/3) * 6 = v*v-v) :
    ExistsKTS v u := by
  let C := fun i : Fin k => letter r d.r i.val
  let P := fun i : Fin k => tri (letter v d.a i) (letter v d.b i) (letter v d.c i)
  have hc : ∀ i, MarkedTriple (marked u) (P i) := by
    intro i
    exact test (of_decide_eq_true (everyGet h.1 i))
  have points : ∀ (c : Fin r) (y : Fin v), ∃ i j, C i = c ∧ P i j = y := by
    intro c y
    have hh : (edge v d.r d.a k ||| edge v d.r d.b k ||| edge v d.r d.c k).testBit
        (c.val*v+y.val) = true := by
      rw [h.2.1,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (combine c.isLt y.isLt)
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with (a|b)|c'
    · obtain ⟨i,h1,h2⟩ := hit c y a
      exact ⟨i,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit c y b
      exact ⟨i,1,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit c y c'
      exact ⟨i,2,h1,h2⟩
  have pairs : ∀ x y, x ≠ y → ∃ i j l, P i j = x ∧ P i l = y := by
    intro x y ne
    have hh := off (by decide : 0 < 1) (by decide : 0 < 1) h.2.2
      (show x.val < v*1 by simp) (show y.val < v*1 by simp)
      (by simp only [Nat.div_one]; exact fun e => ne (Fin.ext e))
    simp only [Nat.mul_one,Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with ((((a|b)|c)|d)|e)|f
    · obtain ⟨i,h1,h2⟩ := hit x y a
      exact ⟨i,0,1,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit x y b
      exact ⟨i,1,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit x y c
      exact ⟨i,0,2,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit x y d
      exact ⟨i,2,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit x y e
      exact ⟨i,1,2,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := hit x y f
      exact ⟨i,2,1,h1,h2⟩
  have t := reshape C P (marked u)
    (by simpa only [card_fin] using size) (by simpa only [card_fin] using rounds)
    (by simpa only [card_fin] using sz) points pairs hc
    (by rw [innerCount hu.le,card_fin]; exact hu)
  rwa [innerCount hu.le,card_fin] at t

end Frames.Small
