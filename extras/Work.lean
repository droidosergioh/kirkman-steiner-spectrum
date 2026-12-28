import Mathlib.Tactic.Ring

/-! Arithmetic companion to the construction-time argument.

A node has positive size m. Work on a constant-size branch, including a
zero-size child, can be charged at that node. The four alternatives of
'Large' encode the bounds for S, D3 or T3, T4, and E respectively. The
auxiliary shape covers the two truncated-grid recursions. This file
checks the numerical recurrence. It is not a cost semantics for Python.
-/
namespace ResolutionWork
set_option autoImplicit false

def squares (xs : List ℕ) := (xs.map (fun x => x*x)).sum

def Large (m : ℕ) (xs : List ℕ) : Prop :=
  1000 ≤ m ∧ xs.sum ≤ m+5 ∧
  ∃ q, (8*q ≤ m ∧ ∀ x ∈ xs, x ≤ 3*q+1) ∨
    (12*q ≤ m ∧ ∀ x ∈ xs, x ≤ 4*q) ∨
    (16*q ≤ m ∧ ∀ x ∈ xs, x ≤ 5*q) ∨
    (2*m+1 ≤ 15*q ∧ ∀ x ∈ xs, x+5*q ≤ m)

def Auxiliary (m : ℕ) (xs : List ℕ) : Prop :=
  xs.sum ≤ m ∧ ∀ x ∈ xs, 4*x ≤ m

variable {xs : List ℕ} {a b m C : ℕ}

theorem scale (p : ∀ x ∈ xs, a*x ≤ b) : a*squares xs ≤ b*xs.sum := by
  induction xs with
  | nil => simp [squares]
  | cons x ys ih =>
    have u := Nat.mul_le_mul_right x (p x (by simp))
    have v := ih (fun y hy => p y (by simp [hy]))
    simp only [squares, List.map_cons, List.sum_cons, Nat.mul_add] at v ⊢
    rw [← Nat.mul_assoc]
    exact Nat.add_le_add u v

theorem pieceBound (h : Large m xs) : ∀ x ∈ xs, 5*x ≤ 2*m := by
  obtain ⟨small,_,q,h⟩ := h
  intro x hx
  rcases h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> specialize r x hx <;> omega

theorem halves (h : Large m xs ∨ Auxiliary m xs) :
    2*squares xs ≤ m*m := by
  rcases h with r|⟨tot,small⟩
  · have u := (scale (pieceBound r)).trans (Nat.mul_le_mul_left _ r.2.1)
    have v : 2*(2*m*(m+5)) ≤ 5*(m*m) := by
      calc
        _ = m * (4*(m+5)) := by ring
        _ ≤ m * (5*m) := Nat.mul_le_mul_left m (by have z := r.1; omega)
        _ = _ := by ring
    omega
  · have u := (scale small).trans (Nat.mul_le_mul_left m tot)
    omega

theorem bounded {f : ℕ → ℕ} (p : ∀ x ∈ xs, f x ≤ C*(x*x)) :
    (xs.map f).sum ≤ C*squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x ys ih =>
    have v := ih (fun y hy => p y (by simp [hy]))
    simp only [squares, List.map_cons, List.sum_cons, Nat.mul_add] at v ⊢
    exact Nat.add_le_add (p x (by simp)) v

/-- Solve the recurrence for any cost majorant. At a leaf take xs = []. -/
theorem quadratic (f : ℕ → ℕ) (K : ℕ)
    (step : ∀ n, 0 < n → ∃ ys : List ℕ,
      (∀ y ∈ ys, 0 < y) ∧ (Large n ys ∨ Auxiliary n ys) ∧
      f n ≤ K*(n*n)+(ys.map f).sum)
    (n : ℕ) (p : 0 < n) :
    f n ≤ 2*K*(n*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨ys,pos,budget,top⟩ := step n p
    have lt : ∀ y ∈ ys, y<n := by
      intro y hy
      rcases budget with h|h
      · have u := pieceBound h y hy
        omega
      · have u := h.2 y hy
        omega
    have estimate := bounded (fun y hy => ih y (lt y hy) (pos y hy))
    have bound : 2*K*squares ys ≤ K*(n*n) := by
      rw [Nat.mul_comm 2 K,Nat.mul_assoc]
      exact Nat.mul_le_mul_left K (halves budget)
    rw [Nat.mul_assoc]
    omega

#print axioms quadratic
end ResolutionWork
