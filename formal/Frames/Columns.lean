import Frames.Incidence
import Frames.Grid
import Frames.Weights
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! A five-column array uses the first five columns. Its sixth
column can be arbitrary because it receives zero weight. -/
namespace Frames.Embedding
open Function Fintype
abbrev Array6 (q : ℕ) := Fin q × Fin q → Fin 6 → Fin q
def Good {q : ℕ} (d : Array6 q) (c : ℕ) :=
  ∀ i j : Fin 6, i ≠ j → i.val < c → j.val < c → Bijective (fun z => (d z i,d z j))
def Has (q c : ℕ) := ∃ d : Array6 q, Good d c

variable {q c : ℕ} {d : Array6 q}

theorem Has.left (a : Has q 6) : Has q 5 := by
  obtain ⟨d,h⟩ := a
  exact ⟨d,fun i j ne _ _ => h i j ne i.isLt j.isLt⟩

theorem Has.basic (h : 0 < q) (r : q=9 ∨ q%6=1 ∨ q%6=5) : Has q 6 := by
  let : NeZero q := ⟨h.ne'⟩
  let G := Grid.standard q r
  exact ⟨G.col,fun i j ne _ _ =>
    (bijective_iff_injective_and_card _).mpr ⟨G.separate i j ne,rfl⟩⟩

theorem Good.orth (h : Good d c) {w : Fin 6 → Fin q → ℕ}
    (cut : ∀ i : Fin 6, c ≤ i.val → Weights.tot w i = 0) : Weights.Orth w d := by
  intro i j ne pi pj
  exact h i j ne (lt_of_not_ge (pi ∘ cut i)) (lt_of_not_ge (pj ∘ cut j))

namespace Columns
open Packed

def table (p : 0 < q) (b : Fin 6 → ℕ) : Array6 q :=
  fun z i => ⟨digit (b i) (q*z.1.val+z.2.val) % q,Nat.mod_lt _ p⟩

variable {h : ℕ} {b : Fin 6 → ℕ}
def check (q c h : ℕ) (b : Fin 6 → ℕ) :=
  q*q < base ∧ q ≤ half ∧
  (∀ i : Fin 6, fits (q*q) q (b i)) ∧
  ∀ i j : Fin 6, i ≠ j → i.val<c → j.val<c →
    sort h (strip (q*q) q 0 [(b i,b j)]) = descending (q*q)

instance (q c h : ℕ) (b : Fin 6 → ℕ) : Decidable (check q c h b) := by
  unfold check; infer_instance

theorem run (p : 0 < q) (ok : check q c h b) : Good (table p b) c := by
  obtain ⟨lt,bd,f,e⟩ := ok
  have B (i : Fin 6) : bnd (q*q) q (b i) := fun _ h => value_lt (f i) h bd
  intro i j ne a u
  refine (bijective_iff_surjective_and_card _).mpr ⟨?_,rfl⟩
  rintro ⟨x,y⟩
  have hy : 1 + (x.val*q + y.val) ≤ q*q := by
    have d := Nat.mul_le_mul_right q x.isLt
    rw [Nat.succ_mul] at d
    omega
  obtain ⟨s,hs⟩ := covered (e i j ne a u) lt (by omega) hy
  rcases origin [(b i,b j)] lt y.isLt
      (by intro a ha; rw [List.mem_singleton] at ha; subst a; exact ⟨B i,B j⟩) hs with h|h
  · obtain ⟨l,hl⟩ := h
    rw [digit_zero] at hl
    omega
  obtain ⟨t,a,ha,e₁,e₂⟩ := h
  rw [List.mem_singleton] at ha
  subst a
  refine ⟨(⟨t.val/q,Nat.div_lt_of_lt_mul t.isLt⟩,⟨t.val%q,Nat.mod_lt _ p⟩),?_⟩
  apply Prod.ext <;> apply Fin.ext
  · change digit (b i) (q*(t.val/q)+t.val%q) % q = x.val
    rw [Nat.div_add_mod,show digit (b i) t.val = x.val from e₁,Nat.mod_eq_of_lt x.isLt]
  · change digit (b j) (q*(t.val/q)+t.val%q) % q = y.val
    rw [Nat.div_add_mod,show digit (b j) t.val = y.val from e₂,Nat.mod_eq_of_lt y.isLt]

end Columns
end Frames.Embedding
