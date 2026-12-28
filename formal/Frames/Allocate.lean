import Frames.Spread

/-! Distributing integer weights among the cells of a column. -/
namespace Frames.Embedding
open Fintype
def Allocate (P : Cell → Prop) (q : ℕ) (u : Cell) :=
  ∃ a : Col q, (∀ i, P (a i)) ∧ sumC a = u
def plain (q d e : ℕ) : Col q := fun _ => (d,e)

variable {u v : Cell} {q r s n a b k t d : ℕ} {P Q : Cell → Prop}

theorem plain_sum (q d e : ℕ) : sumC (plain q d e) = (d*q,e*q) := by
  simp [sumC,plain,mul_comm]

namespace Allocate

theorem none (P : Cell → Prop) : Allocate P 0 (0,0) :=
  ⟨fun _ => (0,0),fun i => Fin.elim0 i,sumCzero⟩

theorem const (q : ℕ) (h : P (d,t)) : Allocate P q (d*q,t*q) :=
  ⟨plain q d t,fun _ => h,plain_sum ..⟩

theorem imp (h : Allocate P q u) (f : ∀ x, P x → Q x) : Allocate Q q u := by
  obtain ⟨c,l,e⟩ := h
  exact ⟨c,fun i => f _ (l i),e⟩

theorem add (h : Allocate P q u) (j : Allocate P r v) :
    Allocate P (q+r) (u.1+v.1,u.2+v.2) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,j,rfl⟩ := j
  let G := Sum.elim x y
  let e : Fin (q+r) ≃ Fin q ⊕ Fin r := finSumFinEquiv.symm
  refine ⟨G ∘ e,fun i => ?_,Prod.ext ?_ ?_⟩
  · change P (G (e i))
    cases e i with
    | inl l => exact h l
    | inr l => exact j l
  · exact (sum_equiv e (fun i => (G (e i)).1) (fun i => (G i).1) (fun _ => rfl)).trans
      (sum_sum_type (fun i => (G i).1))
  · exact (sum_equiv e (fun i => (G (e i)).2) (fun i => (G i).2) (fun _ => rfl)).trans
      (sum_sum_type (fun i => (G i).2))

theorem combine (h : Allocate P q (a,b)) (j : Allocate P r (s,t))
    (l : q+r=n) (x : a+s=d) (y : b+t=k) : Allocate P n (d,k) :=
  l ▸ x ▸ y ▸ h.add j

theorem range (q : ℕ) (a b : ℕ) (h : ∀ i, a ≤ i → i ≤ b → P (i,t))
    (l : a*q ≤ s) (r : s ≤ b*q) : Allocate P q (s,t*q) := by
  induction q generalizing s with
  | zero =>
    simp at r
    simp [r,none]
  | succ q ih =>
    rw [Nat.mul_succ] at l r ⊢
    let i := min b (s-a*q)
    have le : a ≤ b := by
      by_contra! e
      have := Nat.mul_le_mul_right q e.le
      omega
    have m : a*q ≤ b*q := Nat.mul_le_mul_right _ le
    have p : P (i,t) := h _ (by omega) (by omega)
    have left := ih (s:=s-i) (by omega) (by omega)
    have right : Allocate P 1 (i,t) := by simpa using const 1 p
    exact left.combine right rfl (by omega) rfl

theorem interval (q : ℕ) (a b : ℕ) (h : ∀ i, a ≤ i → i ≤ b → P (i,0))
    (l : a*q ≤ s) (r : s ≤ b*q) : Allocate P q (s,0) := by
  simpa using range q a b h l r

theorem jump (q : ℕ) (h : ∀ i, i ≤ 5 → i ≠ 1 → P (i,0))
    (l : s ≠ 1) (r : s ≤ 5*q) : Allocate P q (s,0) := by
  by_cases z : s = 0
  · simpa [z] using const q (h 0 (by decide) (by decide))
  let p := (s+4)/5
  have f := interval p 2 5 (P:=P) (s:=s) (fun _ _ y => h _ y (by omega))
    (by omega) (by omega)
  have g : Allocate P (q-p) (0,0) := by
    simpa using const (q-p) (h 0 (by decide) (by decide))
  exact f.combine g (by omega) rfl rfl

theorem flags (q d : ℕ) (h : ∀ i, i ≤ 1 → P (d,i))
    (l : k ≤ q) : Allocate P q (d*q,k) := by
  have a := const k (h 1 (by decide))
  have b := const (q-k) (h 0 (by decide))
  exact a.combine b (by omega) (by rw [← Nat.mul_add]; congr 1; omega) (by simp)

theorem weighted (q a b c : ℕ)
    (yes : ∀ i, a ≤ i → i ≤ b → P (i,1))
    (no : ∀ i, i ≤ c → P (i,0))
    (ab : a ≤ b) (l : k ≤ q) (lo : a*k ≤ s) (hi : s ≤ b*k+c*(q-k)) :
    Allocate P q (s,k) := by
  let i := min s (b*k)
  have := Nat.mul_le_mul_right k ab
  have x := range k a b yes (s:=i) (by omega) (by omega)
  have y := interval (q-k) 0 c (s:=s-i) (fun i _ h => no i h) (by simp) (by omega)
  exact x.combine y (by omega) (by omega) (by simp)

end Allocate
end Frames.Embedding
