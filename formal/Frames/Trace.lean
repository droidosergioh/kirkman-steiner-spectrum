import Frames.Digits
namespace Frames.Packed

/-- All nonzero entries can be traced to the argument on the right. -/
def From (a b : ℕ) : Prop := ∀ i, digit a i ≠ 0 → ∃ j, digit b j = digit a i

theorem From.id (a : ℕ) : From a a := fun i _ => ⟨i,rfl⟩

theorem From.then {a b c : ℕ} (u : From a b) (v : From b c) : From a c := by
  intro i hi
  obtain ⟨j,hj⟩ := u i hi
  obtain ⟨k,hk⟩ := v j (hj.symm ▸ hi)
  exact ⟨k,hk.trans hj⟩

theorem From.down (x k : ℕ) : From (x >>> (w*k)) x :=
  fun i _ => ⟨k+i,(digit_right x k i).symm⟩

theorem From.up (x k : ℕ) : From (x <<< (w*k)) x := by
  intro i hi
  rw [digit_left] at hi ⊢
  split at hi
  · exact ⟨i-k,by rw [ite_eq_left (by assumption)]⟩
  · contradiction

theorem low_and (u i : ℕ) : digit u i &&& (base-1) = digit u i := by
  rw [base_pow,Nat.and_two_pow_sub_one_eq_mod,←base_pow,Nat.mod_eq_of_lt (bound _ _)]

theorem select {g a b : ℕ} (h : ∀ i, digit g i ≤ 1) (i : ℕ) :
    digit (choose g a b) i = digit a i ∨ digit (choose g a b) i = digit b i := by
  have prod : digit (g*(base-1)) i = digit g i * (base-1) := by
    refine digit_mul i ?_
    intro j _
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (h j)) (by decide)
  simp only [choose,digit_xor,digit_and,prod]
  have hi := h i
  rcases Nat.eq_zero_or_pos (digit g i) with e|e
  · simp [e]
  · have eq : digit g i = 1 := by omega
    right
    rw [eq,one_mul,← digit_xor,low_and,digit_xor,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem From.selected {g a b c : ℕ} (h : ∀ i, digit g i ≤ 1)
    (u : From a c) (v : From b c) : From (choose g a b) c := by
  intro i hi
  rcases select (a:=a) (b:=b) h i with e|e
  · rw [e] at hi ⊢; exact u _ hi
  · rw [e] at hi ⊢; exact v _ hi

theorem step_from (n t d x : ℕ) : From (step n t d x) x := by
  unfold step
  dsimp only
  apply From.selected
  · intro j
    rw [digit_left]
    split
    · rw [digit_and]
      apply le_trans Nat.and_le_right
      rw [digit_ones];split <;> decide
    · decide
  · apply From.selected _ (From.id x) (From.down x d)
    intro j
    rw [digit_and]
    apply le_trans Nat.and_le_right
    rw [digit_ones];split <;> decide
  · exact From.up x d

theorem pass_from (n t h x : ℕ) : From (pass n t h x) x := by
  induction h generalizing x with
  | zero => exact From.id _
  | succ h ih =>
    rw [pass]
    exact (ih _).then (step_from _ _ _ _)

theorem run_from (n h x : ℕ) : From (run n h x) x := by
  induction h with
  | zero => exact From.id _
  | succ h ih =>
    rw [run]
    exact (pass_from _ _ _ _).then ih

theorem covered {h x n : ℕ} (ok : sort h x = descending n) (lt : n < base)
    {r : ℕ} (pr : 0 < r) (hr : r ≤ n) : ∃ i, digit x i = r := by
  have e : digit (sort h x) (n-r) = r := by rw [ok,digit_desc lt]; omega
  obtain ⟨i,hi⟩ := run_from (1 <<< h) h x (n-r) (show digit (sort h x) (n-r) ≠ 0 by omega)
  exact ⟨i,hi.trans e⟩

end Frames.Packed
