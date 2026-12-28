import Frames.Incidence

/-! Sorting smaller slices lets the verifier work with a bounded amount
of temporary storage. A slice takes specified substrings of the original
key list. Neither disjointness nor exhaustion of the input substrings is
assumed. We test every positive output key in the required interval. -/
namespace Frames.Packed

def gather (x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,n) :: L => pre n (x >>> (w*a)) (gather x L)

theorem gathered (x : ℕ) (L : List (ℕ × ℕ)) : From (gather x L) x := by
  induction L with
  | nil =>
    intro j h
    rw [gather,digit_zero] at h; contradiction
  | cons p L ih =>
    obtain ⟨a,n⟩ := p
    intro i hi
    rw [gather] at hi ⊢
    by_cases h : i < n
    · rw [pre_low _ _ h] at hi ⊢
      exact From.down x a i hi
    · rw [pre_high _ _ (by omega)] at hi ⊢
      exact ih _ hi

/-- All keys strictly above a and at most b occur in x. -/
def Range (x a b : ℕ) := ∀ j, a < j → j ≤ b → ∃ i, digit x i = j

theorem Range.connect {x a b c : ℕ} (h : Range x a b) (g : Range x b c) :
    Range x a c := by
  intro j lo hi
  rcases le_or_gt j b with le|gt
  · exact h j lo le
  exact g j gt hi

theorem Range.one {x h b : ℕ} (correct : sort h x = descending b) (bound : b < base) :
    Range x 0 b := fun _ p q => covered correct bound p q

def interval (a b : ℕ) := descending b % place (b-a)

theorem Range.slice {x h a b : ℕ} {L : List (ℕ × ℕ)}
    (correct : sort h (gather x L) = interval a b) (bound : b < base) :
    Range x a b := by
  intro j lo hi
  have e : digit (sort h (gather x L)) (b-j) = j := by
    have eq := pre_low (descending b) 0 (n:=b-a) (i:=b-j) (by omega)
    simp only [pre,Nat.zero_shiftLeft,Nat.or_zero] at eq
    rw [correct,interval,eq,digit_desc bound]
    omega
  have tr : From (sort h (gather x L)) x :=
    (run_from _ _ _).then (gathered _ _)
  obtain ⟨i,hi⟩ := tr (b-j) (by omega)
  exact ⟨i,hi.trans e⟩

end Frames.Packed
