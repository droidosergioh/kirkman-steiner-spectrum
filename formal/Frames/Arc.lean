import Frames.Incidence

/-! On an odd cyclic interval of length v, every unordered edge has
a representative (distance minus one, start) with distance at most
(v-1)/2. This halves the number of keys. We only have to certify that
the claimed representatives really encode their respective edges. -/
namespace Frames.Packed
open Table Fintype
variable {n v r u i a b x y k : ℕ}

def mask (n t : ℕ) := (t >>> (w-1)) &&& ones n

theorem mask_bound (n t j : ℕ) : digit (mask n t) j ≤ 1 := by
  rw [mask,digit_and]
  apply le_trans Nat.and_le_right
  rw [digit_ones]
  split <;> decide

def direction (n v a b : ℕ) :=
  let r := v / 2
  mask n ((ones n * (half+r) + a - b) ^^^ (ones n * half + a - b) ^^^
    (ones n * (half-r-1) + a - b))

def start (n v a b : ℕ) := choose (direction n v a b) b a
def stop (n v a b : ℕ) := choose (direction n v a b) a b
def wraps (n v a b : ℕ) :=
  mask n (ones n * half + start n v a b - stop n v a b)
def arrive (n v a b : ℕ) := wraps n v a b * v + stop n v a b
def dist (n v a b : ℕ) := arrive n v a b - (ones n * 1 + start n v a b)
def rep (n v a b : ℕ) := (dist n v a b, start n v a b)

def edgeOK (n v a b : ℕ) : Prop :=
  fits n v (dist n v a b) ∧
  arrive n v a b = dist n v a b * 1 + (ones n * 1 + start n v a b)

instance (n v a b : ℕ) : Decidable (edgeOK n v a b) := by
  unfold edgeOK;infer_instance

theorem pick {g : ℕ} (h : ∀ i, digit g i ≤ 1) (i a b : ℕ) :
    digit (choose g a b) i = if digit g i = 1 then digit b i else digit a i := by
  have prod : digit (g*(base-1)) i = digit g i * (base-1) := by
    refine digit_mul i ?_
    intro j _
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (h j)) (by decide)
  simp only [choose,digit_xor,digit_and,prod]
  have hi := h i
  rcases Nat.eq_zero_or_pos (digit g i) with e|e
  · simp [e]
  · have eq : digit g i = 1 := by omega
    rw [eq,one_mul,← digit_xor,low_and,digit_xor,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    simp

def EitherOrder (a b x y : ℕ) : Prop := a=x ∧ b=y ∨ a=y ∧ b=x

theorem orient (n v a b i : ℕ) :
    EitherOrder (digit a i) (digit b i)
      (digit (start n v a b) i) (digit (stop n v a b) i) := by
  have h : ∀ j, digit (direction n v a b) j ≤ 1 := mask_bound _ _
  rw [start,stop,pick h,pick h]
  split
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem limits (ha : bnd n v a) (hb : bnd n v b) :
    bnd n v (start n v a b) ∧ bnd n v (stop n v a b) := by
  have h : ∀ j, digit (direction n v a b) j ≤ 1 := mask_bound _ _
  constructor <;> intro i hi
  · rw [start,pick h];split
    · exact ha i hi
    · exact hb i hi
  · rw [stop,pick h];split
    · exact hb i hi
    · exact ha i hi

theorem distBound (hv : v ≤ half) (ok : edgeOK n v a b) :
    bnd n v (dist n v a b) := fun _ h => value_lt ok.1 h hv

theorem twoSmall {a b : ℕ} (ha : a ≤ half) (hb : b < half) : a+b < base := by
  unfold half base at *
  omega

theorem arrive_eq (hi : i < n) (hv : v ≤ half) (ha : bnd n v a) (hb : bnd n v b)
    (ok : edgeOK n v a b) :
    digit (wraps n v a b) i * v + digit (stop n v a b) i =
      digit (dist n v a b) i + (1 + digit (start n v a b) i) := by
  obtain ⟨hf,hs⟩ := limits ha hb
  have hd := distBound hv ok
  have hw (j) : digit (wraps n v a b) j ≤ 1 := mask_bound _ _ _
  have hx (j) (hj : j ≤ i) :
      digit (ones n * 1 + start n v a b) j = 1 + digit (start n v a b) j := by
    rw [digit_affine,digit_ones,ite_eq_left (show j<n by omega),one_mul]
    intro t ht
    rw [digit_ones,ite_eq_left (show t<n by omega),one_mul]
    exact twoSmall (by decide) (lt_of_lt_of_le (hf t (by omega)) hv)
  have e := congrArg (fun x => digit x i) ok.2
  dsimp only [arrive] at e
  rw [digit_affine,digit_affine,mul_one,hx i le_rfl] at e
  · exact e
  · intro j hj
    rw [mul_one,hx j hj,add_comm]
    exact twoSmall (by have := hf j (by omega);omega) (lt_of_lt_of_le (hd j (by omega)) hv)
  · intro j hj
    exact twoSmall ((Nat.mul_le_mul_right _ (hw j)).trans (by simpa using hv))
      (lt_of_lt_of_le (hs j (by omega)) hv)

def Arc (v x y k : ℕ) : Prop := x + k + 1 = y ∨ x + k + 1 = v + y

theorem decode (hi : i < n) (hv : v ≤ half) (ha : bnd n v a) (hb : bnd n v b)
    (ok : edgeOK n v a b) (hy : y < v) (arc : Arc v x y k)
    (d : digit (dist n v a b) i = k) (s : digit (start n v a b) i = x) :
    EitherOrder (digit a i) (digit b i) x y := by
  have eq := arrive_eq hi hv ha hb ok
  have hs := (limits ha hb).2 i hi
  have hw : digit (wraps n v a b) i ≤ 1 := mask_bound _ _ _
  have t : digit (stop n v a b) i = y := by
    rcases Nat.eq_zero_or_pos (digit (wraps n v a b) i) with h|h
    · rw [h,zero_mul] at eq
      unfold Arc at arc; omega
    · rw [show digit (wraps n v a b) i=1 by omega,one_mul] at eq
      unfold Arc at arc; omega
  rw [←s,←t]
  exact orient n v a b i

theorem arc_exists (odd : v = 2*r+1) (hx : x < v) (hy : y < v) (ne : x ≠ y) :
    ∃ k, k < r ∧ (Arc v x y k ∨ Arc v y x k) := by
  by_cases le : x < y
  · by_cases s : y ≤ x+r
    · exact ⟨y-x-1,by omega,.inl (.inl (by omega))⟩
    · exact ⟨v+x-y-1,by omega,.inr (.inr (by omega))⟩
  by_cases s : x ≤ y+r
  · exact ⟨x-y-1,by omega,.inr (.inl (by omega))⟩
  · exact ⟨v+y-x-1,by omega,.inl (.inr (by omega))⟩

end Frames.Packed
