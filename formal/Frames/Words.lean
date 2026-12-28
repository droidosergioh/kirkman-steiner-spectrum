import Frames.Trace

namespace Frames.Packed

def high (n x : ℕ) : Prop := x &&& (ones n * half) = 0
def offset (n t x : ℕ) := ones n * (half-t) + x
def fits (n t x : ℕ) : Prop := high n x ∧ high n (offset n t x)
def one (a b c : ℕ) :=
  (a ||| b ||| c) ^^^ ((a &&& b) ||| (a &&& c) ||| (b &&& c))
def closed (n u x y z : ℕ) :=
  high n (one (offset n u x) (offset n u y) (offset n u z))

instance (n t x : ℕ) : Decidable (fits n t x) := by unfold fits high; infer_instance
instance (n u a b c : ℕ) : Decidable (closed n u a b c) := by unfold closed high;infer_instance

variable {n x y z t u v i : ℕ}
theorem repeat_digit (hi : i < n) (small : x < base) :
    digit (ones n * x) i = x := by
  rw [digit_mul,digit_ones,ite_eq_left hi,one_mul]
  intro j hj
  rw [digit_ones,ite_eq_left (show j < n by omega),one_mul]
  exact small

theorem high_clear (h : high n x) (hi : i < n) : (digit x i).testBit 18 = false := by
  have e := congrArg (fun y => (digit y i).testBit 18) h
  rw [digit_and,repeat_digit hi (by decide : half < base),Nat.testBit_and,
    show half.testBit 18 = true by decide,Bool.and_true,digit_zero] at e
  exact e

theorem small_digit (h : high n x) (hi : i < n) : digit x i < half := by
  by_contra ht
  have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (n:=digit x i) (i:=18) (Nat.le_of_not_gt ht) (bound x i)
  rw [high_clear h hi] at e
  contradiction

theorem digit_offset (h : high n x) (hi : i < n) (t : ℕ) :
    digit (offset n t x) i = (half-t) + digit x i := by
  rw [offset,digit_affine,digit_ones,ite_eq_left hi,one_mul]
  intro j hj
  have k : j < n := by omega
  have e := small_digit h k
  rw [digit_ones,ite_eq_left k,one_mul]
  unfold half base at *
  omega

theorem value_lt (h : fits n t x) (hi : i < n) (ht : t ≤ half) : digit x i < t := by
  have e := small_digit h.2 hi
  rw [digit_offset h.1 hi] at e
  omega

theorem test (h : high n x) (hi : i < n) (ht : t ≤ half) :
    (digit (offset n t x) i).testBit 18 = decide (t ≤ digit x i) := by
  by_cases e : t ≤ digit x i
  · rw [decide_eq_true e]
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt _ (bound _ _)
    rw [digit_offset h hi]
    change half ≤ _
    omega
  · rw [decide_eq_false e]
    apply Nat.testBit_lt_two_pow
    rw [digit_offset h hi]
    change _ < half
    omega

theorem mark_count (hi : i < n) (hu : u ≤ half) (hx : high n x) (hy : high n y)
    (hz : high n z) (hc : closed n u x y z) :
    (decide (digit x i < u)).toNat + (decide (digit y i < u)).toNat +
      (decide (digit z i < u)).toNat ≠ 2 := by
  have hh := high_clear hc hi
  simp only [one,digit_xor,digit_or,digit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
    test hx hi hu,test hy hi hu,test hz hi hu] at hh
  by_cases a : digit x i < u <;> by_cases b : digit y i < u <;>
    by_cases c : digit z i < u <;> simp [← Nat.not_lt,a,b,c] at hh ⊢

/-- Concatenation after a fixed prefix, and the encoding of an incidence. -/
def pre (n x y : ℕ) := x % place n ||| (y <<< (w*n))
def key (n v a b : ℕ) := ones n * 1 + (a*v+b)

theorem pre_low (x y : ℕ) (h : i < n) : digit (pre n x y) i = digit x i := by
  rw [pre,digit_or,digit_left,ite_eq_right (by omega),Nat.or_zero,at_div,at_div,place_eq]
  have e : base^n = base^i * base^(n-i) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [e,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

theorem pre_high (x y : ℕ) (h : n ≤ i) : digit (pre n x y) i = digit y (i-n) := by
  have hv : x % place n < base^i := by
    rw [place_eq]
    exact lt_of_lt_of_le (Nat.mod_lt _ (pow_pos pos _)) (Nat.pow_le_pow_right pos h)
  rw [pre,digit_or,digit_left,ite_eq_left h,at_div,Nat.div_eq_of_lt hv,Nat.zero_mod,Nat.zero_or]

theorem key_read (h : i < n) (hv : v*v < base)
    (ha : ∀ j, j < n → digit x j < v) (hb : ∀ j, j < n → digit y j < v) :
    digit (key n v x y) i = 1 + (digit x i*v+digit y i) := by
  have lt (j : ℕ) (hj : j ≤ i) : digit x j*v+digit y j < v*v := by
    have e := Nat.mul_le_mul_right v (show digit x j+1 ≤ v from ha j (by omega))
    rw [Nat.add_mul,one_mul] at e
    have := hb j (by omega)
    omega
  have eq (j : ℕ) (hj : j ≤ i) :
      digit (x*v+y) j = digit x j*v+digit y j :=
    digit_affine _ (fun k hk => lt_trans (lt k (by omega)) hv)
  rw [key,digit_affine,digit_ones,ite_eq_left h,one_mul,eq i le_rfl]
  intro j hj
  rw [digit_ones,ite_eq_left (show j<n by omega),one_mul,eq j hj]
  have := lt j hj
  omega

theorem key_eq {x' y' : ℕ} (h : i < n) (hv : v*v < base)
    (ha : ∀ j, j < n → digit x j < v) (hb : ∀ j, j < n → digit y j < v)
    (hy : y' < v) (he : digit (key n v x y) i = 1 + (x'*v+y')) :
    digit x i = x' ∧ digit y i = y' := by
  rw [key_read h hv ha hb] at he
  have e := Nat.add_left_cancel he
  have hu : 0 < v := by omega
  have a := congrArg (· / v) e
  have b := congrArg (· % v) e
  simp only [mul_comm (digit x i) v,mul_comm x' v,Nat.mul_add_div hu,
    Nat.div_eq_of_lt (hb i h),Nat.div_eq_of_lt hy,add_zero] at a
  simpa only [mul_comm (digit x i) v,mul_comm x' v,Nat.mul_add_mod,Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (hb i h)] using And.intro a b

end Frames.Packed
