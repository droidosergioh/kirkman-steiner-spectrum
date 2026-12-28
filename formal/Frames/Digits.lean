import Frames.BlockSort

namespace Frames.Packed

theorem base_pow : base = 2 ^ w := by decide
theorem pos : 0 < base := by decide
theorem bound (u i : ℕ) : digit u i < base := Nat.mod_lt _ pos

theorem at_div (x i : ℕ) : digit x i = x / base ^ i % base := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,← base_pow]
@[simp] theorem zero_digit (x : ℕ) : digit x 0 = x % base := by simp [at_div]
@[simp] theorem digit_zero (i : ℕ) : digit 0 i = 0 := by simp [at_div]
theorem digit_succ (x i : ℕ) : digit x (i+1) = digit (x/base) i := by
  rw [at_div,at_div,Nat.div_div_eq_div_mul,pow_succ']

theorem low {a b : ℕ} (h : a < base) : (a + base*b)%base = a := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem drop {a : ℕ} (b : ℕ) (h : a < base) : (a + base*b)/base = b := by
  rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt h,zero_add]

theorem sprod (u v a : ℕ) :
    u*a+v = u%base*a + v%base + base*(u/base*a+v/base) := by
  calc
    _ = (u%base + base*(u/base))*a + (v%base+base*(v/base)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div]
    _ = _ := by ring

/-- Scalar multiplication followed by addition without carries. -/
theorem digit_affine {u v a : ℕ} (i : ℕ)
    (h : ∀ j, j ≤ i → digit u j * a + digit v j < base) :
    digit (u*a+v) i = digit u i * a + digit v i := by
  induction i generalizing u v with
  | zero =>
    have hh := h 0 le_rfl
    simp only [zero_digit] at hh ⊢
    rw [sprod]
    exact low hh
  | succ i ih =>
    have hh := h 0 (Nat.zero_le _)
    simp only [zero_digit] at hh
    rw [digit_succ,digit_succ u,digit_succ v,sprod u v a,drop _ hh]
    exact ih fun j hj => by simpa only [digit_succ] using h (j+1) (by omega)

theorem digit_mul {u a : ℕ} (i : ℕ)
    (h : ∀ j, j ≤ i → digit u j * a < base) :
    digit (u*a) i = digit u i * a := by
  simpa only [add_zero,digit_zero] using
    (digit_affine (u:=u) (v:=0) (a:=a) i (fun j hj => by simpa using h j hj))

theorem digit_and (u v i : ℕ) :
    digit (u &&& v) i = digit u i &&& digit v i := by
  simp only [digit,Nat.shiftRight_and_distrib,base_pow,Nat.and_mod_two_pow]
theorem digit_xor (u v i : ℕ) :
    digit (u ^^^ v) i = digit u i ^^^ digit v i := by
  simp only [digit,Nat.shiftRight_xor_distrib,base_pow,Nat.xor_mod_two_pow]
theorem digit_or (u v i : ℕ) :
    digit (u ||| v) i = digit u i ||| digit v i := by
  simp only [digit,Nat.shiftRight_or_distrib,base_pow,Nat.or_mod_two_pow]

theorem digit_right (u k i : ℕ) : digit (u >>> (w*k)) i = digit u (k+i) := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_add,pow_add]

theorem digit_left (u k i : ℕ) :
    digit (u <<< (w*k)) i = if k ≤ i then digit u (i-k) else 0 := by
  by_cases h : k ≤ i
  · rw [ite_eq_left h,← digit_right (u <<< (w*k)) k (i-k) |>.trans
      (congrArg (digit (u <<< (w*k))) (Nat.add_sub_of_le h)),Nat.shiftLeft_shiftRight]
  · rw [ite_eq_right h,Nat.shiftLeft_eq,pow_mul,← base_pow,at_div]
    have e : base^k = base^i * (base * base^(k-(i+1))) := by
      rw [← pow_succ',←pow_add]
      exact congrArg (base^·) (by omega)
    rw [e,←mul_assoc,mul_comm u,mul_assoc,Nat.mul_div_cancel_left _ (pow_pos pos _),
      ←mul_assoc,mul_comm u,mul_assoc,Nat.mul_mod_right]

theorem place_eq (n : ℕ) : place n = base^n := by
  rw [place,Nat.shiftLeft_eq,one_mul,pow_mul,← base_pow]

theorem ones_mul (n : ℕ) : ones n * (base-1) + 1 = place n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : place (n+1) = place n * base := by rw [place_eq,place_eq,pow_succ]
    have h' : place (n+1) - 1 = (1+base*ones n)*(base-1) := by
      rw [h,←ih]
      unfold base
      omega
    rw [ones,h',Nat.mul_div_cancel _ (by decide : 0 < base-1)]
    rw [h,←ih]
    unfold base
    omega

theorem ones_rec (n : ℕ) : ones (n+1) = 1+base*ones n := by
  have hh := ones_mul (n+1)
  have he : place (n+1) = place n * base := by rw [place_eq,place_eq,pow_succ]
  rw [he,← ones_mul n] at hh
  unfold base at *
  omega

theorem digit_ones (n i : ℕ) : digit (ones n) i = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [show ones 0 = 0 by decide]
  | succ n ih =>
    rw [ones_rec]
    cases i with
    | zero => rw [zero_digit,low (by decide : 1 < base),ite_eq_left (by omega)]
    | succ i => rw [digit_succ,drop _ (by decide : 1 < base),ih]; simp

theorem desc_mul (n : ℕ) : descending n * (base-1) + n = ones n * base := by
  induction n with
  | zero => decide
  | succ n ih =>
    have he : ones (n+1)*base - (n+1) = (n+1+base*descending n)*(base-1) := by
      rw [ones_rec]
      unfold base at *
      omega
    rw [descending,he,Nat.mul_div_cancel _ (by decide : 0<base-1),←he]
    apply Nat.sub_add_cancel
    have hh : 0 < ones (n+1)*base - (n+1) := by
      rw [he]
      exact Nat.mul_pos (by omega) (by decide)
    omega

theorem desc_rec (n : ℕ) : descending (n+1) = n+1+base*descending n := by
  have h := desc_mul (n+1)
  have e := desc_mul n
  rw [ones_rec] at h
  unfold base at *
  omega

theorem digit_desc {n : ℕ} (small : n < base) (i : ℕ) : digit (descending n) i = n-i := by
  induction n generalizing i with
  | zero => simp [show descending 0 = 0 by decide]
  | succ n ih =>
    rw [desc_rec]
    cases i with
    | zero => rw [zero_digit,low small,Nat.sub_zero]
    | succ i => rw [digit_succ,drop _ small,ih (by omega)];simp

end Frames.Packed
