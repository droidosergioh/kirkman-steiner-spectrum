import Frames.Conclusion

/-! A cyclic group of order 3n with subgroup {0,n,2n}. -/
namespace Frames.Cyclic

abbrev G (n : ℕ) := ZMod (3*n)

theorem reduce (n k : ℕ) :
    (↑(n*(k%3)) : G n) = ↑(n*k) := by
  calc
    _ = ↑(n*(k%3) + 3*n*(k/3)) := by
      rw [Nat.cast_add,Nat.cast_mul (3*n),ZMod.natCast_self,zero_mul,add_zero]
    _ = _ := by
      congr 1
      rw [mul_comm 3 n,mul_assoc n 3,← mul_add,Nat.mod_add_div]

def h (n : ℕ) : J →+ G n where
  toFun j := ↑(n*j.val)
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add,reduce n,mul_add,Nat.cast_add]

theorem decompose (n : ℕ) [NeZero n] (x : G n) :
    ∃ (i : Fin n) (j : J), x = ↑i.val + h n j := by
  refine ⟨⟨x.val%n,Nat.mod_lt _ (NeZero.pos n)⟩,↑(x.val/n),?_⟩
  change x = ↑(x.val%n) + ↑(n*(↑(x.val/n) : J).val)
  rw [ZMod.val_natCast,reduce,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

def seen (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => seen f k ||| (1 <<< f k)

theorem seenHit (f : ℕ → ℕ) (k u : ℕ) (hz : (seen f k).testBit u = true) :
    ∃ i : Fin k, f i.val = u := by
  induction k with
  | zero => simp [seen] at hz
  | succ k ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at hz
    rcases hz with hp|hq
    · obtain ⟨i,hi⟩ := ih hp
      exact ⟨i.castSucc,hi⟩
    · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at hq
      exact ⟨Fin.last k,of_decide_eq_true hq⟩

def covers (n v : ℕ) : Prop :=
  seen (fun k => n*k) 3 ||| v = (1 <<< (3*n)) - 1

instance (n v : ℕ) : Decidable (covers n v) := by unfold covers; infer_instance

theorem hit {n v : ℕ} [NeZero n] (e : covers n v) (x : G n)
    (hx : ¬ ∃ j, x = h n j) : v.testBit x.val = true := by
  have full : (seen (fun k => n*k) 3 ||| v).testBit x.val = true := by
    rw [e,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true x.val_lt
  rw [Nat.testBit_or,Bool.or_eq_true] at full
  rcases full with a|b
  · obtain ⟨i,hi⟩ := seenHit _ _ _ a
    apply (hx _).elim
    refine ⟨↑i.val,?_⟩
    change x = ↑(n*(↑i.val : J).val)
    rw [ZMod.val_natCast,reduce,hi,ZMod.natCast_zmod_val]
  · exact b

end Frames.Cyclic
