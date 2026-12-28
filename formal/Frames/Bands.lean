import Frames.Incidence

/-! Testing closure when the set of marks is a union of intervals. -/
namespace Frames.Packed
open Table

abbrev Bands := List (ℕ × ℕ)
def tint (L : Bands) (x : ℕ) := ∃ p ∈ L, p.1 ≤ x ∧ x < p.2
def proper (L : Bands) : Prop := ∀ p ∈ L, p.1 ≤ p.2 ∧ p.2 ≤ half
instance (L : Bands) : Decidable (proper L) := by unfold proper; infer_instance

def ink (n x : ℕ) : Bands → ℕ
  | [] => 0
  | (a,b) :: L => (offset n a x ^^^ offset n b x) ||| ink n x L

def two (x y z : ℕ) :=
  ((x &&& y) ||| (x &&& z) ||| (y &&& z)) ^^^ (x &&& y &&& z)
def checkMarks (n : ℕ) (d : Data) (L : Bands) :=
  high n (two (ink n d.a L) (ink n d.b L) (ink n d.c L))
instance (n : ℕ) (d : Data) (L : Bands) : Decidable (checkMarks n d L) := by
  unfold checkMarks high; infer_instance

variable {n i x : ℕ} {L : Bands}

theorem ink_reads (h : i < n) (hx : high n x) (p : proper L) :
    (digit (ink n x L) i).testBit 18 = true ↔ tint L (digit x i) := by
  induction L with
  | nil => simp [ink,digit_zero,tint]
  | cons q L ih =>
    obtain ⟨a,b⟩ := q
    obtain ⟨le,small⟩ := p _ List.mem_cons_self
    have ha := test hx h (le.trans small)
    have hb := test hx h small
    have bit : (digit (offset n a x ^^^ offset n b x) i).testBit 18 = true ↔
        a ≤ digit x i ∧ digit x i < b := by
      change a ≤ b at le
      rw [digit_xor,Nat.testBit_xor,ha,hb]
      by_cases z : b ≤ digit x i
      · simp [z,le.trans z,Nat.not_lt_of_ge z]
      · simp [z,Nat.lt_of_not_ge z]
    have l : proper L := fun q hq => p _ (List.mem_cons_of_mem _ hq)
    rw [ink,digit_or,Nat.testBit_or,Bool.or_eq_true,bit,ih l]
    simp [tint]

theorem two_check (a b c : Bool)
    (test : ((a && b || a && c || b && c) ^^ (a && b && c)) = false) :
    a.toNat+b.toNat+c.toNat ≠ 2 := by
  revert test a b c
  decide

theorem band_closed {v : ℕ} {d : Data} (hi : i < n) (p : proper L)
    (ha : high n d.a) (hb : high n d.b) (hc : high n d.c) (ok : checkMarks n d L)
    (a b c : Fin v) (x : a.val = digit d.a i) (y : b.val = digit d.b i)
    (z : c.val = digit d.c i) :
    MarkedTriple (fun w : Fin v => tint L w.val) (tri a b c) := by
  have E := high_clear ok hi
  simp only [two,digit_xor,digit_or,digit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and] at E
  let f (u) := (digit (ink n u L) i).testBit 18
  have A : tint L a.val ↔ f d.a := by rw [x];exact (ink_reads hi ha p).symm
  have B : tint L b.val ↔ f d.b := by rw [y];exact (ink_reads hi hb p).symm
  have C : tint L c.val ↔ f d.c := by rw [z];exact (ink_reads hi hc p).symm
  have num : (f d.a).toNat + (f d.b).toNat + (f d.c).toNat ≠ 2 := two_check _ _ _ E
  intro j k l ne h1 h2
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [tri,A,B,C] at ne h1 h2 ⊢ <;>
    revert h1 h2 <;> revert num <;>
    cases f d.a <;> cases f d.b <;> cases f d.c <;> decide

end Frames.Packed
