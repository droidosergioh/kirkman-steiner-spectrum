import Frames.Words
import Frames.Small

/-! A table is read as four integer columns of equal length. Encoded
point-round and ordered point-point incidences are compared with full
ranges. Only nonzero digits are used as keys. -/
namespace Frames.Packed
open Table Fintype
variable {v n t x y i h r u : ℕ}

def strip (n v tail : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => tail
  | a :: L => pre n (key n v a.1 a.2) (strip n v tail L)

def bnd (n v a : ℕ) := ∀ j, j < n → digit a j < v

theorem origin (L : List (ℕ × ℕ)) (small : v*v < base) (hy : y < v)
    (bounds : ∀ a ∈ L, bnd n v a.1 ∧ bnd n v a.2)
    (e : digit (strip n v t L) i = 1+(x*v+y)) :
    (∃ j, digit t j = 1+(x*v+y)) ∨
      ∃ (j : Fin n) (a : ℕ × ℕ), a ∈ L ∧ digit a.1 j = x ∧ digit a.2 j = y := by
  induction L generalizing i with
  | nil => exact .inl ⟨i,e⟩
  | cons a L ih =>
    rw [strip] at e
    by_cases lt : i < n
    · rw [pre_low _ _ lt] at e
      obtain ⟨ha,hb⟩ := bounds a (List.mem_cons_self ..)
      exact .inr ⟨⟨i,lt⟩,a,List.mem_cons_self ..,key_eq lt small ha hb hy e⟩
    rw [pre_high _ _ (by omega)] at e
    rcases ih (fun b hb => bounds b (List.mem_cons_of_mem _ hb)) e with he|⟨j,b,hb,p⟩
    · exact .inl he
    · exact .inr ⟨j,b,List.mem_cons_of_mem _ hb,p⟩

def diag (v : ℕ) :=
  pre v (key v v (descending (v-1)) (descending (v-1))) 0

theorem diagonal (small : v*v < base) (hy : y < v)
    (e : digit (diag v) i = 1+(x*v+y)) : x = y := by
  rw [diag] at e
  by_cases lt : i < v
  · rw [pre_low _ _ lt] at e
    have d : bnd v v (descending (v-1)) := by
      intro j _
      have := Nat.le_mul_of_pos_left v (show 0<v by omega)
      rw [digit_desc (by omega)]
      omega
    obtain ⟨a,b⟩ := key_eq lt small d d hy e
    exact a.symm.trans b
  rw [pre_high _ _ (by omega),digit_zero] at e
  omega

def pcols (d : Data) :=
  [(d.r,d.a),(d.r,d.b),(d.r,d.c)]
def ecols (d : Data) :=
  [(d.a,d.b),(d.b,d.a),(d.a,d.c),(d.c,d.a),(d.b,d.c),(d.c,d.b)]

def rounds (n v : ℕ) (d : Data) := strip n v 0 (pcols d)
def edges (n v : ℕ) (d : Data) := strip n v (diag v) (ecols d)

def packOK (n v r u : ℕ) (d : Data) : Prop :=
  v*v < base ∧ v ≤ half ∧ r ≤ v ∧ u < v ∧
  fits n v d.a ∧ fits n v d.b ∧ fits n v d.c ∧ fits n r d.r ∧ closed n u d.a d.b d.c

instance (n v r u : ℕ) (d : Data) : Decidable (packOK n v r u d) := by
  unfold packOK; infer_instance

end Frames.Packed
