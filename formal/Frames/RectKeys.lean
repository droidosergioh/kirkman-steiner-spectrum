import Frames.Incidence

/-! Supplemental keys. Each rectangle represents pairs in a product
of intervals that the design does not have to cover. We prove that a
positive key contributed by a rectangle is in that rectangle. -/
namespace Frames.Packed

structure Rect where
  x : ℕ
  height : ℕ
  y : ℕ
  width : ℕ

def InRect (p : Rect) (x y : ℕ) :=
  p.x ≤ x ∧ x < p.x+p.height ∧ p.y ≤ y ∧ y < p.y+p.width

def Safe (v : ℕ) (p : Rect) := p.x+p.height ≤ v ∧ p.y+p.width ≤ v
instance (v : ℕ) (p : Rect) : Decidable (Safe v p) := by unfold Safe; infer_instance

def Outside (L : List Rect) (x y : ℕ) := ∀ p ∈ L, ¬InRect p x y

def line (v x y n : ℕ) := key n v (ones n*x) (ones n*y+descending (n-1))
def rows (v x y n t : ℕ) : ℕ → ℕ
  | 0 => t
  | a+1 => pre n (line v (x+a) y n) (rows v x y n t a)
def pads (v t : ℕ) : List Rect → ℕ
  | [] => t
  | p :: L => rows v p.x p.y p.width (pads v t L) p.height
def diagN (v k : ℕ) := pre k (key k v (descending (k-1)) (descending (k-1))) 0

variable {v n x y a t i j k : ℕ}

theorem less (sm : v*v < base) : v < base := by
  by_cases z : v=0
  · rw [z];exact pos
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left v (by omega)) sm

theorem inLine (sm : v*v < base) (lo : x < v) (up : y+n ≤ v) (hi : i < n)
    (hy : k < v) (e : digit (line v x y n) i = 1+(j*v+k)) :
    x=j ∧ y ≤ k ∧ k < y+n := by
  have b := less sm
  have hx : bnd n v (ones n*x) := by
    intro l hl
    rwa [repeat_digit hl (lo.trans b)]
  have out (l : ℕ) (h : l < n) :
      digit (ones n*y+descending (n-1)) l = y + (n-1-l) := by
    rw [digit_affine,digit_ones,ite_eq_left h,one_mul,digit_desc (by omega)]
    intro r hr
    rw [digit_ones,ite_eq_left (show r<n by omega),one_mul,digit_desc (by omega)]
    omega
  have hd : bnd n v (ones n*y+descending (n-1)) := by
    intro l hl
    rw [out l hl]
    omega
  obtain ⟨p,q⟩ := key_eq hi sm hx hd hy e
  rw [repeat_digit hi (lo.trans b)] at p
  rw [out i hi] at q
  exact ⟨p,by omega,by omega⟩

theorem inRows (sm : v*v < base) (lo : x+a ≤ v) (up : y+n ≤ v)
    (hy : k < v) (e : digit (rows v x y n t a) i = 1+(j*v+k)) :
    (∃ l, digit t l = 1+(j*v+k)) ∨ InRect ⟨x,a,y,n⟩ j k := by
  induction a generalizing i with
  | zero => exact .inl ⟨i,e⟩
  | succ a ih =>
    rw [rows] at e
    by_cases h : i<n
    · rw [pre_low _ _ h] at e
      obtain ⟨p,q⟩ := inLine sm (by omega) up h hy e
      exact .inr ⟨show x≤j by omega,show j<x+(a+1) by omega,q⟩
    rw [pre_high _ _ (by omega)] at e
    rcases ih (by omega) e with u|⟨p,q,s⟩
    · exact .inl u
    · exact .inr ⟨p,lt_of_lt_of_le q (Nat.le_succ _),s⟩

theorem outside (sm : v*v < base) (L : List Rect) (ok : ∀ p ∈ L, Safe v p)
    (hy : k < v) (out : Outside L j k)
    (e : digit (pads v t L) i = 1+(j*v+k)) : ∃ l, digit t l = 1+(j*v+k) := by
  induction L generalizing i with
  | nil => exact ⟨i,e⟩
  | cons p L ih =>
    have hp := ok p List.mem_cons_self
    rcases inRows sm hp.1 hp.2 hy e with ⟨l,h⟩|h
    · exact ih (fun q h => ok q (List.mem_cons_of_mem _ h))
        (fun q h => out q (List.mem_cons_of_mem _ h)) h
    · exact (out p List.mem_cons_self h).elim

theorem onDiag (sm : v*v < base) (le : n ≤ v) (hy : k < v)
    (e : digit (diagN v n) i = 1+(j*v+k)) : j=k := by
  rw [diagN] at e
  by_cases h : i<n
  · rw [pre_low _ _ h] at e
    have d : bnd n v (descending (n-1)) := by
      intro r _
      rw [digit_desc (by have := less sm;omega)]
      omega
    obtain ⟨p,q⟩ := key_eq h sm d d hy e
    exact p.symm.trans q
  rw [pre_high _ _ (by omega),digit_zero] at e
  omega

end Frames.Packed
