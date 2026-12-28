import Frames.Three

/-! A row is usable with any set of marked cells except exactly two.
When the last cell is marked it has the same weight as the first four. -/
namespace Frames.Embedding.Pattern
open Three Inputs
variable {d i x y z u v : ℕ}

abbrev Flex (d i x y z u v : ℕ) :=
  R5 (d,x) (d,y) (d,z) (d,u) (i,v)

theorem no5 (e : Allowed d i) (a : x ≤ 1) (b : y ≤ 1) (c : z ≤ 1)
    (f : u ≤ 1) (g : x+y+z+u ≠ 2) : Flex d i x y z u 0 := by
  obtain ⟨small,full⟩ := row e
  have l : 1 ≤ d := by unfold Allowed at e; omega
  unfold Three.Core R5 R6 at small
  unfold Four.Core R5 R6 at full
  unfold Flex R5 R6
  interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases u
  · exact full.only (by intro i; fin_cases i <;> exact Nat.zero_le _) (by dsimp only; decide)
  · exact full.only (by intro j; fin_cases j <;> simp; omega) (by dsimp only; decide)
  · exact full.only (by intro j; fin_cases j <;> simp; omega) (by dsimp only; decide)
  · exact (g rfl).elim
  · exact full.only (by intro j; fin_cases j <;> simp; omega) (by dsimp only; decide)
  · exact (g rfl).elim
  · exact (g rfl).elim
  · exact small.move (Equiv.swap 0 3)
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def]) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  · exact full.only (by intro j; fin_cases j <;> simp; omega) (by dsimp only; decide)
  · exact (g rfl).elim
  · exact (g rfl).elim
  · exact small.move (Equiv.swap 1 3)
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def]) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  · exact (g rfl).elim
  · exact small.move (Equiv.swap 2 3)
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def]) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  · exact small
  · exact full

theorem yes5 (e : 2 ≤ d) (h : d ≤ 4) (a : x ≤ 1) (b : y ≤ 1)
    (c : z ≤ 1) (f : u ≤ 1) (g : x+y+z+u+1 ≠ 2) : Flex d d x y z u 1 := by
  have p : Allowed d d := by unfold Allowed; omega
  unfold Flex R5 R6
  by_cases e0 : x = 0
  · subst x
    have r := no5 p (show 1≤1 by decide) b c f (by omega)
    unfold Flex R5 R6 at r
    exact r.move (Equiv.swap 0 4) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  by_cases e1 : y = 0
  · subst y
    have r := no5 p a (show 1≤1 by decide) c f (by omega)
    unfold Flex R5 R6 at r
    exact r.move (Equiv.swap 1 4) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  by_cases e2 : z = 0
  · subst z
    have r := no5 p a b (show 1≤1 by decide) f (by omega)
    unfold Flex R5 R6 at r
    exact r.move (Equiv.swap 2 4) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  by_cases e3 : u = 0
  · subst u
    have r := no5 p a b c (show 1≤1 by decide) (by omega)
    unfold Flex R5 R6 at r
    exact r.move (Equiv.swap 3 4) (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
      (by intro j; fin_cases j <;> simp +decide [Equiv.swap_apply_def])
  rw [show x=1 by omega,show y=1 by omega,show z=1 by omega,show u=1 by omega]
  interval_cases d
  · exact u2n5
  · exact u3n5
  · exact u4n5

theorem flex (e : 2 ≤ d) (h : d ≤ 4) (a : x ≤ 1) (b : y ≤ 1)
    (c : z ≤ 1) (f : u ≤ 1) (last : v=0 ∧ Allowed d i ∨ v=1 ∧ i=d)
    (g : x+y+z+u+v ≠ 2) : Flex d i x y z u v := by
  rcases last with ⟨rfl,l⟩|⟨rfl,rfl⟩
  · exact no5 l a b c f g
  · exact yes5 e h a b c f g

end Frames.Embedding.Pattern
