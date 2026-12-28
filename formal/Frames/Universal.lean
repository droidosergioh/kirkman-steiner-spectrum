import Frames.Induction
import Frames.Exact
import Frames.Fill
import Frames.Order21

/-! No external design existence result is used. -/
namespace Frames
open Fintype

/-- All six unresolved frame orders are included. -/
theorem frames3 (n : ℕ) (lo : 5 ≤ n) (odd : n%2 = 1) : ExistsFrame 3 n := by
  obtain ⟨d⟩ := oddPlans n lo odd
  exact d.existsFrame (card_fin n) (ZMod.card _)

theorem frame6_4 : ExistsFrame 6 4 := by
  obtain ⟨d⟩ := Basis.frame6_4
  exact d.existsFrame (card_fin 4) (by simp [D6,J,ZMod.card])

theorem frame6_6 : ExistsFrame 6 6 := by
  obtain ⟨d⟩ := Basis.frame6_6
  exact d.existsFrame (card_fin 6) (by simp [D6,J,ZMod.card])

/-- The order v=12k+9 admits a Kirkman triple system with a distinguished
Steiner triple system of order 6k+3, including k=0 and k=1. -/
theorem everyK (k : ℕ) : ExistsKTS (12*k+9) (6*k+3) := by
  by_cases e : k = 1
  · subst k
    exact Small.kts21
  obtain ⟨d⟩ := plans k e
  have done := Fill.complete d
  rwa [card_fin,show 6*(2*k+1)+3 = 12*k+9 by omega,
    show 3*(2*k+1) = 6*k+3 by omega] at done

/-- The subsystem-order formulation. -/
theorem allSubsystemsAtGapThree (u : ℕ) (h : u%6 = 3) : ExistsKTS (2*u+3) u := by
  have t := everyK (u/6)
  rwa [show 12*(u/6)+9 = 2*u+3 by omega,show 6*(u/6)+3 = u by omega] at t

end Frames
