import Frames.OneFill
import Frames.Maximum

/-! A self-contained proof for both maximal subsystem sizes. The case
of gap one is the known theorem of Dukes and Lamken. -/
namespace Frames
open Fintype

theorem plansOne (k : ℕ) : F1 (6*k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases small : k ≤ 21
    · exact One.small k small
    obtain ⟨q,lo,ok,h1,h2⟩ := chooseQ k (by omega)
    obtain ⟨r,s,eq,_,ur,_,us⟩ := splitSize k q lo h1 h2
    let _ : NeZero q := ⟨by omega⟩
    rw [eq]
    exact Truncate.buildOne (Grid.standard q ok) ur us
      (ih q (by omega)) (ih r (by omega)) (ih s (by omega))

theorem framesOne (k : ℕ) : ExistsFrame 1 (6*k+1) := by
  obtain ⟨d⟩ := plansOne k
  exact d.existsFrame (card_fin _) (by simp)

theorem everyOne (k : ℕ) : ExistsKTS (12*k+3) (6*k+1) := by
  obtain ⟨d⟩ := plansOne k
  exact One.complete d (card_fin _)

theorem allSubsystemsAtGapOne (u : ℕ) (h : u%6 = 1) : ExistsKTS (2*u+1) u := by
  have t := everyOne (u/6)
  rwa [show 12*(u/6)+3 = 2*u+1 by omega,show 6*(u/6)+1 = u by omega] at t

/-- Maximum proper Steiner subsystem order for an admissible v at least nine. -/
def largest (v : ℕ) := if v%12 = 3 then (v-1)/2 else (v-3)/2

theorem maximumAll (v : ℕ) (lo : 9 ≤ v) (ok : v%6 = 3) :
    ExistsKTS v (largest v) ∧ ∀ u, ExistsKTS v u → u ≤ largest v := by
  unfold largest
  split
  · have e : v = 12*(v/12)+3 := by omega
    have d := everyOne (v/12)
    rw [← e,show 6*(v/12)+1 = (v-1)/2 by omega] at d
    refine ⟨d,?_⟩
    rintro u ⟨V,R,a,b,t,f,S,h⟩
    exact h.upperBound
  · have d := maximum (v/12)
    rw [show 12*(v/12)+9 = v by omega,show 6*(v/12)+3 = (v-3)/2 by omega] at d
    exact d

end Frames
