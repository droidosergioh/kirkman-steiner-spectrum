import Frames.Necessary
import Frames.Cover

/-! The proper Steiner subsystem spectrum of Kirkman triple systems. -/
namespace Frames
namespace Embedding

theorem step {δ m k : ℕ} (d : δ ≤ 1) (b : Before δ m) (lo : 2*k+δ ≤ m) :
    Goal k δ m := by
  by_cases z : k=0
  · subst k
    by_cases small : m=0
    · have h : δ=0 := by omega
      subst m δ
      exact everyOne 0
    unfold Goal
    rw [mul_zero,zero_add]
    exact tiny (by omega) (bit d)
  by_cases t : 6*k+63 ≤ m
  · exact far d (by omega) t b
  by_cases l : 155 ≤ k
  · exact large d l lo (by omega) b
  interval_cases δ
  · exact Cover.cover0 k (by omega) (by omega) m lo (by omega) b
  · exact Cover.cover1 k (by omega) (by omega) m lo (by omega) b

theorem all (δ m k : ℕ) (d : δ ≤ 1) (lo : 2*k+δ ≤ m) : Goal k δ m := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    exact step d (fun n j lt => ih n lt j) lo

end Embedding

theorem subsystemSufficient {v u : ℕ} (h : v%6=3 ∧ (u%6=1 ∨ u%6=3) ∧ 2*u+1 ≤ v) :
    ExistsKTS v u := by
  obtain ⟨a,b,c⟩ := h
  rcases b with b|b
  · have x := Embedding.all 0 (v/6) (u/6) (by decide) (by omega)
    unfold Embedding.Goal at x
    rwa [show 6*(v/6)+3=v by omega,show 6*(u/6)+(1+2*0)=u by omega] at x
  · have x := Embedding.all 1 (v/6) (u/6) (by decide) (by omega)
    unfold Embedding.Goal at x
    rwa [show 6*(v/6)+3=v by omega,show 6*(u/6)+(1+2*1)=u by omega] at x

/-- Some resolution on v points contains a closed set of u points.
Properness is part of the definition. Positivity excludes the empty set. -/
theorem subsystemSpectrum (v u : ℕ) (p : 0 < u) :
    ExistsKTS v u ↔ v%6=3 ∧ (u%6=1 ∨ u%6=3) ∧ 2*u+1 ≤ v :=
  ⟨subsystemNecessary p,subsystemSufficient⟩

end Frames
