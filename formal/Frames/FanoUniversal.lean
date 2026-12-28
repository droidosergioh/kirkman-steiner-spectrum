import Frames.FanUnion
import Frames.Tiles
import Frames.Induction
import Frames.FanoCases
import Frames.FanoMid
import Frames.FanoHigh

/-! Every admissible Kirkman order from 15 onwards admits a Fano plane.
The proof of existence is independent of embedding theorems. -/
namespace Frames.Fano
open Fintype
open Truncate

theorem finiteBasis (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 21) : ExistsKTS (6*n+3) 7 := by
  interval_cases n
  · exact kts15
  · exact kts21
  · exact kts27
  · exact kts33
  · exact kts39
  · exact kts45
  · exact kts51
  · exact kts57
  · exact kts63
  · exact kts69
  · exact kts75
  · exact kts81
  · exact kts87
  · exact kts93
  · exact kts99
  · exact kts105
  · exact kts111
  · exact kts117
  · exact kts123
  · exact kts129

theorem extension {q r s : ℕ} (d : Grid (Fin q)) (hr : r ≤ q) (hs : s ≤ q)
    (fq : ExistsKTS (6*q+3) 7) (fr : ExistsKTS (6*r+3) 7)
    (fs : s = 0 ∨ ExistsKTS (6*s+3) 7) (lo : 5 ≤ q) :
    ExistsKTS (6*(4*q+r+s)+3) 7 := by
  classical
  let D := master d hr hs
  have row (t) : Nonempty (Tile (D.W t)) := by
    obtain ⟨hl,hu⟩ := between d t r s
    obtain ⟨f⟩ := unmarked _ hl hu
    exact ⟨f.reindex (equivOfCardEq (card_fin _))⟩
  let f := fun t => Classical.choice (row t)
  have fills (z : Fin 6) : ∃ h : Cut (A q r s z), z = 0 → h.weight = 7 := by
    have e : card (A q r s z) = size q r s z := card_fin _
    by_cases zero : card (A q r s z) = 0
    · refine ⟨Cut.empty _ zero,?_⟩
      intro he
      subst z
      rw [e] at zero
      simp [size] at zero
      omega
    have w : ExistsKTS (6*card (A q r s z)+3) 7 := by
      rw [e] at zero ⊢
      unfold size at zero ⊢
      split_ifs at zero ⊢
      · exact fq
      · exact fr
      · exact fs.resolve_left zero
    obtain ⟨h,hh⟩ := Cut.ofKTS w (by decide)
    exact ⟨h,fun _ => hh⟩
  choose h good using fills
  let u := Union.assemble D f h 0
  have cnt : u.weight = 7 := (Union.weight D f h 0).trans (good 0 rfl)
  have small : u.weight < 6*card (Sigma (A q r s))+3 := by rw [cnt,cardinal]; omega
  have out := u.restore small
  rwa [cnt,cardinal] at out

theorem every (n : ℕ) (lo : 2 ≤ n) : ExistsKTS (6*n+3) 7 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 21
    · exact finiteBasis n lo h
    obtain ⟨q,hq,ok,h1,h2⟩ := chooseQ n (by omega)
    obtain ⟨r,s,e,lr,ur,ns,us⟩ := splitSize n q hq h1 h2
    let _ : NeZero q := ⟨by omega⟩
    rw [e]
    exact extension (Grid.standard q ok) ur us (ih q (by omega) (by omega))
      (ih r (by omega) lr) (by
        by_cases z : s = 0
        · exact .inl z
        exact .inr (ih s (by omega) (by omega))) hq

theorem spectrum (v : ℕ) (admissible : v%6 = 3) : ExistsKTS v 7 ↔ 15 ≤ v := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,d⟩
    have h := d.upperBound
    omega
  intro h
  have good := every (v/6) (by omega)
  rwa [show 6*(v/6)+3 = v by omega] at good

end Frames.Fano
