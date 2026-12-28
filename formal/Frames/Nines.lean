import Frames.Pure
import Frames.Reserve
import Frames.Holes

/-! A resolvable nine-point hole with any private order 6s, s ≥ 3. -/
namespace Frames.Embedding.Nines
open Inputs
theorem choose (k : ℕ) (lo : 23 ≤ k) :
    ∃ q : ℕ, 5 ≤ q ∧ (q = 9 ∨ q%6 = 1 ∨ q%6 = 5) ∧ 4*q+3 ≤ k ∧ k ≤ 6*q := by
  by_cases a : k ≤ 30
  · exact ⟨5,by decide,by decide,lo,by omega⟩
  by_cases b : k ≤ 42
  · exact ⟨7,by decide,by decide,by omega,by omega⟩
  by_cases c : k ≤ 54
  · exact ⟨9,by decide,by decide,by omega,by omega⟩
  let m := (k-3)/4
  by_cases e : m%6 = 0
  · exact ⟨m-1,by omega,by omega,by omega,by omega⟩
  by_cases f : m%6 = 5
  · exact ⟨m,by omega,by omega,by omega,by omega⟩
  exact ⟨m/6*6+1,by omega,by omega,by omega,by omega⟩

theorem split (k q : ℕ) (lo : 5 ≤ q) (h1 : 4*q+3 ≤ k) (h2 : k ≤ 6*q) :
    ∃ r s, k = 4*q+r+s ∧ 3 ≤ r ∧ r ≤ q ∧ (s = 0 ∨ 3 ≤ s) ∧ s ≤ q := by
  by_cases a : k ≤ 5*q
  · exact ⟨k-4*q,0,by omega,by omega,by omega,by omega,by omega⟩
  by_cases b : k ≤ 5*q+3
  · exact ⟨k-4*q-3,3,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨q,k-5*q,by omega,by omega,by omega,by omega,by omega⟩


theorem small (s : ℕ) (lo : 3 ≤ s) (hi : s ≤ 22) : Piece s 0 9 0 0 := by
  by_cases even : s%2 = 0
  · have h := (Reserve.low (s/2) (by omega)).erase (u:=0) (by decide) (by decide)
    rwa [show 2*(s/2)=s by omega] at h
  have hh : s=3 ∨ s=5 ∨ s=7 ∨ s=9 ∨ s=11 ∨ s=13 ∨ s=15 ∨ s=17 ∨ s=19 ∨ s=21 := by omega
  rcases hh with h|h|h|h|h|h|h|h|h|h <;> subst s
  · exact nine3
  · exact nine5
  · exact nine7
  · exact nine9
  · exact nine11
  · exact nine13
  · exact nine15
  · exact nine17
  · exact nine19
  · exact nine21

theorem all (s : ℕ) (lo : 3 ≤ s) : Piece s 0 9 0 0 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases sm : s ≤ 22
    · exact small s lo sm
    obtain ⟨q,hq,res,a,b⟩ := choose s (by omega)
    obtain ⟨r,t,e,r3,rq,t3,tq⟩ := split s q hq a b
    have fq := ih q (by omega) (by omega)
    have fr := ih r (by omega) r3
    have ft : Piece t 0 9 0 0 := by
      rcases t3 with rfl|u
      · exact Piece.empty (by decide)
      exact ih t (by omega) u
    have panel := Pure.split (Has.basic (by omega) res) rq tq
    rw [show s=q+q+q+q+r+t by omega]
    exact panel.all fq fq fq fq fr ft

theorem pure {s t : ℕ} (h : s=0 ∨ 3 ≤ s) (l : t ≤ 9) : Piece s 0 9 t 0 := by
  rcases h with rfl|lo
  · exact Piece.empty l
  exact (all s lo).erase l (by decide)

end Frames.Embedding.Nines
