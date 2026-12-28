import Frames.Tabulation

/-! Ordinary (unmarked) Kirkman frames of group size six, used for Fano
embeddings. A row is indexed by the point of the master block and a slot. -/

namespace Frames.Fano
open Fintype Table

abbrev Old (X : Type) := X × Fin 6
abbrev Round (X : Type) := X × Fin 3

structure Tile (X : Type) [Fintype X] where
  B : Type
  [enum : Fintype B]
  r : B → Round X
  p : B → Tri (Old X)
  num : card B*3 + 18*card X = 18*card X^2
  different : ∀ b i j, i ≠ j → (p b i).1 ≠ (p b j).1
  points : ∀ (c : Round X) (x : Old X), c.1 ≠ x.1 → ∃ b i, r b = c ∧ p b i = x
  pairs : ∀ x y : Old X, x.1 ≠ y.1 → ∃ b i j, p b i = x ∧ p b j = y
attribute [instance] Tile.enum

namespace Tile

def reindex {X Y : Type} [Fintype X] [Fintype Y] (d : Tile X) (e : X ≃ Y) : Tile Y where
  B := d.B
  r b := (e (d.r b).1,(d.r b).2)
  p b i := (e (d.p b i).1,(d.p b i).2)
  num := by rw [← card_congr e]; exact d.num
  different b i j ne eq := d.different b i j ne (e.injective eq)
  points := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ne
    obtain ⟨k,i,h,g⟩ := d.points (e.symm x,a) (e.symm y,b) (fun u => ne (e.symm.injective u))
    exact ⟨k,i,by simp [h],by simp [g]⟩
  pairs := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ne
    obtain ⟨k,i,j,h,g⟩ := d.pairs (e.symm x,a) (e.symm y,b) (fun u => ne (e.symm.injective u))
    exact ⟨k,i,j,by simp [h],by simp [g]⟩

def good (n k : ℕ) (d : Data) : Prop :=
  let v := n*6
  every (fun i =>
    let grp (a : ℕ) := word a v i / 6 % n
    decide (grp d.a ≠ grp d.b ∧ grp d.a ≠ grp d.c ∧ grp d.b ≠ grp d.c)) k = true ∧
  full n 3 6 (edge v d.r d.a k ||| edge v d.r d.b k ||| edge v d.r d.c k) ∧
  full n 6 6 (edge v d.a d.b k ||| edge v d.b d.a k ||| edge v d.a d.c k |||
    edge v d.c d.a k ||| edge v d.b d.c k ||| edge v d.c d.b k)

instance (n k : ℕ) (d : Data) : Decidable (good n k d) := by
  unfold good
  dsimp only
  infer_instance

variable {n : ℕ} [NeZero n]

def decode (n a : ℕ) [NeZero n] [NeZero a] (u i : ℕ) :=
  unpackR n a (word u (n*a) i)

theorem found {a u v k : ℕ} [NeZero a] (x : Slot (Fin n) (Fin a)) (y : Old (Fin n))
    (h : (edge (n*6) u v k).testBit (roundNo x*(n*6)+roundNo y) = true) :
    ∃ i : Fin k, decode n a u i.val = x ∧ decode n 6 v i.val = y := by
  obtain ⟨i,hi,hj⟩ := edgeHit (roundBound y) h
  exact ⟨i,by rw [decode,word,hi,Nat.mod_eq_of_lt (roundBound x),unpackRound],
    by rw [decode,hj,unpackRound]⟩

def fromData {k : ℕ} {d : Data} (h : good n k d)
    (sz : k*3+18*n = 18*n^2) : Tile (Fin n) where
  B := Fin k
  r i := decode n 3 d.r i
  p i := tri (decode n 6 d.a i) (decode n 6 d.b i) (decode n 6 d.c i)
  num := by simpa only [card_fin] using sz
  different := by
    intro b i j ne
    have hh := of_decide_eq_true (everyGet h.1 b)
    have h1 : (decode n 6 d.a b).1 ≠ (decode n 6 d.b b).1 :=
      fun h => hh.1 (congrArg Fin.val h)
    have h2 : (decode n 6 d.a b).1 ≠ (decode n 6 d.c b).1 :=
      fun h => hh.2.1 (congrArg Fin.val h)
    have h3 : (decode n 6 d.b b).1 ≠ (decode n 6 d.c b).1 :=
      fun h => hh.2.2 (congrArg Fin.val h)
    fin_cases i <;> fin_cases j <;> simp [tri] at ne ⊢ <;> first | assumption | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3
  points := by
    intro x y ne
    have hh := off (by decide : 0 < 3) (by decide : 0 < 6) h.2.1 (roundBound x) (roundBound y)
      (by rw [roundGroup,roundGroup]; exact fun he => ne (Fin.ext he))
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with (a|b)|c
    · obtain ⟨i,h1,h2⟩ := found x y a
      exact ⟨i,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y b
      exact ⟨i,1,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y c
      exact ⟨i,2,h1,h2⟩
  pairs := by
    intro x y ne
    have hh := off (by decide : 0 < 6) (by decide : 0 < 6) h.2.2 (roundBound x) (roundBound y)
      (by rw [roundGroup,roundGroup]; exact fun he => ne (Fin.ext he))
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with ((((a|b)|c)|d)|e)|f
    · obtain ⟨i,h1,h2⟩ := found x y a
      exact ⟨i,0,1,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y b
      exact ⟨i,1,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y c
      exact ⟨i,0,2,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y d
      exact ⟨i,2,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y e
      exact ⟨i,1,2,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := found x y f
      exact ⟨i,2,1,h1,h2⟩

end Tile
end Frames.Fano
