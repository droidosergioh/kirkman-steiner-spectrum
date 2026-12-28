import Frames.Naming

/-! A group filling, with a common set of c points carrying t marks.
For a partial filling (e = 0), the common points are omitted during
the common rounds and pairs within that set are not required.
For a complete filling (e = 1), all incidences are required. The counts
use three incidences per block. -/
namespace Frames.Embedding
open Fintype Function

abbrev Points (s : ℕ) := Fin (6*s)
abbrev Days (s : ℕ) := Fin (3*s)
abbrev Plus (X : Type) (c : ℕ) := X ⊕ Fin c
abbrev Extra (R : Type) (c : ℕ) := R ⊕ Fin (c/2)

def needed {X Y : Type} {c d : ℕ} (e : ℕ) (x : Plus X c) (y : Plus Y d) : Prop :=
  x.isLeft ∨ y.isLeft ∨ e=1

def cost (w r c e : ℕ) : ℕ := r*w + r*c + (c/2)*w + e*((c/2)*c)

structure Stock (X R : Type) [Fintype X] [Fintype R] (M : X → Prop) (c t e : ℕ) where
  B : Type
  [enum : Fintype B]
  r : B → Extra R c
  p : B → Tri (Plus X c)
  num : card B*3 = cost (card X) (card R) c e
  cover : ∀ r₀ x, needed e r₀ x → ∃ b i, r b = r₀ ∧ p b i = x
  pairs : ∀ x y, x≠y → needed e x y → ∃ b i j, p b i = x ∧ p b j = y
  closed : ∀ b, MarkedTriple (Sum.elim M (Init t)) (p b)

attribute [instance] Stock.enum

def Piece (s a c t e : ℕ) : Prop :=
  a ≤ 6*s ∧ t ≤ c ∧ Nonempty (Stock (Points s) (Days s) (Init a) c t e)

variable {s a c t e : ℕ} {X R : Type} [Fintype X] [Fintype R] {M : X → Prop}

theorem Stock.wrap (u : Stock X R M c t e) (sp : card X = 6*s) (sr : card R = 3*s)
    (cntp : cnt M = a) (lt : t ≤ c) : Piece s a c t e := by
  obtain ⟨f,hf⟩ := nameInit sp cntp
  let g : R ≃ Days s := equivOfCardEq (sr.trans (card_fin _).symm)
  let F := Equiv.sumCongr f (Equiv.refl (Fin c))
  let G := Equiv.sumCongr g (Equiv.refl (Fin (c/2)))
  have ok : ∀ x, Sum.elim M (Init t) x ↔ Sum.elim (Init a) (Init t) (F x) := by
    rintro (x|x)
    · exact hf x
    · exact Iff.rfl
  refine ⟨cntp ▸ sp ▸ cnt.le M,lt,⟨⟨u.B,fun b => G (u.r b),fun b i => F (u.p b i),
    ?_,?_,?_,fun b => liftMark F ok (u.closed b)⟩⟩⟩
  · rw [u.num,sp,sr,card_fin,card_fin]
  · intro j y n
    obtain ⟨r,rfl⟩ := G.surjective j
    obtain ⟨x,rfl⟩ := F.surjective y
    have h : needed e r x := by cases r <;> cases x <;> exact n
    obtain ⟨b,i,hr,hx⟩ := u.cover r x h
    exact ⟨b,i,congrArg G hr,congrArg F hx⟩
  · intro x y ne n
    obtain ⟨x,rfl⟩ := F.surjective x
    obtain ⟨y,rfl⟩ := F.surjective y
    have h : needed e x y := by cases x <;> cases y <;> exact n
    obtain ⟨b,i,j,hx,hy⟩ := u.pairs x y (fun he => ne (congrArg F he)) h
    exact ⟨b,i,j,congrArg F hx,congrArg F hy⟩

theorem Piece.empty (lt : t ≤ c) : Piece 0 0 c t 0 := by
  refine ⟨by decide,lt,⟨⟨Fin 0,Fin.elim0,Fin.elim0,?_,?_,?_,fun b => Fin.elim0 b⟩⟩⟩
  · simp [cost]
  · rintro (r|r) (x|x) h <;> simp [needed] at h <;> first | exact Fin.elim0 r | exact Fin.elim0 x
  · rintro (x|x) (y|y) _ h <;> simp [needed] at h <;> first | exact Fin.elim0 x | exact Fin.elim0 y

theorem Piece.finish (d : Piece s a c t 1) (res : c%6=3) (proper : a+t < 6*s+c) :
    ExistsKTS (6*s+c) (a+t) := by
  obtain ⟨ha,ht,⟨u⟩⟩ := d
  let P := Sum.elim (Init (v:=6*s) a) (Init (v:=c) t)
  have nx : card (Plus (Points s) c) = 6*s+c := by rw [card_sum,card_fin,card_fin]
  have nr : card (Extra (Days s) c) = 3*s+c/2 := by rw [card_sum,card_fin,card_fin]
  have cntp : Nat.card {x // P x} = a+t := by
    change cnt P = _
    rw [cnt.sum,cnt.init ha,cnt.init ht]
  have size : card u.B*3 = card (Extra (Days s) c) * card (Plus (Points s) c) := by
    rw [u.num,nr,nx,card_fin,card_fin,cost];ring
  have rounds : card (Extra (Days s) c) = (card (Plus (Points s) c)-1)/2 := by
    rw [nr,nx];omega
  have tot : card (Extra (Days s) c) * (card (Plus (Points s) c)/3) * 6 =
      card (Plus (Points s) c)*card (Plus (Points s) c)-card (Plus (Points s) c) := by
    rw [nx,nr,show c = 6*(c/6)+3 by omega]
    generalize c/6 = k
    rw [show (6*k+3)/2=3*k+1 by omega,show (6*s+(6*k+3))/3=2*s+2*k+1 by omega]
    exact Nat.eq_sub_of_add_eq (by ring)
  have got := reshape u.r u.p P size rounds tot
    (fun r x => u.cover r x (.inr (.inr rfl)))
    (fun x y ne => u.pairs x y ne (.inr (.inr rfl))) u.closed (by rwa [nx,cntp])
  rwa [nx,cntp] at got

end Frames.Embedding
