import Frames.Restore
import Frames.Master

/-! A group-divisible master design, local ordinary frames on its blocks,
and systems meeting in one common triple on its groups. -/
namespace Frames.Fano.Union
open Fintype Function
variable {Z T : Type} {A : Z → Type} (d : Master A T)
variable [Fintype Z] [Fintype T] [∀ z, Fintype (A z)]

def ip (z : Z) : V (A z) → V (Sigma A)
  | .inl (x,a) => .inl (⟨z,x⟩,a)
  | .inr a => .inr a

def ir (z : Z) : C (A z) → C (Sigma A)
  | some (x,a) => some (⟨z,x⟩,a)
  | none => none

omit [Fintype Z] [∀ z, Fintype (A z)] in
theorem ip_inj (z : Z) : Injective (ip (A:=A) z) := by
  rintro (⟨x,a⟩|a) (⟨y,b⟩|b) h <;> simp [ip] at h ⊢
  all_goals exact h

variable (f : ∀ t, Tile (d.W t)) (h : ∀ z, Cut (A z)) (z₀ : Z)

abbrev B := (Σ t, (f t).B) ⊕ (Σ z, (h z).B)

def round : B d f h → C (Sigma A)
  | .inl ⟨t,b⟩ => some (d.place t ((f t).r b).1,((f t).r b).2)
  | .inr ⟨z,b⟩ => ir z ((h z).r b)

def block : B d f h → Tri (V (Sigma A))
  | .inl ⟨t,b⟩ => fun i => .inl (d.place t ((f t).p b i).1,((f t).p b i).2)
  | .inr ⟨z,b⟩ => fun i => ip z ((h z).p b i)

def marked (y : V (Sigma A)) := ∃ x, (h z₀).M x ∧ ip z₀ x = y

omit [Fintype Z] in
theorem markedCount :
    Nat.card {y // marked h z₀ y} = (h z₀).weight := by
  let g (x : {x // (h z₀).M x}) : {y // marked h z₀ y} :=
    ⟨ip z₀ x.val,x.val,x.property,rfl⟩
  have bi : Bijective g := by
    constructor
    · intro a b eq
      exact Subtype.ext (ip_inj z₀ (congrArg Subtype.val eq))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective g bi)).symm

omit [Fintype Z] in
theorem markGroup (x : Sigma A) (a : Fin 6)
    (hx : marked h z₀ (.inl (x,a))) : x.1 = z₀ := by
  rcases hx with ⟨⟨u,i⟩|_,_,e⟩
  · exact (congrArg (fun p : Old (Sigma A) => p.1.1) (Sum.inl.inj e)).symm
  contradiction

theorem count :
    card (B d f h) * 3 = 18 * card (Sigma A)^2 + 15*card (Sigma A) := by
  have ht : card (Σ t, (f t).B) * 3 + 18 * (∑ t, card (d.W t)) =
      18 * (∑ t, card (d.W t)^2) := by
    rw [card_sigma,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => (f t).num
  have hg : card (Σ z, (h z).B) * 3 =
      18 * (∑ z, card (A z)^2) + 15 * card (Sigma A) := by
    rw [card_sigma,card_sigma,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => (h z).num
  have e := congrArg (18 * ·) d.cardIdentity
  simp only [mul_add] at e
  rw [card_sum,add_mul,hg]
  omega

omit [Fintype Z] [Fintype T] in
theorem old (c : C (Sigma A)) (x : Old (Sigma A)) :
    ∃ b i, round d f h b = c ∧ block d f h b i = .inl x := by
  rcases x with ⟨⟨w,y⟩,a⟩
  rcases c with _|⟨⟨z,u⟩,j⟩
  · obtain ⟨b,i,hr,hp⟩ := (h w).old none (y,a)
    exact ⟨.inr ⟨w,b⟩,i,congrArg (ir w) hr,congrArg (ip w) hp⟩
  by_cases eq : z = w
  · subst w
    obtain ⟨b,i,hr,hp⟩ := (h z).old (some (u,j)) (y,a)
    exact ⟨.inr ⟨z,b⟩,i,congrArg (ir z) hr,congrArg (ip z) hp⟩
  obtain ⟨t,⟨⟨p,hp⟩,⟨q,hq⟩⟩,_⟩ := d.blocks ⟨z,u⟩ ⟨w,y⟩ eq
  have ne : p ≠ q := by
    intro e
    subst q
    exact eq (congrArg Sigma.fst (hp.symm.trans hq))
  obtain ⟨b,i,hr,hb⟩ := (f t).points (p,j) (q,a) ne
  exact ⟨.inl ⟨t,b⟩,i,by simp [round,hr,hp],by simp [block,hb,hq]⟩

omit [Fintype Z] [Fintype T] in
theorem extra (c : Round (Sigma A)) (j : Fin 3) :
    ∃ b i, round d f h b = some c ∧ block d f h b i = .inr j := by
  rcases c with ⟨⟨z,u⟩,a⟩
  obtain ⟨b,i,hr,hp⟩ := (h z).new (u,a) j
  exact ⟨.inr ⟨z,b⟩,i,congrArg (ir z) hr,congrArg (ip z) hp⟩

omit [Fintype Z] [Fintype T] in
theorem pair (x : Old (Sigma A)) (y : V (Sigma A)) (ne : Sum.inl x ≠ y) :
    ∃ b i j, block d f h b i = .inl x ∧ block d f h b j = y := by
  rcases x with ⟨⟨z,u⟩,a⟩
  rcases y with ⟨⟨w,v⟩,e⟩|e
  · by_cases eq : z = w
    · subst w
      obtain ⟨b,i,j,hi,hj⟩ := (h z).pairs (u,a) (.inl (v,e)) (fun l => ne (congrArg (ip z) l))
      exact ⟨.inr ⟨z,b⟩,i,j,congrArg (ip z) hi,congrArg (ip z) hj⟩
    obtain ⟨t,⟨⟨p,hp⟩,⟨q,hq⟩⟩,_⟩ := d.blocks ⟨z,u⟩ ⟨w,v⟩ eq
    have pq : p ≠ q := by
      intro l
      subst q
      exact eq (congrArg Sigma.fst (hp.symm.trans hq))
    obtain ⟨b,i,j,hi,hj⟩ := (f t).pairs (p,a) (q,e) pq
    exact ⟨.inl ⟨t,b⟩,i,j,by simp [block,hi,hp],by simp [block,hj,hq]⟩
  obtain ⟨b,i,j,hi,hj⟩ := (h z).pairs (u,a) (.inr e) (by simp)
  exact ⟨.inr ⟨z,b⟩,i,j,congrArg (ip z) hi,congrArg (ip z) hj⟩

omit [Fintype Z] [Fintype T] in
theorem apart (b : B d f h) (i j a e : Fin 3)
    (hi : block d f h b i = .inr a) (hj : block d f h b j = .inr e) : i = j := by
  rcases b with ⟨t,b⟩|⟨z,b⟩
  · contradiction
  exact (h z).apart b i j a e (ip_inj z hi) (ip_inj z hj)

omit [Fintype Z] in
theorem other (z : Z) (ne : z ≠ z₀) (x : V (A z)) (hx : marked h z₀ (ip z x)) :
    ∃ a, x = .inr a := by
  rcases x with ⟨x,i⟩|a
  · exact (ne (markGroup h z₀ ⟨z,x⟩ i hx)).elim
  exact ⟨a,rfl⟩

omit [Fintype Z] [Fintype T] in
theorem closed (b : B d f h) : MarkedTriple (marked h z₀) (block d f h b) := by
  intro i j k ne hi hj
  rcases b with ⟨t,b⟩|⟨z,b⟩
  · have a := markGroup h z₀ (d.place t ((f t).p b i).1) ((f t).p b i).2 hi
    have e := markGroup h z₀ (d.place t ((f t).p b j).1) ((f t).p b j).2 hj
    exact (d.diff t _ _ ((f t).different b i j ne) (a.trans e.symm)).elim
  by_cases eq : z = z₀
  · subst z
    obtain ⟨x,hx,he⟩ := hi
    obtain ⟨y,hy,hg⟩ := hj
    have ai : x = (h z₀).p b i := ip_inj z₀ he
    have aj : y = (h z₀).p b j := ip_inj z₀ hg
    subst x
    subst y
    exact ⟨_,(h z₀).mark b i j k ne hx hy,rfl⟩
  obtain ⟨a,ha⟩ := other h z₀ z eq ((h z).p b i) hi
  obtain ⟨e,he⟩ := other h z₀ z eq ((h z).p b j) hj
  exact (ne ((h z).apart b i j a e ha he)).elim

def assemble : Cut (Sigma A) where
  B := B d f h
  r := round d f h
  p := block d f h
  M := marked h z₀
  num := count d f h
  old := old d f h
  new := extra d f h
  pairs := pair d f h
  apart := apart d f h
  mark := closed d f h z₀
  shared i := ⟨.inr i,(h z₀).shared i,rfl⟩

theorem weight : (assemble d f h z₀).weight = (h z₀).weight := markedCount h z₀

end Frames.Fano.Union
