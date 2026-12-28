import Frames.Flex

/-! The first four columns have constant weight but need not have
constant markings. The fifth carries a mask and all variable weights. -/
namespace Frames.Embedding.Pattern
open Fintype
variable {q d i j k l r s m : ℕ}

def flag (m : ℕ) (x : Fin q) : ℕ := if m.testBit x.val then 1 else 0
def mass (q m : ℕ) := ∑ x : Fin q, flag m x
def fixed (q d m : ℕ) : Col q := fun x => (d,flag m x)
def avoids (D : Array6 q) (a b c e f : ℕ) :=
  ∀ z, flag a (D z 0)+flag b (D z 1)+flag c (D z 2)+flag e (D z 3)+flag f (D z 4) ≠ 2

instance (D : Array6 q) (a b c e f : ℕ) : Decidable (avoids D a b c e f) := by
  unfold avoids; infer_instance

def Hit (q i j k l r : ℕ) :=
  ∃ (D : Array6 q) (a b c e f : ℕ), Good D 5 ∧ avoids D a b c e f ∧
  mass q a=i ∧ mass q b=j ∧ mass q c=k ∧ mass q e=l ∧ mass q f=r

abbrev Form (q d i j k l r s : ℕ) :=
  R5 (d*q,i) (d*q,j) (d*q,k) (d*q,l) (d*r+s,r)

theorem flag_le (m : ℕ) (x : Fin q) : flag m x ≤ 1 := by unfold flag;split <;> decide

theorem fixed_sum (q d m : ℕ) : sumC (fixed q d m) = (d*q,mass q m) := by
  simp [sumC,fixed,mass,mul_comm]

theorem adjust (ct : mass q m = r) (rg : Three.Range d (q-r) s) :
    ∃ b : Fin q → ℕ, (∀ x, flag m x = 0 ∧ Three.Allowed d (b x) ∨ flag m x = 1 ∧ b x = d)
      ∧ ∑ x, b x = d*r+s := by
  let P (x : Fin q) := m.testBit x.val = true
  have E : card {x // P x} = r := by
    rw [card_subtype]
    simpa [mass,flag,Finset.sum_boole,P] using ct
  have G : card {x // ¬P x} = q-r := by
    rw [card_subtype_compl,E,card_fin]
  let e := equivFinOfCardEq G
  obtain ⟨y,h,ht⟩ := Three.column rg
  let b (x : Fin q) := if f : P x then d else (y (e ⟨x,f⟩)).1
  refine ⟨b,fun x => ?_,?_⟩
  · by_cases g : P x
    · exact .inr ⟨ite_eq_left g,dite_eq_left g⟩
    exact .inl ⟨ite_eq_right g,by rw [show b x=_ from dite_eq_right g]; exact (h _).1⟩
  · rw [← sum_subtype_add_sum_subtype P]
    have a : ∑ x : {x // P x}, b x = d*r := by
      have j : (fun x : {x // P x} => b x) = fun _ => d :=
        funext fun x => dite_eq_left x.property
      rw [j]; simp [E,mul_comm]
    have c := sum_equiv e (fun x => b x.val) (fun x => (y x).1)
      (fun x => show b x.val = (y (e x)).1 from dite_eq_right x.property)
    rw [a,c]
    exact congrArg (d*r+·) (congrArg Prod.fst ht)

theorem useHit (p : Hit q i j k l r) (lo : 2 ≤ d) (hi : d ≤ 4)
    (rg : Three.Range d (q-r) s) : Form q d i j k l r s := by
  obtain ⟨D,a,b,c,e,f,g,h,ha,hb,hc,he,hf⟩ := p
  obtain ⟨y,hy,sy⟩ := adjust hf rg
  let Y : Col q := fun x => (y x,flag f x)
  have ey : sumC Y=(d*r+s,r) := Prod.ext sy hf
  have z := spread5 (a:=fixed q d a) (b:=fixed q d b) (c:=fixed q d c)
    (d:=fixed q d e) (e:=Y) g (fun z =>
      flex lo hi (flag_le _ _) (flag_le _ _) (flag_le _ _) (flag_le _ _)
        (hy (D z 4)) (h z))
  rw [fixed_sum,fixed_sum,fixed_sum,fixed_sum,ha,hb,hc,he,ey] at z
  exact z

end Frames.Embedding.Pattern
