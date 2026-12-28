import Frames.Arc
import Frames.Slice

namespace Frames.Packed
open Table Fintype
variable {v n t x y i h r u : ℕ}

def dcols (n v : ℕ) (d : Data) :=
  [rep n v d.a d.b,rep n v d.a d.c,rep n v d.b d.c]

def distances (n v : ℕ) (d : Data) := strip n v 0 (dcols n v d)
def sound (n v r u : ℕ) (d : Data) : Prop :=
  packOK n v r u d ∧ v = 2*r+1 ∧
  edgeOK n v d.a d.b ∧ edgeOK n v d.a d.c ∧ edgeOK n v d.b d.c

instance (n v r u : ℕ) (d : Data) : Decidable (sound n v r u d) := by
  unfold sound; infer_instance

theorem direct {d : Data} (ok : sound n v r u d)
    (par : Range (rounds n v d) 0 (r*v))
    (ord : Range (distances n v d) 0 (r*v))
    (size : n*3=r*v) (rc : r = (v-1)/2) (tot : r*(v/3)*6=v*v-v) :
    ExistsKTS v u := by
  obtain ⟨⟨small,vh,rv,uv,a,b,c,f,cl⟩,odd,ab,ac,bc⟩ := ok
  have ha : bnd n v d.a := fun _ h => value_lt a h vh
  have hb : bnd n v d.b := fun _ h => value_lt b h vh
  have hc : bnd n v d.c := fun _ h => value_lt c h vh
  have hfr : bnd n r d.r := fun _ h => value_lt f h (rv.trans vh)
  have hf : bnd n v d.r := fun j h => lt_of_lt_of_le (hfr j h) rv
  let A (i : Fin n) : Fin v := ⟨digit d.a i,ha _ i.isLt⟩
  let B (i : Fin n) : Fin v := ⟨digit d.b i,hb _ i.isLt⟩
  let C (i : Fin n) : Fin v := ⟨digit d.c i,hc _ i.isLt⟩
  let P (i : Fin n) := tri (A i) (B i) (C i)
  let R (i : Fin n) : Fin r := ⟨digit d.r i,hfr _ i.isLt⟩
  have marks : ∀ j, MarkedTriple (Small.marked u) (P j) := by
    intro j
    apply Small.test
    exact mark_count j.isLt (le_trans uv.le vh) a.1 b.1 c.1 cl
  have points : ∀ (s : Fin r) (y : Fin v), ∃ i j, R i=s ∧ P i j=y := by
    intro s y
    have w0 : 1+(s.val*v+y.val) ≤ r*v := by
      have := combine s.isLt y.isLt
      omega
    obtain ⟨i,e⟩ := par _ (by omega) w0
    have hh : ∀ w ∈ pcols d, bnd n v w.1 ∧ bnd n v w.2 := by
      simp only [pcols,List.mem_cons,List.not_mem_nil,or_false]
      rintro w (rfl|rfl|rfl)
      · exact ⟨hf,ha⟩
      · exact ⟨hf,hb⟩
      · exact ⟨hf,hc⟩
    rcases origin (pcols d) small y.isLt hh e with ⟨_,e0⟩|⟨j,z,hz,p,q⟩
    · rw [digit_zero] at e0; omega
    simp only [pcols,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨j,0,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,1,Fin.ext p,Fin.ext q⟩
    · exact ⟨j,2,Fin.ext p,Fin.ext q⟩
  have forward : ∀ (x y : Fin v) k, k < r → Arc v x.val y.val k →
      ∃ i j l, P i j=x ∧ P i l=y := by
    intro x y k hk arc
    have w0 : 1+(k*v+x.val) ≤ r*v := by
      have := combine hk x.isLt
      omega
    obtain ⟨i,e⟩ := ord _ (by omega) w0
    have hh : ∀ w ∈ dcols n v d, bnd n v w.1 ∧ bnd n v w.2 := by
      simp only [dcols,List.mem_cons,List.not_mem_nil,or_false]
      rintro w (rfl|rfl|rfl)
      · exact ⟨distBound vh ab,(limits ha hb).1⟩
      · exact ⟨distBound vh ac,(limits ha hc).1⟩
      · exact ⟨distBound vh bc,(limits hb hc).1⟩
    rcases origin (dcols n v d) small x.isLt hh e with ⟨_,e0⟩|⟨j,z,hz,p,q⟩
    · rw [digit_zero] at e0; omega
    simp only [dcols,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · rcases decode j.isLt vh ha hb ab y.isLt arc p q with ⟨l,m⟩|⟨l,m⟩
      · exact ⟨j,0,1,Fin.ext l,Fin.ext m⟩
      · exact ⟨j,1,0,Fin.ext m,Fin.ext l⟩
    · rcases decode j.isLt vh ha hc ac y.isLt arc p q with ⟨l,m⟩|⟨l,m⟩
      · exact ⟨j,0,2,Fin.ext l,Fin.ext m⟩
      · exact ⟨j,2,0,Fin.ext m,Fin.ext l⟩
    · rcases decode j.isLt vh hb hc bc y.isLt arc p q with ⟨l,m⟩|⟨l,m⟩
      · exact ⟨j,1,2,Fin.ext l,Fin.ext m⟩
      · exact ⟨j,2,1,Fin.ext m,Fin.ext l⟩
  have pairs : ∀ x y, x≠y → ∃ i j l, P i j=x ∧ P i l=y := by
    intro x y ne
    obtain ⟨k,hk,h⟩ := arc_exists odd x.isLt y.isLt (fun e => ne (Fin.ext e))
    rcases h with h|h
    · exact forward x y k hk h
    · obtain ⟨i,j,l,b1,b2⟩ := forward y x k hk h
      exact ⟨i,l,j,b2,b1⟩
  have t := reshape R P (Small.marked u)
    (by simpa only [card_fin] using size) (by simpa only [card_fin] using rc)
    (by simpa only [card_fin] using tot) points pairs marks
    (by rw [Small.innerCount uv.le,card_fin];exact uv)
  rwa [Small.innerCount uv.le,card_fin] at t

end Frames.Packed
