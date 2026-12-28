import Frames.Lower
import Frames.Middle
import Frames.Tail

/-! No finite search is needed when either the ambient order is
sufficiently large compared with the inner order, or k is at least 155. -/
namespace Frames.Embedding
variable {k δ q m : ℕ}

theorem close (n : ℕ) : ∃ q, n ≤ q ∧ q ≤ n+3 ∧ q%2=1 ∧ Has q 6 := by
  by_cases a : n%6=0
  · exact ⟨n+1,by omega,by omega,by omega,Has.basic (by omega) (by omega)⟩
  by_cases b : n%6=1
  · exact ⟨n,by omega,by omega,by omega,Has.basic (by omega) (by omega)⟩
  exact ⟨n/6*6+5,by omega,by omega,by omega,Has.basic (by omega) (by omega)⟩

theorem far (d : δ ≤ 1) (p : 1 ≤ k) (lo : 6*k+63 ≤ m)
    (b : Before δ m) : Goal k δ m := by
  obtain ⟨i,hi,ui,odd,g⟩ := close ((2*m+15)/15)
  have f : 2*m+1 ≤ 15*i ∧ 15*i ≤ 2*m+60 := by omega
  exact Span.endRange d g (by omega) p m (by omega)
    (by rw [ite_eq_left odd]; omega) b

theorem large (d : δ ≤ 1) (p : 155 ≤ k) (lo : 2*k+δ ≤ m) (hi : m ≤ 6*k+62)
    (b : Before δ m) : Goal k δ m := by
  obtain ⟨q,a,c,_,g⟩ := close (k/4-3)
  have e : k ≤ 4*q+15 ∧ 4*q ≤ k := by omega
  by_cases small : m ≤ 13*q+δ
  · exact Span.six d g (by omega) (by omega) (by omega) _ lo small b
  by_cases next : m ≤ 16*q
  · exact Span.four3 d g.left (by omega) (by omega) (by omega) _ (by omega) next b
  by_cases mid : m ≤ 4*k+66
  · obtain ⟨t,l,u,_,z⟩ := close (max ((k+3)/4) ((m+15)/16))
    exact Span.tri3 d z.left (by omega) (by omega) (by omega) _
      (by omega) (by omega) b
  obtain ⟨t,l,u,_,z⟩ := close (max ((k+3)/4) ((m+20)/21))
  exact Span.tri4 d z.left (by omega) (by omega) (by omega) _
    (by omega) (by omega) b

end Frames.Embedding
