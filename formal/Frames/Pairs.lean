import Frames.Starter

namespace Frames.Starter
open Function Fintype
variable {G : Type} [AddCommGroup G] {l : ℕ}
variable (d : Starter l G)

def Together (x y : Point G) : Prop := ∃ z, Meet d.schedule x y z

theorem flip {x y : Point G} (h : d.Together x y) : d.Together y x := by
  obtain ⟨z,hx,hy⟩ := h
  exact ⟨z,hy,hx⟩

theorem inOrdinary (a : G) (i : ordinaryIdx l) {x y : Point G}
    (hx : Has (d.ordinary a i) x) (hy : Has (d.ordinary a i) y) : d.Together x y := by
  obtain ⟨r,hr⟩ := d.ordinaryUsed a i
  exact ⟨(some a,r),hr.symm ▸ hx,hr.symm ▸ hy⟩

theorem inLast (i : finalIdx l) {x y : Point G}
    (hx : Has (d.lastRound i) x) (hy : Has (d.lastRound i) y) : d.Together x y := by
  obtain ⟨r,hr⟩ := d.lastUsed i
  exact ⟨(none,r),hr.symm ▸ hx,hr.symm ▸ hy⟩

theorem inFibre (f : G → Point G) (x y : G) (h : ∃ j, x - y = d.h j) :
    ∃ i, Has (d.fibre f i) (f x) ∧ Has (d.fibre f i) (f y) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,j,hj⟩ := d.decomposes y
  have hx : x = d.rep i + d.h (j+k) := by
    rw [map_add, ← add_assoc, ← hj, ← hk,add_sub_cancel]
  refine ⟨i,?_,?_⟩
  · rw [hx]; exact d.fibreHit _ _ _
  · rw [hj]; exact d.fibreHit _ _ _

theorem aa (x y : G) : d.Together (inner x) (inner y) := by
  by_cases h : ∃ j, x-y = d.h j
  · obtain ⟨i,hx,hy⟩ := d.inFibre inner x y h
    exact d.inLast (.inl (false,i)) hx hy
  obtain ⟨i,j,k,hjk⟩ := d.upperDiff _ h
  apply d.inOrdinary (y - d.triple i k) (.inr (.inl i))
  · refine ⟨j,congrArg inner ?_⟩
    calc
      _ = d.triple i j - d.triple i k + y := by abel
      _ = x := by rw [hjk,sub_add_cancel]
  · exact ⟨k,congrArg inner (add_sub_cancel _ _)⟩

theorem bb (x y : G) : d.Together (outer x) (outer y) := by
  by_cases h : ∃ j, x-y = d.h j
  · obtain ⟨i,hx,hy⟩ := d.inFibre outer x y h
    exact d.inLast (.inl (true,i)) hx hy
  obtain ⟨i,hs|ht⟩ := d.lowerDiff _ h
  · apply d.inOrdinary (y-d.t i) (.inl i)
    · refine ⟨1,congrArg outer ?_⟩
      calc
        _ = d.s i - d.t i + y := by abel
        _ = x := by rw [hs,sub_add_cancel]
    · exact ⟨2,congrArg outer (add_sub_cancel _ _)⟩
  · apply d.inOrdinary (y-d.s i) (.inl i)
    · refine ⟨2,congrArg outer ?_⟩
      calc
        _ = d.t i - d.s i + y := by abel
        _ = x := by rw [ht,sub_add_cancel]
    · exact ⟨1,congrArg outer (add_sub_cancel _ _)⟩

theorem ab (x y : G) : d.Together (inner x) (outer y) := by
  by_cases h : ∃ j, x-y = d.h j
  · obtain ⟨j,hj⟩ := h
    have e : ∀ i : J, -i + -i = i := by decide
    apply d.inOrdinary (y+d.h (-j)) (.inr (.inr (-j)))
    · refine ⟨0,congrArg inner ?_⟩
      rw [add_assoc, ← map_add,e,← hj,add_sub_cancel]
    · exact ⟨1,congrArg outer (add_sub_cancel_right _ _)⟩
  obtain ⟨i,hs|ht⟩ := d.endpoints _ h
  · apply d.inOrdinary (y-d.t i) (.inl i)
    · refine ⟨0,congrArg inner ?_⟩
      rw [hs]; abel
    · exact ⟨2,congrArg outer (add_sub_cancel _ _)⟩
  · apply d.inOrdinary (y-d.s i) (.inl i)
    · refine ⟨0,congrArg inner ?_⟩
      rw [ht]; abel
    · exact ⟨1,congrArg outer (add_sub_cancel _ _)⟩

theorem ae (x : G) (j : J) : d.Together (inner x) (extra j) :=
  d.inOrdinary (x-d.h j) (.inr (.inr j)) ⟨0,congrArg inner (sub_add_cancel _ _)⟩ ⟨2,rfl⟩

theorem be (x : G) (j : J) : d.Together (outer x) (extra j) :=
  d.inOrdinary (x+d.h j) (.inr (.inr j)) ⟨1,congrArg outer (add_sub_cancel_right _ _)⟩ ⟨2,rfl⟩

theorem ee (i j : J) : d.Together (extra i) (extra j) :=
  d.inLast (.inr ()) ⟨⟨i.val,i.val_lt⟩,congrArg extra (ZMod.natCast_zmod_val i)⟩
    ⟨⟨j.val,j.val_lt⟩,congrArg extra (ZMod.natCast_zmod_val j)⟩

theorem allTogether (x y : Point G) : d.Together x y := by
  rcases x with (a|b|i) <;> rcases y with (c|e|j)
  · exact d.aa a c
  · exact d.ab a e
  · exact d.ae a j
  · exact d.flip (d.ab c b)
  · exact d.bb b e
  · exact d.be b j
  · exact d.flip (d.ae c i)
  · exact d.flip (d.be e i)
  · exact d.ee i j

end Frames.Starter
