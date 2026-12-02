import UniqueGames.Walk.DictatorSubspaces

/-!
# Nondegeneracy of the dot-product pairing

The dot-product pairing `dotPairing` on a finite function space `ι → F2` is nondegenerate, in the
`flip` form (`B.flip.Nondegenerate`) that the Fourier lemmas for pairings assume.
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι]

/-- The `F2` dot product on `ι → F2` is symmetric. -/
lemma dot_comm (x y : ι → F2) : dot (ι := ι) x y = dot (ι := ι) y x := by
  classical
  unfold dot
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simp [mul_comm]

/-- The flipped dot-product pairing on `ι → F2` is nondegenerate: a vector orthogonal to
every vector, on either side, is zero. -/
theorem dotPairing_flip_nondegenerate :
    (dotPairing (ι := ι)).flip.Nondegenerate := by
  classical
  refine ⟨?_, ?_⟩
  · -- SeparatingLeft for the flip: `∀ x, dotPairing x z = 0` implies `z = 0`.
    intro z hz
    have hdot : ∀ a : ι → F2, dot (ι := ι) a z = 0 := by
      intro a
      have : dotPairing (ι := ι) a z = 0 := hz a
      simpa [dotPairing_apply] using this
    exact dot_eq_zero_of_forall_left (ι := ι) (v := z) hdot
  · -- SeparatingRight for the flip: `∀ x, dotPairing z x = 0` implies `z = 0`.
    intro z hz
    have hdot : ∀ a : ι → F2, dot (ι := ι) a z = 0 := by
      intro a
      have : dotPairing (ι := ι) z a = 0 := hz a
      -- commute the dot product
      have : dot (ι := ι) z a = 0 := by simpa [dotPairing_apply] using this
      simpa [dot_comm (ι := ι) (x := a) (y := z)] using this
    exact dot_eq_zero_of_forall_left (ι := ι) (v := z) hdot

end

end

end
end UniqueGames
