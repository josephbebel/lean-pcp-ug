import Slice.Fourier.DegreeOne.CenteredPerm

/-!
# Symmetric-group invariance of degree one

`degreeSubspace m k 1` is invariant under the action of `S_m` on the slice
(`degreeSubspace_one_is_Sm_invariant`), since permuting coordinates sends `monomial {i}` to
`monomial {σ i}`.
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]

section EigenspaceDimension

variable (m k : ℕ)

/-- `degreeSubspace m k 1` is invariant under permutations of the coordinates: with the action
`permOnSlice`, `f ∈ degreeSubspace m k 1` implies `S ↦ f (σ⁻¹ · S)` is in it too, because
`monomial {i}` is sent to `monomial {σ i}`.

The statement only asserts that some action has this property (the identity map would also
serve); the proof uses `permOnSlice`. -/
lemma degreeSubspace_one_is_Sm_invariant (m k : ℕ) (_hk : 0 < k) (_hkm : k < m) :
  ∃ (action : (Fin m ≃ Fin m) → Slice m k → Slice m k),
    ∀ (σ : Fin m ≃ Fin m) (f : Slice m k → ℝ),
      f ∈ degreeSubspace m k 1 →
        (fun S => f (action σ.symm S)) ∈ degreeSubspace m k 1 := by
  use permOnSlice
  intro σ f hf
  -- Use span induction: degreeSubspace 1 = span{monomial {i} : i ∈ [m]}
  induction hf using Submodule.span_induction with
  | mem g hg =>
    -- g = monomial {i} for some i
    obtain ⟨I, hI_card, hg_eq⟩ := hg
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hI_card
    subst hi hg_eq
    apply Submodule.subset_span
    use {σ i}
    simp only [Finset.card_singleton, true_and]
    -- monomial {i} ∘ permOnSlice σ⁻¹ = monomial {σ i}
    ext S
    rw [monomial_singleton, monomial_singleton]
    exact congrFun (centeredCoordIndicator_perm m k σ i) S
  | zero => simp; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Submodule.smul_mem _ c hx

end EigenspaceDimension

end Slice.Fourier
