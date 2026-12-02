import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Slice.Harmonic.Polynomial.Decomp
open Finset

/-!
# Splitting `gaussianPi (m+1)` into `gaussianPi m × gaussianReal`

The measurable equivalence

`splitLast : (Fin (m+1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ`

given by projecting to the first `m` coordinates (via `Fin.castSucc`) and the last coordinate,
and the fact that its inverse maps the product Gaussian `gaussianPi m ⊗ gaussianReal 0 1` to
`gaussianPi (m + 1)`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section
open Slice

open Slice.HarmonicDecomp

/-- The measurable equivalence `(Fin (m+1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ` splitting off the last
coordinate. -/
def splitLast (m : ℕ) : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ where
  toEquiv :=
    { toFun := fun z => (fun i : Fin m => z (Fin.castSucc i), z (Fin.last m))
      invFun := fun yt => HarmonicDecomp.extendLast yt.1 yt.2
      left_inv := by
        intro z
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [HarmonicDecomp.extendLast_last]
        · intro i
          simp [HarmonicDecomp.extendLast_castSucc]
      right_inv := by
        intro yt
        rcases yt with ⟨y, t⟩
        ext i <;> simp [HarmonicDecomp.extendLast, Fin.lastCases] }
  measurable_toFun := by
    have h1 : Measurable (fun z : Fin (m + 1) → ℝ => fun i : Fin m => z (Fin.castSucc i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply (Fin.castSucc i))
    have h2 : Measurable (fun z : Fin (m + 1) → ℝ => z (Fin.last m)) :=
      measurable_pi_apply (Fin.last m)
    exact h1.prodMk h2
  measurable_invFun := by
    -- `extendLast y t` is coordinatewise `y` on `castSucc` and `t` on `last`.
    refine Measurable.of_eval (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simpa [HarmonicDecomp.extendLast_last] using measurable_snd
    · intro i
      have hmeas : Measurable (fun yt : (Fin m → ℝ) × ℝ => yt.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      simpa [HarmonicDecomp.extendLast_castSucc] using hmeas

/-- The inverse of `splitLast m` pushes `gaussianPi m ⊗ gaussianReal 0 1` forward to
`gaussianPi (m + 1)`. -/
theorem gaussianPi_map_splitLast_symm (m : ℕ) :
    ((gaussianPi m).prod (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))).map (splitLast m).symm
      = gaussianPi (m + 1) := by
  -- Prove equality by checking on measurable rectangles.
  unfold gaussianPi
  symm
  refine MeasureTheory.Measure.pi_eq (μ' := _) ?_
  intro s hs
  have h_rect :
      (splitLast m).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun i : Fin m => s (Fin.castSucc i)) ×ˢ s (Fin.last m) := by
    ext yt
    rcases yt with ⟨y, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro i
        have hi := h (Fin.castSucc i)
        simpa [splitLast, HarmonicDecomp.extendLast_castSucc] using hi
      · have hlast := h (Fin.last m)
        simpa [splitLast, HarmonicDecomp.extendLast_last] using hlast
    · rintro ⟨hy, ht⟩ j
      refine Fin.lastCases ?_ ?_ j
      · simpa [splitLast, HarmonicDecomp.extendLast_last] using ht
      · intro i
        simpa [splitLast, HarmonicDecomp.extendLast_castSucc] using hy i
  rw [MeasureTheory.Measure.map_apply (splitLast m).symm.measurable
      (MeasurableSet.pi Set.countable_univ (fun j _ => hs j))]
  rw [h_rect, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.pi_pi]
  exact (Fin.prod_univ_castSucc (n := m) (f := fun j : Fin (m + 1) =>
    (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) (s j))).symm

end

end

end Gaussian
