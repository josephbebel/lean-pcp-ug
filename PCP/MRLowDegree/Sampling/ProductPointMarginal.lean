import PCP.Composition.Soundness
import PCP.DHK.HadLR.Uniformity
import PCP.MRLowDegree.Section8.Spotting.Polynomial
import PCP.MRLowDegree.ManifoldLDT.Sampler

/-!
# Product point marginals for the Moshkovitz–Raz samplers

Several samplers of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*)
choose a base point independently of auxiliary directions. This file proves that the first
projection from a nonempty product has exactly the uniform marginal, hence satisfies the
hypothesis `PointMarginalDomination` used by polynomial spotting and degree reduction; the same
holds for the base point of a manifold view and for the affine query `α • z + shift` with
`α ≠ 0` and `z` uniform.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller PCP.DHK

noncomputable section

/-- The first coordinate of a uniform product sample has the uniform marginal. -/
theorem pointMarginalDomination_fst
    {Point Aux : Type*} [Fintype Point] [Fintype Aux] [Nonempty Aux] :
    PointMarginalDomination (fun sample : Point × Aux => sample.1) := by
  intro E
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb
  apply le_of_eq
  apply Probability.avg_eq_of_const
  intro point
  by_cases hpoint : E point
  · unfold Probability.avg
    have hcard : (Fintype.card Aux : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Aux ≠ 0)
    simp [hpoint, Finset.sum_const, nsmul_eq_mul, hcard]
  · simp [hpoint, Probability.avg]

/--
The base point of a uniformly sampled manifold view is uniform.
-/
theorem pointMarginalDomination_manifoldViewBase
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] {m : ℕ} :
    PointMarginalDomination
      (fun view : ManifoldLDTView K F m => view.1) := by
  exact pointMarginalDomination_fst
    (Point := ManifoldAmbient F m)
    (Aux := ManifoldDirection K m × ManifoldDirection K m)

/--
Nonzero affine-product marginal.  If the sample first fixes a nonzero scalar `α`
and auxiliary data, and then chooses a uniform base point `z`, the affine query
`α • z + shift` is uniform in the ambient space.
-/
theorem pointMarginalDomination_nonzero_smul_add
    {F V Aux : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype V] [Fintype Aux] [Fintype {a : F // a ≠ 0}]
    [Nonempty ({a : F // a ≠ 0} × Aux)]
    (shift : {a : F // a ≠ 0} × Aux → V) :
    PointMarginalDomination
      (fun sample : ({a : F // a ≠ 0} × Aux) × V =>
        sample.1.1.1 • sample.2 + shift sample.1) := by
  intro E
  rw [eventProb_prod_eq_avg_right]
  apply le_of_eq
  have hconst :
      Probability.avg (fun fixed : {a : F // a ≠ 0} × Aux =>
        eventProb (fun z : V => E (fixed.1.1 • z + shift fixed))) =
        Probability.avg (fun _fixed : {a : F // a ≠ 0} × Aux => eventProb E) := by
    apply Probability.avg_eq_of_const
    intro fixed
    exact HadLintest.eventProb_smul_add_eq E fixed.1.1 fixed.1.2 (shift fixed)
  rw [hconst]
  unfold Probability.avg
  have hcard : (Fintype.card ({a : F // a ≠ 0} × Aux) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card ({a : F // a ≠ 0} × Aux) ≠ 0)
  have hdenom :
      (Fintype.card {a : F // a ≠ 0} : ℝ) *
          (Fintype.card Aux : ℝ) ≠ 0 := by
    simpa [Fintype.card_prod, Nat.cast_mul] using hcard
  simp [Finset.sum_const, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ (eventProb E) hdenom]

end

end
end PCP.MRLowDegree
