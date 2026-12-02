import Invariance.Mossel.CJ.TensorPrefix.ActiveData

/-!
# Tensor-prefix invariance bound from active-coordinate Taylor data

This file derives the tensor-prefix form of Theorem 4.1 of Mossel, *Gaussian bounds for noise
correlation of functions* (the invariance principle, called CJ in Lean names), from matching
coordinate Taylor expansions. The coefficient model supplies the evaluation identities, moment
bounds, and hypercontractive estimates; the Taylor remainder estimates are explicit inputs.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS ι : Type*} [Fintype ΩR] [Fintype ΩS] [Fintype ι]
variable {m n k : ℕ}

/--
The Taylor data for the tensor-prefix form of Theorem 4.1 of Mossel: for every coordinate `i`,
low-order Taylor terms `lowR i` and `lowS i` that agree term by term, and bounds of the hybrid
values `E i` and `E (i + 1)` minus those terms by `B` times the ordered third absolute moments
of the coordinate-active increments.

The centeredness, second-moment and `L^3/L^2` facts are not fields: they follow from the
coefficient model.
-/
structure CJTensorPrefixActiveTaylorData
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (PR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (PS t) m)
    (d : ℕ) (B : ℝ) (E : ℕ → ℝ) where
  lowR : Fin (n + 1) → ι → ℝ
  lowS : Fin (n + 1) → ι → ℝ
  low_match : ∀ i : Fin (n + 1), ∀ a : ι, lowR i a = lowS i a
  R_taylor : ∀ i : Fin (n + 1),
    |E (i : ℕ) - ∑ a : ι, lowR i a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            |Q.tensorPrefixCoordinateActiveIncrement PR ER i a x *
              Q.tensorPrefixCoordinateActiveIncrement PR ER i b x *
              Q.tensorPrefixCoordinateActiveIncrement PR ER i c x|))
  S_taylor : ∀ i : Fin (n + 1),
    |E ((i : ℕ) + 1) - ∑ a : ι, lowS i a| ≤
      B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            |Q.tensorPrefixCoordinateActiveIncrement PS ES i a x *
              Q.tensorPrefixCoordinateActiveIncrement PS ES i b x *
              Q.tensorPrefixCoordinateActiveIncrement PS ES i c x|))

/--
Tensor-prefix form of Theorem 4.1 of Mossel from coordinate Taylor data, using the
fixed-alphabet finite-prefix hypercontractivity bound (Proposition 3.15) for the `L^3/L^2`
estimates.
-/
theorem cjEndpointError_le_propBddEta3_of_tensorPrefixActiveTaylorData
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (PR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (PS t) m)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR t) α)
    (hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS t) α)
    (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin (n + 1), Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (H : CJTensorPrefixActiveTaylorData
      (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
      Q PR PS ER ES d B E) :
    |E 0 - E (n + 1)| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
  have hη : 0 < Invariance.MOO.propBddEta3 α :=
    Invariance.MOO.propBddEta3_pos hα0
  refine Q.cjEndpointError_le_paper_of_twoMassTaylorData
    (ΩR := NonemptyTensorPowerType ΩR n)
    (ΩS := NonemptyTensorPowerType ΩS n)
    (ι := ι)
    (FiniteProbabilityMass.tensorPrefixMass PR n)
    (FiniteProbabilityMass.tensorPrefixMass PS n)
    (τ := τ) (d := d) (B := B)
    (η := Invariance.MOO.propBddEta3 α)
    E hB hη hsupp hsmall hvar ?_
  intro i
  exact Q.cjTwoMassTaylorData_tensorPrefixCoordinateActive_propBddEta3
    PR PS ER ES hα0 hatomR hatomS hsupp i
    (H.lowR i) (H.lowS i) (H.low_match i)
    (H.R_taylor i) (H.S_taylor i)

/--
The bound of `cjEndpointError_le_propBddEta3_of_tensorPrefixActiveTaylorData` with the
finite-atom constant written as the explicit factor `propBddCjAlphaFactor α d`.
-/
theorem cjEndpointError_le_propBddAlphaFactor_of_tensorPrefixActiveTaylorData
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (PR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (PS t) m)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR t) α)
    (hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS t) α)
    (hB : 0 ≤ B)
    (hsupp : Q.supportedDegreeLE d)
    (hsmall : ∀ i : Fin (n + 1), Q.influence i ≤ τ)
    (hvar : Q.variance ≤ 1)
    (H : CJTensorPrefixActiveTaylorData
      (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
      Q PR PS ER ES d B E) :
    |E 0 - E (n + 1)| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
  have hbase :=
    Q.cjEndpointError_le_propBddEta3_of_tensorPrefixActiveTaylorData
      PR PS ER ES E hα0 hatomR hatomS hB hsupp hsmall hvar H
  calc
    |E 0 - E (n + 1)|
        ≤ 2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
          Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) :=
        hbase
    _ =
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
        rw [show
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d)
            =
          2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
              (1 / (Invariance.MOO.propBddEta3 α) ^ (3 * d)) *
                Real.sqrt τ by
            ring]
        rw [inv_propBddEta3_pow_eq_alphaFactor hα0 d]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
