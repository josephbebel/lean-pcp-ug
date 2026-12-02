import Invariance.Mossel.CJ.AlphaFactorAbsorption
import Invariance.Mossel.CJ.Hybrid

/-!
# Explicit zeta smoother: invariance bound with `1 / λ` dependence

`Invariance.Mossel.CJ.Hybrid` proves the hybrid-argument bound of the invariance principle
(Theorem 4.1 of Mossel, "Gaussian bounds for noise correlation of functions"; `CJ` in the
names of this component) for the explicit zeta smoother, with the scalar constant written as
`(40 / λ) / 6`. This file rewrites that bound in the form `C · λ⁻¹ · √τ` needed for the
truncation step in the proof of Mossel's Theorem 4.2.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Mossel.FiniteProbabilityMass

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
Invariance bound for the explicit zeta smoother along an ordered hybrid: if every coordinate
has low-degree influence at most `τ`, the low-degree variance is at most `1`, and each hybrid
step `E i → E (i + 1)` comes with `CJHybridProductStepData`, then
`|E 0 - E (n + 2)| ≤ (2 d (40/6) k³ · propBddCjAlphaFactor α d) · (1/λ) · √τ`.
-/
theorem cjZetaEndpointError_le_oneDiv_of_hybridProductStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam : ℝ} {d : ℕ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α) (hlam : 0 < lam)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductStepData (Ω := Ω) Q d α lam
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      (2 * (d : ℝ) * (40 / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d) *
        ((1 / lam) * Real.sqrt τ) := by
  have hbase :=
    Q.cjEndpointError_le_propBddAlphaFactor_of_hybridProductStepData
      E hα0 hlam hsmall hvar Hstep
  calc
    |E 0 - E ((n + 1) + 1)|
        ≤
      2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := hbase
    _ =
      (2 * (d : ℝ) * (40 / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d) *
        ((1 / lam) * Real.sqrt τ) := by
        ring

/--
The bound of `cjZetaEndpointError_le_oneDiv_of_hybridProductStepData` with the prefactor
`2 d (40/6) k³ · propBddCjAlphaFactor α d` absorbed into `explicitZetaCjAbsorbBase α k ^ d`.
-/
theorem cjZetaEndpointError_le_absorbed_of_hybridProductStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ lam : ℝ} {d : ℕ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α) (hlam : 0 < lam)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductStepData (Ω := Ω) Q d α lam
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      explicitZetaCjAbsorbBase α k ^ d * ((1 / lam) * Real.sqrt τ) := by
  have hbase :=
    Q.cjZetaEndpointError_le_oneDiv_of_hybridProductStepData
      E hα0 hlam hsmall hvar Hstep
  have hpref :
      2 * (d : ℝ) * (40 / 6) * (k : ℝ) ^ (3 : ℕ) *
          propBddCjAlphaFactor α d
        ≤ explicitZetaCjAbsorbBase α k ^ d :=
    explicitZetaCjPrefactor_propBdd_le_absorbBase_pow α k d
  have hscale : 0 ≤ (1 / lam) * Real.sqrt τ := by
    positivity
  calc
    |E 0 - E ((n + 1) + 1)|
        ≤
      (2 * (d : ℝ) * (40 / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d) *
        ((1 / lam) * Real.sqrt τ) := hbase
    _ ≤ explicitZetaCjAbsorbBase α k ^ d *
        ((1 / lam) * Real.sqrt τ) :=
        mul_le_mul_of_nonneg_right hpref hscale

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
