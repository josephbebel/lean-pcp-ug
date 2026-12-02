import Invariance.Mossel.CJ.TensorPrefix.Endpoint
import Invariance.Mossel.CJ.TensorPrefix.HeadFiber
import Invariance.Mossel.Multilinear.Influence

/-!
# Low-degree coordinate data for the invariance principle

This file verifies the coefficient-side hypotheses of the one-coordinate replacement step in the
proof of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of functions* (the
invariance principle, called CJ in Lean names). It does so for the tensor-prefix replacement
increments of a vector-valued multilinear polynomial truncated to degree `≤ d`.

The facts are:

* each active-coordinate increment is centered;
* its second moment is exactly the component low-degree influence;
* the component second moment is bounded by the vector low-degree influence;
* finite-atom tensor-prefix hypercontractivity supplies the `L^3/L^2` bound required by
  `CJCoordinateTwoMassTaylorData`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS ι Ω : Type*}
variable [Fintype ΩR] [Fintype ΩS] [Fintype ι] [Fintype Ω]
variable {m n k : ℕ}

/--
A component low-degree influence is bounded by the vector low-degree
influence.  This is the low-degree analogue of
`coord_influence_le_influence`.
-/
theorem coord_lowDegreeInfluence_le_lowDegreeInfluence
    (Q : VectorMultilinearCoefficientModel n m k) (j : Fin k)
    (d : ℕ) (i : Fin n) :
    (Q.coord j).lowDegreeInfluence d i ≤ Q.lowDegreeInfluence d i := by
  unfold lowDegreeInfluence
  exact Finset.single_le_sum
    (fun a _ha => (Q.coord a).lowDegreeInfluence_nonneg d i)
    (Finset.mem_univ j)

/--
For the low-degree truncation, the coordinate-active increment of
component `j` is centered.
-/
theorem avg_tensorPrefixCoordinateActiveIncrement_lowDegreePart
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (d : ℕ) (i : Fin (n + 1)) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass prob n).avg
        ((Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i j)
      = 0 := by
  exact MultilinearCoefficientModel.avg_tensorPrefixEval_coordinateActivePart
    ((Q.lowDegreePart d).coord j) prob E i

/--
The second moment of the low-degree active increment is exactly the component low-degree
influence.
-/
theorem secondMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_eq_coord_lowDegreeInfluence
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (d : ℕ) (i : Fin (n + 1)) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass prob n).secondMoment
        ((Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i j)
      = (Q.coord j).lowDegreeInfluence d i := by
  unfold tensorPrefixCoordinateActiveIncrement
  rw [MultilinearCoefficientModel.secondMoment_tensorPrefixEval_coordinateActivePart_eq_influence]
  exact (Q.coord j).influence_lowDegreePart_eq d i

/--
The second moment of a component active increment is bounded by the vector
low-degree influence at the replacement coordinate.
-/
theorem secondMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_le_lowDegreeInfluence
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (d : ℕ) (i : Fin (n + 1)) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass prob n).secondMoment
        ((Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i j)
      ≤ Q.lowDegreeInfluence d i := by
  rw [Q.secondMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_eq_coord_lowDegreeInfluence
    prob E d i j]
  exact Q.coord_lowDegreeInfluence_le_lowDegreeInfluence j d i

/--
The low-degree active increment satisfies the paper's `L^3/L^2`
hypercontractive estimate under the finite-atom hypothesis.
-/
theorem tensorPrefixCoordinateActiveIncrement_lowDegreePart_l3_l2_propBddEta3
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (prob t) α)
    (d : ℕ) (i : Fin (n + 1)) (j : Fin k) :
    ((FiniteProbabilityMass.tensorPrefixMass prob n).thirdAbsMoment
        ((Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i j)) ^
          (1 / 3 : ℝ)
      ≤
    (1 / (Invariance.MOO.propBddEta3 α) ^ d) *
      Real.sqrt
        ((FiniteProbabilityMass.tensorPrefixMass prob n).secondMoment
          ((Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i j)) := by
  exact (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement_l3_l2_propBddEta3
    prob E hα0 hatom (Q.lowDegreePart_supportedDegreeLE d) i j

/--
The `L^3/L^2` estimate together with the exact second moment gives the third absolute moment
bound `E |Δ_j|^3 ≤ η^{-3d} Inf_i^{≤ d}(Q)^{3/2}` used in the proof of Theorem 4.1.
-/
theorem thirdAbsMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_le_lowDegreeInfluence
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatom : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (prob t) α)
    (d : ℕ) (i : Fin (n + 1)) (j : Fin k) :
    (FiniteProbabilityMass.tensorPrefixMass prob n).thirdAbsMoment
        ((Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i j)
      ≤
    (1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
      (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
  let mass := FiniteProbabilityMass.tensorPrefixMass prob n
  let F : Fin k → NonemptyTensorPowerType Ω n → ℝ :=
    fun r => (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E i r
  let K : ℝ := 1 / (Invariance.MOO.propBddEta3 α) ^ d
  have hK : 0 ≤ K := by
    dsimp [K]
    have hη : 0 < Invariance.MOO.propBddEta3 α :=
      Invariance.MOO.propBddEta3_pos hα0
    exact div_nonneg zero_le_one (pow_nonneg hη.le d)
  have hL3 : ∀ r : Fin k,
      (mass.thirdAbsMoment (F r)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (mass.secondMoment (F r)) := by
    intro r
    exact Q.tensorPrefixCoordinateActiveIncrement_lowDegreePart_l3_l2_propBddEta3
      prob E hα0 hatom d i r
  have hbase :=
    FiniteProbabilityMass.avg_abs_orderedTriple_le_of_l3_le_l2
      mass F hK hL3 j j j
  have hleft :
      mass.avg (fun x : NonemptyTensorPowerType Ω n =>
          |F j x * F j x * F j x|)
        =
      mass.thirdAbsMoment (F j) := by
    unfold FiniteProbabilityMass.thirdAbsMoment
    refine congrArg (FiniteProbabilityMass.avg mass) ?_
    funext x
    rw [abs_mul, abs_mul]
    ring
  have hsecond :
      mass.secondMoment (F j) ≤ Q.lowDegreeInfluence d i := by
    exact Q.secondMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_le_lowDegreeInfluence
      prob E d i j
  have hI : 0 ≤ Q.lowDegreeInfluence d i :=
    Q.lowDegreeInfluence_nonneg d i
  have hsqrt :
      Real.sqrt (mass.secondMoment (F j)) *
          Real.sqrt (mass.secondMoment (F j)) *
            Real.sqrt (mass.secondMoment (F j))
        ≤
      Real.sqrt (Q.lowDegreeInfluence d i) *
          Real.sqrt (Q.lowDegreeInfluence d i) *
            Real.sqrt (Q.lowDegreeInfluence d i) := by
    gcongr
  calc
    mass.thirdAbsMoment (F j)
        =
      mass.avg (fun x : NonemptyTensorPowerType Ω n =>
        |F j x * F j x * F j x|) := hleft.symm
    _ ≤ K ^ (3 : ℕ) *
        Real.sqrt (mass.secondMoment (F j)) *
          Real.sqrt (mass.secondMoment (F j)) *
            Real.sqrt (mass.secondMoment (F j)) := hbase
    _ =
      K ^ (3 : ℕ) *
        (Real.sqrt (mass.secondMoment (F j)) *
          Real.sqrt (mass.secondMoment (F j)) *
            Real.sqrt (mass.secondMoment (F j))) := by
        ring
    _ ≤
      K ^ (3 : ℕ) *
        (Real.sqrt (Q.lowDegreeInfluence d i) *
          Real.sqrt (Q.lowDegreeInfluence d i) *
            Real.sqrt (Q.lowDegreeInfluence d i)) := by
        exact mul_le_mul_of_nonneg_left hsqrt (pow_nonneg hK 3)
    _ =
      K ^ (3 : ℕ) *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
        have hsqrt_cube :
          Real.sqrt (Q.lowDegreeInfluence d i) *
              Real.sqrt (Q.lowDegreeInfluence d i) *
                Real.sqrt (Q.lowDegreeInfluence d i)
            =
          Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i) := by
          rw [show
            Real.sqrt (Q.lowDegreeInfluence d i) *
                Real.sqrt (Q.lowDegreeInfluence d i) *
                  Real.sqrt (Q.lowDegreeInfluence d i)
              =
            (Real.sqrt (Q.lowDegreeInfluence d i) *
                Real.sqrt (Q.lowDegreeInfluence d i)) *
                  Real.sqrt (Q.lowDegreeInfluence d i) by
            ring]
          rw [← sq, Real.sq_sqrt hI]
        rw [hsqrt_cube]
    _ =
      (1 / (Invariance.MOO.propBddEta3 α) ^ d) ^ (3 : ℕ) *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
        rfl

/--
One-coordinate replacement data (`CJCoordinateTwoMassTaylorData`) for the low-degree truncation
of a tensor-prefix model, at replacement coordinate `i`.

The caller supplies only the Taylor remainder bounds and the matching of the low-order Taylor
terms (`hlow`). The second-moment and hypercontractive `L^3/L^2` bounds are filled in here from
the coefficient computations above.
-/
def cjTwoMassTaylorData_tensorPrefixLowDegreeCoordinateActive_propBddEta3
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (probR : ℕ → FiniteProbabilityMass ΩR)
    (probS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (probR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (probS t) m)
    {α : ℝ} (hα0 : 0 < α)
    (hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probR t) α)
    (hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probS t) α)
    (d : ℕ) (i : Fin (n + 1))
    {B Et Es : ℝ}
    (lowR lowS : ι → ℝ)
    (hlow : ∀ a : ι, lowR a = lowS a)
    (hR_taylor :
      |Et - ∑ a : ι, lowR a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass probR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER i a x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER i b x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER i c x|)))
    (hS_taylor :
      |Es - ∑ a : ι, lowS a| ≤
        B * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          (FiniteProbabilityMass.tensorPrefixMass probS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              |(Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES i a x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES i b x *
                (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES i c x|))) :
    CJCoordinateTwoMassTaylorData
      (ΩR := NonemptyTensorPowerType ΩR n)
      (ΩS := NonemptyTensorPowerType ΩS n)
      (ι := ι)
      (FiniteProbabilityMass.tensorPrefixMass probR n)
      (FiniteProbabilityMass.tensorPrefixMass probS n)
      k d B (Invariance.MOO.propBddEta3 α)
      (Q.lowDegreeInfluence d i) Et Es where
  R := fun j => (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probR ER i j
  S := fun j => (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement probS ES i j
  lowR := lowR
  lowS := lowS
  low_match := hlow
  R_taylor := hR_taylor
  S_taylor := hS_taylor
  R_l3_l2 := by
    intro j
    exact Q.tensorPrefixCoordinateActiveIncrement_lowDegreePart_l3_l2_propBddEta3
      probR ER hα0 hatomR d i j
  S_l3_l2 := by
    intro j
    exact Q.tensorPrefixCoordinateActiveIncrement_lowDegreePart_l3_l2_propBddEta3
      probS ES hα0 hatomS d i j
  R_second := by
    intro j
    exact Q.secondMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_le_lowDegreeInfluence
      probR ER d i j
  S_second := by
    intro j
    exact Q.secondMoment_tensorPrefixCoordinateActiveIncrement_lowDegreePart_le_lowDegreeInfluence
      probS ES d i j

/--
Invariance bound for the low-degree truncation of a tensor-prefix model: if every low-degree
influence `Inf_i^{≤ d}(Q)` is at most `τ` and the low-degree variance is at most `1`, the first
and last hybrid values satisfy `|E 0 - E (n + 1)| ≤ 2 d B k³ √τ / η^{3d}`.
-/
theorem cjEndpointError_le_propBddEta3_of_tensorPrefixLowDegreeActiveTaylorData
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (probR : ℕ → FiniteProbabilityMass ΩR)
    (probS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (probR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (probS t) m)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probR t) α)
    (hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probS t) α)
    (hB : 0 ≤ B)
    (hsmall : ∀ i : Fin (n + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (H : CJTensorPrefixActiveTaylorData
      (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
      (Q.lowDegreePart d) probR probS ER ES d B E) :
    |E 0 - E (n + 1)| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
  have hsmall' :
      ∀ i : Fin (n + 1), (Q.lowDegreePart d).influence i ≤ τ := by
    intro i
    rw [Q.influence_lowDegreePart_eq d i]
    exact hsmall i
  have hvar' : (Q.lowDegreePart d).variance ≤ 1 := by
    rw [Q.variance_lowDegreePart_eq d]
    exact hvar
  exact (Q.lowDegreePart d).cjEndpointError_le_propBddEta3_of_tensorPrefixActiveTaylorData
    probR probS ER ES E hα0 hatomR hatomS hB
    (Q.lowDegreePart_supportedDegreeLE d) hsmall' hvar' H

/--
The bound of
`cjEndpointError_le_propBddEta3_of_tensorPrefixLowDegreeActiveTaylorData`, with the
finite-atom constant `η^{-3d}` written as the explicit factor `propBddCjAlphaFactor α d`.
-/
theorem cjEndpointError_le_propBddAlphaFactor_of_tensorPrefixLowDegreeActiveTaylorData
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (probR : ℕ → FiniteProbabilityMass ΩR)
    (probS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ t : ℕ, FiniteOrthonormalEnsemble (probR t) m)
    (ES : ∀ t : ℕ, FiniteOrthonormalEnsemble (probS t) m)
    {α τ : ℝ} {d : ℕ} {B : ℝ}
    (E : ℕ → ℝ)
    (hα0 : 0 < α)
    (hatomR : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probR t) α)
    (hatomS : ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (probS t) α)
    (hB : 0 ≤ B)
    (hsmall : ∀ i : Fin (n + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (H : CJTensorPrefixActiveTaylorData
      (ΩR := ΩR) (ΩS := ΩS) (ι := ι)
      (Q.lowDegreePart d) probR probS ER ES d B E) :
    |E 0 - E (n + 1)| ≤
      2 * (d : ℝ) * B * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
  have hbase :=
    Q.cjEndpointError_le_propBddEta3_of_tensorPrefixLowDegreeActiveTaylorData
      probR probS ER ES E hα0 hatomR hatomS hB hsmall hvar H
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

/--
Tail-dependent one-coordinate coefficients for the head active increment of
the low-degree truncation.
-/
def tensorPrefixHeadLowDegreeActiveCoeff
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (d : ℕ)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (j : Fin k) (xtail : NonemptyTensorPowerType Ω n) :
    Fin (m + 1) → ℝ :=
  (Q.lowDegreePart d).tensorPrefixHeadActiveCoeff prob E j xtail

/--
For the head replacement coordinate, the low-degree active increment has the
literal degree-one coordinate representation used in the fiberwise
moment-matching step.
-/
theorem tensorPrefixCoordinateActiveIncrement_lowDegree_head_eq_basisLinearEval
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (prob : ℕ → FiniteProbabilityMass Ω)
    (E : ∀ t : ℕ, FiniteOrthonormalEnsemble (prob t) m)
    (d : ℕ) (j : Fin k) (x0 : Ω) (xtail : NonemptyTensorPowerType Ω n) :
    (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement prob E 0 j (x0, xtail) =
      basisLinearEval (E 0).basis
        (Q.tensorPrefixHeadLowDegreeActiveCoeff d prob E j xtail) x0 := by
  exact (Q.lowDegreePart d).tensorPrefixCoordinateActiveIncrement_head_eq_basisLinearEval
    prob E j x0 xtail

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
