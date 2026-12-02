import Invariance.Mossel.CJ.CoordinateTransport

/-!
# Ordered-hybrid assembly of the invariance principle for `ζ`

This file proves the final step of Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation
of functions* (the invariance principle, called CJ in Lean names), for the explicit smooth
approximation `truncSmoothApprox` of the truncation functional `ζ`. The one-coordinate
replacement bound is proved by moving an arbitrary coordinate to the head of a tensor prefix
(`Invariance.Mossel.CJ.CoordinateTransport`). Here we bundle the data for each hybrid step and
sum the one-coordinate bounds along the Lindeberg chain of hybrids.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The data for one ordered-hybrid step in the proof of Theorem 4.1 of Mossel, replacing
coordinate `active`, with hybrid values `source` and `target`.

The fields are the mathematical ingredients of a single coordinate replacement:

* a permutation `π` moving the active coordinate to the head;
* source/target one-coordinate laws and a common outside tail;
* source/target orthonormal bases with degree-two moment matching at the active coordinate;
* finite-atom hypotheses for the hypercontractive moment bounds;
* identifications of `source` and `target` with the tensor-prefix product expectations of
  `truncSmoothApprox lam` applied to the degree-`≤ d` part of `Q`.
-/
structure CJHybridProductStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (d : ℕ) (α lam source target : ℝ)
    (active : Fin ((n + 1) + 1)) where
  π : Equiv.Perm (Fin ((n + 1) + 1))
  active_eq : π 0 = active
  PR : FiniteProbabilityMass Ω
  PS : FiniteProbabilityMass Ω
  Ptail : ℕ → FiniteProbabilityMass Ω
  ER0 : FiniteOrthonormalEnsemble PR m
  ES0 : FiniteOrthonormalEnsemble PS m
  Etail : ∀ t : ℕ, FiniteOrthonormalEnsemble (Ptail t) m
  EorigR : ∀ t : ℕ,
    FiniteOrthonormalEnsemble
      (FiniteProbabilityMass.tensorPrefixPermuteProb π
        (headConsProb PR Ptail) t) m
  EorigS : ∀ t : ℕ,
    FiniteOrthonormalEnsemble
      (FiniteProbabilityMass.tensorPrefixPermuteProb π
        (headConsProb PS Ptail) t) m
  moment_match : DegreeTwoMomentMatch PR PS ER0.basis ES0.basis
  basisR :
    ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (headConsEnsemble ER0 Etail i).basis a x =
        (EorigR (π i)).basis a x
  basisS :
    ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : Ω,
      (headConsEnsemble ES0 Etail i).basis a x =
        (EorigS (π i)).basis a x
  atomR0 : Invariance.MOO.nonzeroAtomMassAtLeast PR α
  atomS0 : Invariance.MOO.nonzeroAtomMassAtLeast PS α
  atomTail : ∀ t : ℕ,
    Invariance.MOO.nonzeroAtomMassAtLeast (Ptail t) α
  source_eq :
    source =
      let probR := headConsProb PR Ptail
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) EorigR x))
  target_eq :
    target =
      let probS := headConsProb PS Ptail
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          truncSmoothApprox lam
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) EorigS x))

namespace CJHybridProductStepData

/--
One hybrid step changes the expectation by at most
`2 (40 / lam) / 6 · k³ η^{-3d} Inf_active^{≤ d}(Q)^{3/2}`.
-/
theorem bound
    {Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k}
    {d : ℕ} {α lam source target : ℝ}
    {active : Fin ((n + 1) + 1)}
    (H : CJHybridProductStepData (Ω := Ω) Q d α lam source target active)
    (hα0 : 0 < α) (hlam : 0 < lam) :
    |source - target|
      ≤
    2 * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) *
      (Q.lowDegreeInfluence d active *
        Real.sqrt (Q.lowDegreeInfluence d active)) := by
  have hstep :=
    Q.abs_avg_truncSmoothApprox_tensorPrefixLowDegree_permutedHeadProduct_twoMass_le_propBddEta3
      H.π H.PR H.PS H.Ptail H.ER0 H.ES0 H.Etail H.EorigR H.EorigS
      H.moment_match H.basisR H.basisS hα0 hlam
      H.atomR0 H.atomS0 H.atomTail d
  dsimp at hstep
  rw [← H.source_eq, ← H.target_eq] at hstep
  rw [H.active_eq] at hstep
  exact hstep

end CJHybridProductStepData

/--
Theorem 4.1 of Mossel for the explicit smoothing `truncSmoothApprox lam` of `ζ`, in hybrid
form.

`E t` is the expectation at the `t`-th hybrid state, and `Hstep i` supplies the product-step
data for replacing coordinate `i`. If all low-degree influences are at most `τ` and the
low-degree variance is at most `1`, then
`|E 0 - E (n + 2)| ≤ 2 d (40 / lam) / 6 · k³ √τ / η^{3d}`. The proof sums the one-coordinate
bound over all coordinates using the low-degree influence summation.
-/
theorem cjEndpointError_le_propBddEta3_of_hybridProductStepData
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
      2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
        Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
  let η := Invariance.MOO.propBddEta3 α
  let B := (40 / lam) / 6
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hη : 0 < η := by
    dsimp [η]
    exact Invariance.MOO.propBddEta3_pos hα0
  have hsupp : (Q.lowDegreePart d).supportedDegreeLE d :=
    Q.lowDegreePart_supportedDegreeLE d
  have hsmall' :
      ∀ i : Fin ((n + 1) + 1), (Q.lowDegreePart d).influence i ≤ τ := by
    intro i
    rw [Q.influence_lowDegreePart_eq d i]
    exact hsmall i
  have hvar' : (Q.lowDegreePart d).variance ≤ 1 := by
    rw [Q.variance_lowDegreePart_eq d]
    exact hvar
  have hchain :=
    (Q.lowDegreePart d).cjEndpointError_le_paper
      E hB hη hsupp hsmall' hvar' ?_
  · simpa [B, η, mul_assoc, mul_left_comm, mul_comm] using hchain
  intro i
  have hstep := (Hstep i).bound hα0 hlam
  calc
    |E ↑i - E (↑i + 1)|
        ≤
      2 * B * (k : ℝ) ^ (3 : ℕ) / η ^ (3 * d) *
        (Q.lowDegreeInfluence d i * Real.sqrt (Q.lowDegreeInfluence d i)) := by
        simpa [B, η] using hstep
    _ =
      cjLindebergStepConstant B η d k *
        ((Q.lowDegreePart d).influence i *
          Real.sqrt ((Q.lowDegreePart d).influence i)) := by
        rw [Q.influence_lowDegreePart_eq d i]
        unfold cjLindebergStepConstant
        ring

/--
The bound of `cjEndpointError_le_propBddEta3_of_hybridProductStepData`, with the finite-atom
constant `η^{-3d}` written as the explicit factor `propBddCjAlphaFactor α d`.
-/
theorem cjEndpointError_le_propBddAlphaFactor_of_hybridProductStepData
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
      2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
  have hbase :=
    Q.cjEndpointError_le_propBddEta3_of_hybridProductStepData
      E hα0 hlam hsmall hvar Hstep
  calc
    |E 0 - E ((n + 1) + 1)|
        ≤ 2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
          Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d) :=
        hbase
    _ =
      2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d * Real.sqrt τ := by
        rw [show
          2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
              Real.sqrt τ / (Invariance.MOO.propBddEta3 α) ^ (3 * d)
            =
          2 * (d : ℝ) * ((40 / lam) / 6) * (k : ℝ) ^ (3 : ℕ) *
              (1 / (Invariance.MOO.propBddEta3 α) ^ (3 * d)) *
                Real.sqrt τ by
            ring]
        rw [inv_propBddEta3_pow_eq_alphaFactor hα0 d]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
