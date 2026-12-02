import Invariance.Mossel.CJ.Product.CoordinateTransport

/-!
# Ordered-hybrid assembly of the invariance principle for product smoothers

This file is the product-smoother analogue of `Invariance.Mossel.CJ.Hybrid`: it proves the
invariance principle (Theorem 4.1 of Mossel, *Gaussian bounds for noise correlation of
functions*, called CJ in Lean names) for `productSmooth ψ`. The one-coordinate replacement step
is supplied by `Invariance.Mossel.CJ.Product.CoordinateTransport`; here we bundle the data for
every coordinate in the ordered hybrid chain and sum the resulting influence errors.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The data for one ordered-hybrid step, replacing coordinate `active`, in the proof of
Theorem 4.1 of Mossel for a product smoother.

This mirrors `CJHybridProductStepData`, but `source` and `target` are identified with the
expectations of the coordinatewise product smoother `productSmooth ψ` rather than of
`truncSmoothApprox`.
-/
structure CJHybridProductSmoothStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    (d : ℕ) (α : ℝ) (ψ : ℝ → ℝ) (source target : ℝ)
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
          productSmooth ψ
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probR) EorigR x))
  target_eq :
    target =
      let probS := headConsProb PS Ptail
      (FiniteProbabilityMass.tensorPrefixMass
        (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) (n + 1)).avg
        (fun x : NonemptyTensorPowerType Ω (n + 1) =>
          productSmooth ψ
            ((Q.lowDegreePart d).tensorPrefixEval
              (FiniteProbabilityMass.tensorPrefixPermuteProb π probS) EorigS x))

namespace CJHybridProductSmoothStepData

/--
One product-smoother hybrid step changes the expectation by at most
`2 (productLineThirdConstant D₁ D₂ D₃ / 6) k³ η^{-3d} Inf_active^{≤ d}(Q)^{3/2}`.
-/
theorem bound
    {Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k}
    {d : ℕ} {α source target : ℝ} {ψ : ℝ → ℝ}
    {active : Fin ((n + 1) + 1)}
    (H : CJHybridProductSmoothStepData (Ω := Ω) Q d α ψ source target active)
    {D₁ D₂ D₃ : ℝ}
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α) :
    |source - target|
      ≤
    2 * (productLineThirdConstant D₁ D₂ D₃ / 6) * (k : ℝ) ^ (3 : ℕ) /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) *
      (Q.lowDegreeInfluence d active *
        Real.sqrt (Q.lowDegreeInfluence d active)) := by
  have hstep :=
    Q.abs_avg_productSmooth_tensorPrefixLowDegree_permutedHeadProduct_twoMass_le_propBddEta3
      H.π H.PR H.PS H.Ptail H.ER0 H.ES0 H.Etail H.EorigR H.EorigS
      H.moment_match H.basisR H.basisS Hψ hα0
      H.atomR0 H.atomS0 H.atomTail d
  dsimp at hstep
  rw [← H.source_eq, ← H.target_eq] at hstep
  rw [H.active_eq] at hstep
  exact hstep

end CJHybridProductSmoothStepData

/--
Theorem 4.1 of Mossel for a product smoother `productSmooth ψ`, in hybrid form.

`E t` is the expectation at the `t`-th hybrid state, and `Hstep i` supplies the product-step
data for replacing coordinate `i`. If all low-degree influences are at most `τ` and the
low-degree variance is at most `1`, then
`|E 0 - E (n + 2)| ≤ 2 d (productLineThirdConstant D₁ D₂ D₃ / 6) k³ √τ / η^{3d}`.
-/
theorem cjProductSmoothEndpointError_le_propBddEta3_of_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (E : ℕ → ℝ)
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α ψ
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * Real.sqrt τ /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) := by
  let η := Invariance.MOO.propBddEta3 α
  let B := productLineThirdConstant D₁ D₂ D₃ / 6
  have hB : 0 ≤ B := by
    dsimp [B]
    exact div_nonneg
      (productLineThirdConstant_nonneg
        Hψ.deriv_nonneg Hψ.deriv2_nonneg Hψ.deriv3_nonneg)
      (by norm_num)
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
  have hstep := (Hstep i).bound Hψ hα0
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
The bound of `cjProductSmoothEndpointError_le_propBddEta3_of_hybridStepData`, with the
finite-atom constant `η^{-3d}` written as the explicit factor `propBddCjAlphaFactor α d`.
-/
theorem cjProductSmoothEndpointError_le_propBddAlphaFactor_of_hybridStepData
    (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
    {α τ : ℝ} {d : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (E : ℕ → ℝ)
    (Hψ : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (hα0 : 0 < α)
    (hsmall : ∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ)
    (hvar : Q.lowDegreeVariance d ≤ 1)
    (Hstep : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d α ψ
        (E (i : ℕ)) (E ((i : ℕ) + 1)) i) :
    |E 0 - E ((n + 1) + 1)| ≤
      2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d *
        Real.sqrt τ := by
  have hbase :=
    Q.cjProductSmoothEndpointError_le_propBddEta3_of_hybridStepData
      E Hψ hα0 hsmall hvar Hstep
  calc
    |E 0 - E ((n + 1) + 1)|
        ≤
      2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * Real.sqrt τ /
        (Invariance.MOO.propBddEta3 α) ^ (3 * d) := hbase
    _ =
      2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
        (k : ℝ) ^ (3 : ℕ) * propBddCjAlphaFactor α d *
        Real.sqrt τ := by
        rw [show
          2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
              (k : ℝ) ^ (3 : ℕ) * Real.sqrt τ /
              (Invariance.MOO.propBddEta3 α) ^ (3 * d)
            =
          2 * (d : ℝ) * (productLineThirdConstant D₁ D₂ D₃ / 6) *
              (k : ℝ) ^ (3 : ℕ) *
              (1 / (Invariance.MOO.propBddEta3 α) ^ (3 * d)) *
              Real.sqrt τ by
            ring]
        rw [inv_propBddEta3_pow_eq_alphaFactor hα0 d]

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
