import Invariance.Mossel.MIST.Transfer.FinalAssembly
import Invariance.Mossel.MIST.Pair.WeightedSmoothing

/-!
# Left/right final transfer for Mossel's MIST theorem

The complete-source argument for Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian
bounds for noise correlation of functions*, works with two functions on one source space. The
paper's Theorem 6.3 is stated for a finite correlated left/right source. This file proves the
final deterministic transfer in that setting: left and right functions are lifted to the joint
pair space only inside the proofs, and the conclusions are stated with `pairAvg` and the two
marginals.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y Γ : Type*} [Fintype X] [Fintype Y] [Fintype Γ]

/-- Lift a left-endpoint observable to the joint pair space. -/
def pairLiftLeft (f : X → ℝ) : X × Y → ℝ :=
  fun z : X × Y => f z.1

/-- Lift a right-endpoint observable to the joint pair space. -/
def pairLiftRight (g : Y → ℝ) : X × Y → ℝ :=
  fun z : X × Y => g z.2

/-- The two-coordinate vector obtained from left/right observables on a pair space. -/
def pairLiftVector (f : X → ℝ) (g : Y → ℝ) :
    X × Y → Fin 2 → ℝ :=
  pairVector (pairLiftLeft f) (pairLiftRight g)

/-- The complemented two-coordinate vector for lower-tail MIST transfer. -/
def pairLiftComplementVector (f : X → ℝ) (g : Y → ℝ) :
    X × Y → Fin 2 → ℝ :=
  complementPairVector (pairLiftLeft f) (pairLiftRight g)

theorem avg_pairLiftLeft_eq_marginalLeft_avg
    (p : FiniteProbabilityMass (X × Y)) (f : X → ℝ) :
    p.avg (pairLiftLeft f) = (marginalLeft p).avg f := by
  exact (marginalLeft_avg p f).symm

theorem avg_pairLiftRight_eq_marginalRight_avg
    (p : FiniteProbabilityMass (X × Y)) (g : Y → ℝ) :
    p.avg (pairLiftRight g) = (marginalRight p).avg g := by
  exact (marginalRight_avg p g).symm

theorem pairAvg_eq_avg_pairLift_mul
    (p : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (g : Y → ℝ) :
    pairAvg p f g =
      p.avg (fun z : X × Y => pairLiftLeft f z * pairLiftRight g z) := by
  rfl

/--
The final deterministic transfer of Mossel's Theorem 6.3 for a left/right pair law `p`.

The hypotheses are the analytic replacement and Borell-transfer bounds of
`twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_separatePowerLawBounds`, stated for the
left/right pair law. The proof lifts the two functions to the joint source space and rewrites the
result in terms of `pairAvg` and the two marginal means.
-/
theorem pairTwoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_separatePowerLawBounds
    (p : FiniteProbabilityMass (X × Y))
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper : ℝ}
    {cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχUpper : 0 < cχUpper) (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper) (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower) (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower) (hCζLower : 0 < CζLower)
    (hγ : 0 < γ) (hK : 0 < K)
    (hτχUpper : τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
    (hτζUpper :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
        (K / (cζUpper * γ)))
    (hτχLower : τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
    (hτζLower :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
        (K / (cζLower * γ)))
    (f smoothedF : X → ℝ) (g smoothedG : Y → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hsmoothedF : ∀ x : X, 0 ≤ smoothedF x ∧ smoothedF x ≤ 1)
    (hsmoothedG : ∀ y : Y, 0 ≤ smoothedG y ∧ smoothedG y ≤ 1)
    (hsmoothProduct :
      |pairAvg p f g - pairAvg p smoothedF smoothedG| ≤ ε / 2)
    (hmeanF : (marginalLeft p).avg smoothedF = (marginalLeft p).avg f)
    (hmeanG : (marginalRight p).avg smoothedG = (marginalRight p).avg g)
    (hχUpper :
      |p.avg (fun z : X × Y => truncProd (pairLiftVector smoothedF smoothedG z)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hζUpperDiff :
      |p.avg (fun z : X × Y => trunc (pairLiftVector smoothedF smoothedG z)) -
          rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
        ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hmeanUpper₀ :
      |(marginalLeft p).avg smoothedF -
          rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ (ε / 2) / 8)
    (hmeanUpper₁ :
      |(marginalRight p).avg smoothedG -
          rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ (ε / 2) / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |p.avg
          (fun z : X × Y => truncProd (pairLiftComplementVector smoothedF smoothedG z)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hζLowerDiff :
      |p.avg
          (fun z : X × Y => trunc (pairLiftComplementVector smoothedF smoothedG z)) -
          rLower.avg (fun γ : Γ => trunc (replLower γ))|
        ≤ CζLower * τ ^ (cζLower * γ / K))
    (hmeanLower₀ :
      |(marginalLeft p).avg smoothedF -
          rLower.avg (fun γ : Γ => replLower γ 0)| ≤ (ε / 2) / 8)
    (hmeanLower₁ :
      |p.avg (fun z : X × Y => 1 - pairLiftRight smoothedG z) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ (ε / 2) / 8)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replLower γ 0) * clamp01 (replLower γ 1))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 0)))
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 1)))) :
    stabThrMin₂ ρ ((marginalLeft p).avg f) ((marginalRight p).avg g) - ε
      ≤ pairAvg p f g ∧
    pairAvg p f g
      ≤ stabThrMax₂ ρ ((marginalLeft p).avg f) ((marginalRight p).avg g) + ε := by
  let F : X × Y → ℝ := pairLiftLeft (Y := Y) f
  let G : X × Y → ℝ := pairLiftRight (X := X) g
  let Fs : X × Y → ℝ := pairLiftLeft (Y := Y) smoothedF
  let Gs : X × Y → ℝ := pairLiftRight (X := X) smoothedG
  have hsmoothProduct_lift :
      |p.avg (fun z : X × Y => F z * G z) -
          p.avg (fun z : X × Y => Fs z * Gs z)| ≤ ε / 2 := by
    simpa [F, G, Fs, Gs, pairAvg, pairLiftLeft, pairLiftRight]
      using hsmoothProduct
  have hmeanF_lift : p.avg Fs = p.avg F := by
    simpa [F, Fs, avg_pairLiftLeft_eq_marginalLeft_avg] using hmeanF
  have hmeanG_lift : p.avg Gs = p.avg G := by
    simpa [G, Gs, avg_pairLiftRight_eq_marginalRight_avg] using hmeanG
  have hres :=
    twoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_separatePowerLawBounds
      p rUpper rLower hρ hε hτ0
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      hγ hK hτχUpper hτζUpper hτχLower hτζLower
      F G Fs Gs replUpper replLower
      (fun z : X × Y => hsmoothedF z.1)
      (fun z : X × Y => hsmoothedG z.2)
      hsmoothProduct_lift hmeanF_lift hmeanG_lift
      (by simpa [F, G, Fs, Gs, pairLiftVector, pairVector,
          pairLiftLeft, pairLiftRight] using hχUpper)
      (by simpa [F, G, Fs, Gs, pairLiftVector, pairVector,
          pairLiftLeft, pairLiftRight] using hζUpperDiff)
      (by
        simpa [Fs, avg_pairLiftLeft_eq_marginalLeft_avg] using hmeanUpper₀)
      (by
        simpa [Gs, avg_pairLiftRight_eq_marginalRight_avg] using hmeanUpper₁)
      hclampedUpper
      (by simpa [F, G, Fs, Gs, pairLiftComplementVector,
          complementPairVector, pairLiftLeft, pairLiftRight] using hχLower)
      (by simpa [F, G, Fs, Gs, pairLiftComplementVector,
          complementPairVector, pairLiftLeft, pairLiftRight] using hζLowerDiff)
      (by
        simpa [Fs, avg_pairLiftLeft_eq_marginalLeft_avg] using hmeanLower₀)
      (by simpa [Gs] using hmeanLower₁)
      hclampedLower
  have hFavg : p.avg F = (marginalLeft p).avg f := by
    simp [F, avg_pairLiftLeft_eq_marginalLeft_avg]
  have hGavg : p.avg G = (marginalRight p).avg g := by
    simp [G, avg_pairLiftRight_eq_marginalRight_avg]
  constructor
  · rw [hFavg, hGavg] at hres
    simpa [F, G, pairAvg, pairLiftLeft, pairLiftRight] using hres.1
  · rw [hFavg, hGavg] at hres
    simpa [F, G, pairAvg, pairLiftLeft, pairLiftRight] using hres.2

/--
The left/right final transfer for the Bonami-smoothed functions `T_{1-γ} f` and `T_{1-γ} g` of
Mossel's Theorem 6.3.

The product-smoothing bound is the hypothesis `PairBonamiProductSmoothingError`; the range
hypotheses for the smoothed functions follow from the finite Markov form of Bonami smoothing. The
remaining hypotheses are the smoothed `χ`/`ζ` replacement estimates, mean preservation, and the
clamped Borell target bounds.
-/
theorem pairTwoFunctionTwoSided_of_pairBonamiSmoothing_and_smoothedTruncProduct_separatePowerLawBounds
    {N : ℕ}
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (rUpper rLower : FiniteProbabilityMass Γ)
    {ρ ε τ γ K : ℝ}
    {cχUpper CχUpper cζUpper CζUpper : ℝ}
    {cχLower CχLower cζLower CζLower : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε) (hτ0 : 0 ≤ τ)
    (hcχUpper : 0 < cχUpper) (hCχUpper : 0 < CχUpper)
    (hcζUpper : 0 < cζUpper) (hCζUpper : 0 < CζUpper)
    (hcχLower : 0 < cχLower) (hCχLower : 0 < CχLower)
    (hcζLower : 0 < cζLower) (hCζLower : 0 < CζLower)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hτχUpper : τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)))
    (hτζUpper :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
        (K / (cζUpper * γ)))
    (hτχLower : τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)))
    (hτζLower :
      τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
        (K / (cζLower * γ)))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (replUpper replLower : Γ → Fin 2 → ℝ)
    (hfg : CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g)
    (hsmooth :
      CompleteFiniteOrthonormalEnsemble.PairBonamiProductSmoothingError
        PXY PX PY N γ ε f g)
    (hmeanF :
      (marginalLeft (pairTensorPrefixMass PXY N)).avg
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
        =
      (marginalLeft (pairTensorPrefixMass PXY N)).avg f)
    (hmeanG :
      (marginalRight (pairTensorPrefixMass PXY N)).avg
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g)
        =
      (marginalRight (pairTensorPrefixMass PXY N)).avg g)
    (hχUpper :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            truncProd
              (pairLiftVector
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g) z)) -
          rUpper.avg (fun γ : Γ => truncProd (replUpper γ))|
        ≤ CχUpper * τ ^ (cχUpper * γ / K))
    (hζUpperDiff :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            trunc
              (pairLiftVector
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g) z)) -
          rUpper.avg (fun γ : Γ => trunc (replUpper γ))|
        ≤ CζUpper * τ ^ (cζUpper * γ / K))
    (hmeanUpper₀ :
      |(marginalLeft (pairTensorPrefixMass PXY N)).avg
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f) -
          rUpper.avg (fun γ : Γ => replUpper γ 0)| ≤ (ε / 2) / 8)
    (hmeanUpper₁ :
      |(marginalRight (pairTensorPrefixMass PXY N)).avg
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g) -
          rUpper.avg (fun γ : Γ => replUpper γ 1)| ≤ (ε / 2) / 8)
    (hclampedUpper :
      rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0) * clamp01 (replUpper γ 1))
        ≤
      stabThrMax₂ ρ
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 0)))
        (rUpper.avg (fun γ : Γ => clamp01 (replUpper γ 1))))
    (hχLower :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            truncProd
              (pairLiftComplementVector
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g) z)) -
          rLower.avg (fun γ : Γ => truncProd (replLower γ))|
        ≤ CχLower * τ ^ (cχLower * γ / K))
    (hζLowerDiff :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            trunc
              (pairLiftComplementVector
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f)
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g) z)) -
          rLower.avg (fun γ : Γ => trunc (replLower γ))|
        ≤ CζLower * τ ^ (cζLower * γ / K))
    (hmeanLower₀ :
      |(marginalLeft (pairTensorPrefixMass PXY N)).avg
          (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f) -
          rLower.avg (fun γ : Γ => replLower γ 0)| ≤ (ε / 2) / 8)
    (hmeanLower₁ :
      |(pairTensorPrefixMass PXY N).avg
          (fun z =>
            1 -
              pairLiftRight
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g) z) -
          rLower.avg (fun γ : Γ => replLower γ 1)| ≤ (ε / 2) / 8)
    (hclampedLower :
      rLower.avg (fun γ : Γ => clamp01 (replLower γ 0) * clamp01 (replLower γ 1))
        ≤
      stabThrMax₂ ρ
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 0)))
        (rLower.avg (fun γ : Γ => clamp01 (replLower γ 1)))) :
    stabThrMin₂ ρ
        ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
        ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
      ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
    pairAvg (pairTensorPrefixMass PXY N) f g
      ≤
        stabThrMax₂ ρ
          ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
          ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  let smoothedF :
      NonemptyTensorPowerType X N → ℝ :=
    CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft PX N γ f
  let smoothedG :
      NonemptyTensorPowerType Y N → ℝ :=
    CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight PY N γ g
  have hη0 : 0 ≤ 1 - γ := by linarith
  have hη1 : 1 - γ ≤ 1 := by linarith
  have hsmoothedF :
      ∀ x : NonemptyTensorPowerType X N,
        0 ≤ smoothedF x ∧ smoothedF x ≤ 1 := by
    simpa [smoothedF, CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft]
      using tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        (η := 1 - γ) hη0 hη1 N PX
        (fun x : NonemptyTensorPowerType X N => f x) hfg.1
  have hsmoothedG :
      ∀ y : NonemptyTensorPowerType Y N,
        0 ≤ smoothedG y ∧ smoothedG y ≤ 1 := by
    simpa [smoothedG, CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight]
      using tensorPrefixOp_bonamiNoiseOperator_mem_Icc
        (η := 1 - γ) hη0 hη1 N PY
        (fun y : NonemptyTensorPowerType Y N => g y) hfg.2
  have hsmoothProduct :
      |pairAvg (pairTensorPrefixMass PXY N) f g -
          pairAvg (pairTensorPrefixMass PXY N) smoothedF smoothedG|
        ≤ ε / 2 := by
    simpa [smoothedF, smoothedG,
      CompleteFiniteOrthonormalEnsemble.PairBonamiProductSmoothingError,
      CompleteFiniteOrthonormalEnsemble.pairBonamiRawProductAvg,
      CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedProductAvg]
      using hsmooth
  exact
    pairTwoFunctionTwoSided_of_smoothing_and_smoothedTruncProduct_separatePowerLawBounds
      (pairTensorPrefixMass PXY N) rUpper rLower hρ hε hτ0
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      hγ hK hτχUpper hτζUpper hτχLower hτζLower
      f smoothedF g smoothedG replUpper replLower
      hsmoothedF hsmoothedG hsmoothProduct
      (by simpa [smoothedF] using hmeanF)
      (by simpa [smoothedG] using hmeanG)
      (by simpa [smoothedF, smoothedG] using hχUpper)
      (by simpa [smoothedF, smoothedG] using hζUpperDiff)
      (by simpa [smoothedF] using hmeanUpper₀)
      (by simpa [smoothedG] using hmeanUpper₁)
      hclampedUpper
      (by simpa [smoothedF, smoothedG] using hχLower)
      (by simpa [smoothedF, smoothedG] using hζLowerDiff)
      (by simpa [smoothedF] using hmeanLower₀)
      (by simpa [smoothedG] using hmeanLower₁)
      hclampedLower

/--
The left/right MIST transfer with the Bonami parameter chosen from the weighted diagonal SVD
product law.

This combines the weighted form of Mossel's Lemma 6.1 with the left/right final transfer above.
The theorem chooses `0 < γ < 1`; at that `γ` the remaining hypotheses are the smoothed `χ`/`ζ`
estimates, mean preservation for the Bonami-smoothed functions, and the two clamped Borell target
bounds.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_weightedDiagonalProductLaw_and_smoothedTruncProduct
    {m N : ℕ}
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (PX : ℕ → FiniteProbabilityMass X)
    (PY : ℕ → FiniteProbabilityMass Y)
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PX i) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (PY i) m)
    {ρ ε : ℝ} (w : MultiIndex (N + 1) m → ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g)
    (Hdiag :
      CompleteFiniteOrthonormalEnsemble.PairBonamiWeightedDiagonalProductLaw
        PXY PX PY EX EY N ρ w f g) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (rUpper rLower : FiniteProbabilityMass Γ)
        {τ K : ℝ}
        {cχUpper CχUpper cζUpper CζUpper : ℝ}
        {cχLower CχLower cζLower CζLower : ℝ},
          0 ≤ τ →
          0 < cχUpper → 0 < CχUpper →
          0 < cζUpper → 0 < CζUpper →
          0 < cχLower → 0 < CχLower →
          0 < cζLower → 0 < CζLower →
          0 < K →
          τ ≤ (((ε / 2) / 2) / CχUpper) ^ (K / (cχUpper * γ)) →
          τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζUpper) ^
            (K / (cζUpper * γ)) →
          τ ≤ (((ε / 2) / 2) / CχLower) ^ (K / (cχLower * γ)) →
          τ ≤ ((((ε / 2) / 8) ^ (2 : ℕ)) / CζLower) ^
            (K / (cζLower * γ)) →
          ∀ replUpper replLower : Γ → Fin 2 → ℝ,
            (marginalLeft (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                  PX N γ f)
              =
            (marginalLeft (pairTensorPrefixMass PXY N)).avg f →
            (marginalRight (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                  PY N γ g)
              =
            (marginalRight (pairTensorPrefixMass PXY N)).avg g →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  truncProd
                    (pairLiftVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        PX N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        PY N γ g) z)) -
                rUpper.avg (fun ξ : Γ => truncProd (replUpper ξ))|
              ≤ CχUpper * τ ^ (cχUpper * γ / K) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  trunc
                    (pairLiftVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        PX N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        PY N γ g) z)) -
                rUpper.avg (fun ξ : Γ => trunc (replUpper ξ))|
              ≤ CζUpper * τ ^ (cζUpper * γ / K) →
            |(marginalLeft (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                  PX N γ f) -
                rUpper.avg (fun ξ : Γ => replUpper ξ 0)| ≤ (ε / 2) / 8 →
            |(marginalRight (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                  PY N γ g) -
                rUpper.avg (fun ξ : Γ => replUpper ξ 1)| ≤ (ε / 2) / 8 →
            rUpper.avg
                (fun ξ : Γ => clamp01 (replUpper ξ 0) * clamp01 (replUpper ξ 1))
              ≤
            stabThrMax₂ ρ
              (rUpper.avg (fun ξ : Γ => clamp01 (replUpper ξ 0)))
              (rUpper.avg (fun ξ : Γ => clamp01 (replUpper ξ 1))) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  truncProd
                    (pairLiftComplementVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        PX N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        PY N γ g) z)) -
                rLower.avg (fun ξ : Γ => truncProd (replLower ξ))|
              ≤ CχLower * τ ^ (cχLower * γ / K) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  trunc
                    (pairLiftComplementVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        PX N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        PY N γ g) z)) -
                rLower.avg (fun ξ : Γ => trunc (replLower ξ))|
              ≤ CζLower * τ ^ (cζLower * γ / K) →
            |(marginalLeft (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                  PX N γ f) -
                rLower.avg (fun ξ : Γ => replLower ξ 0)| ≤ (ε / 2) / 8 →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  1 -
                    pairLiftRight
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        PY N γ g) z) -
                rLower.avg (fun ξ : Γ => replLower ξ 1)| ≤ (ε / 2) / 8 →
            rLower.avg
                (fun ξ : Γ => clamp01 (replLower ξ 0) * clamp01 (replLower ξ 1))
              ≤
            stabThrMax₂ ρ
              (rLower.avg (fun ξ : Γ => clamp01 (replLower ξ 0)))
              (rLower.avg (fun ξ : Γ => clamp01 (replLower ξ 1))) →
            stabThrMin₂ ρ
                ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
                ((marginalRight (pairTensorPrefixMass PXY N)).avg g) - ε
              ≤ pairAvg (pairTensorPrefixMass PXY N) f g ∧
            pairAvg (pairTensorPrefixMass PXY N) f g
              ≤
                stabThrMax₂ ρ
                  ((marginalLeft (pairTensorPrefixMass PXY N)).avg f)
                  ((marginalRight (pairTensorPrefixMass PXY N)).avg g) + ε := by
  rcases
      CompleteFiniteOrthonormalEnsemble.exists_gamma_pairBonamiProductSmoothingError_of_weightedDiagonalProductLaw
        PXY PX PY EX EY w hρ.1.le hρ.2 hε f g hfg Hdiag with
    ⟨γ, hγ0, hγ1, hsmooth⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro rUpper rLower τ K cχUpper CχUpper cζUpper CζUpper
    cχLower CχLower cζLower CζLower hτ0 hcχUpper hCχUpper
    hcζUpper hCζUpper hcχLower hCχLower hcζLower hCζLower hK
    hτχUpper hτζUpper hτχLower hτζLower replUpper replLower
    hmeanF hmeanG hχUpper hζUpperDiff hmeanUpper₀ hmeanUpper₁
    hclampedUpper hχLower hζLowerDiff hmeanLower₀ hmeanLower₁
    hclampedLower
  exact
    pairTwoFunctionTwoSided_of_pairBonamiSmoothing_and_smoothedTruncProduct_separatePowerLawBounds
      PXY PX PY rUpper rLower hρ hε hτ0
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower
      hγ0 hγ1 hK hτχUpper hτζUpper hτχLower hτζLower
      f g replUpper replLower hfg hsmooth
      hmeanF hmeanG hχUpper hζUpperDiff hmeanUpper₀ hmeanUpper₁
      hclampedUpper hχLower hζLowerDiff hmeanLower₀ hmeanLower₁
      hclampedLower

end FiniteProbabilityMass

end

end Invariance.Mossel
