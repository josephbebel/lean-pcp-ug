import Invariance.Mossel.ARIT.StabilityAssembly

/-!
# Austrin–Mossel soundness: Mossel's Theorem 6.6 with constants uniform in the tensor length

`Invariance.Mossel.VectorMultilinearCoefficientModel.aritStability_roleFunctions_exists_constants`
is the quantitative form of Theorem 6.6 of Mossel, *Gaussian bounds for noise correlation of
functions* (products of low-influence functions over pairwise-independent spaces), with its
constants `c, C` chosen *after* the tensor length `n` and the role functions `f`. The
Austrin–Mossel soundness proof (Bhangale–Khot Lemma 6.2) needs `δ` independent of the label-set
size, so it needs the constants chosen before `n` and `f`.

The constants produced in `Invariance.Mossel` already have this property: they come from the
scalar power-law optimisation `smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw`
(depending on `A, K, k` only) and the exponential base `transitionClampProductCjAbsorbBase α _ k`,
which absorbs a polynomial prefactor and the hypercontractivity factor. This file restates the
chain of corollaries leading to Theorem 6.6 with the quantifiers in the uniform order, ending in
`aritStability_roleFunctions_uniform_constants`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open Invariance.Mossel Invariance.Mossel.FiniteProbabilityMass
open Invariance.Mossel.VectorMultilinearCoefficientModel Probability ForMathlib

/-- Constants `c, C > 0`, depending only on `A, K, L, β` and `k`, such that for every tensor
length `n`, model `Q` and pair of ensembles: if the low-degree `truncProd` averages differ by at
most `L * (A^d * τ^β)` and the degree-`> d` variance is at most `exp(-γ d)²`, then the full
`truncProd` averages differ by at most `C * τ^(c γ / K)`. This is
`abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_lowCoeff` with `c, C` chosen before
`n` and `Q`. -/
theorem uniform_powerLaw_of_lowCoeff {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS] {m k : ℕ}
    {A K L β : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hL : 0 ≤ L) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (Q : VectorMultilinearCoefficientModel (n + 1) m k)
        (PR : ℕ → FiniteProbabilityMass ΩR) (PS : ℕ → FiniteProbabilityMass ΩS)
        (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
        (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m),
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
          ≤ L * (A ^ d * τ ^ β) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  rcases smoothedTruncationRawErrorWithCoeffsExponentTailCoeff_le_powerLaw
      (A := A) (K := K) (L := L) (M := 2 * (k : ℝ)) (β := β) hA hK hL
      (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hβ with
    ⟨c, C, hc, hC, hpower⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro n Q PR PS ER ES γ τ hγ0 hγ1 hτ0 hτ1 d hlow htail
  have hend :=
    Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_low_error_add_expTail
      PR PS ER ES d htail hlow
  exact hend.trans (by
    simpa [d, mul_assoc] using hpower γ τ hγ0 hγ1 hτ0 hτ1)

/-- The same bound as `uniform_powerLaw_of_lowCoeff`, with the low-degree hypothesis replaced by a
bound `C₁ * A^d * (τ^{1/2} / λ²)` on the averages of the smoothed approximations
`truncProdSmoothApprox transitionSmoothClamp λ` for every `λ ∈ (0, 1)`. Uniform form of
`abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionSmoothClamp_cj_strictScale`. -/
theorem uniform_powerLaw_of_strictScale {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS] {m k : ℕ}
    {A K C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₁ : 0 ≤ C₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (Q : VectorMultilinearCoefficientModel (n + 1) m k)
        (PR : ℕ → FiniteProbabilityMass ΩR) (PS : ℕ → FiniteProbabilityMass ΩS)
        (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
        (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m),
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam → lam < 1 →
          |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
              (fun x : NonemptyTensorPowerType ΩR n =>
                truncProdSmoothApprox transitionSmoothClamp lam
                  (Q.lowDegreeTensorPrefixEval PR ER d x)) -
            (FiniteProbabilityMass.tensorPrefixMass PS n).avg
              (fun x : NonemptyTensorPowerType ΩS n =>
                truncProdSmoothApprox transitionSmoothClamp lam
                  (Q.lowDegreeTensorPrefixEval PS ES d x))|
            ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  have hL : 0 ≤ 2 * (k : ℝ) + C₁ := by positivity
  rcases uniform_powerLaw_of_lowCoeff (ΩR := ΩR) (ΩS := ΩS) (m := m) (k := k)
      (A := A) (K := K) (L := 2 * (k : ℝ) + C₁)
      (β := 1 / 6) hA hK hL (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro n Q PR PS ER ES γ τ hγ0 hγ1 hτ0 hτhalf d hcj htail
  have hτ1 : τ < 1 := by linarith
  have hlow :
      |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
          (fun x : NonemptyTensorPowerType ΩR n =>
            truncProd (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS n).avg
          (fun x : NonemptyTensorPowerType ΩS n =>
            truncProd (Q.lowDegreeTensorPrefixEval PS ES d x))|
        ≤ (2 * (k : ℝ) + C₁) *
          (A ^ d * τ ^ (1 / 6 : ℝ)) := by
    have h :=
      FiniteProbabilityMass.abs_avg_truncProd_twoMass_le_of_transitionSmoothClamp_cj_strictScale
        (FiniteProbabilityMass.tensorPrefixMass PR n)
        (FiniteProbabilityMass.tensorPrefixMass PS n)
        (fun x : NonemptyTensorPowerType ΩR n =>
          Q.lowDegreeTensorPrefixEval PR ER d x)
        (fun x : NonemptyTensorPowerType ΩS n =>
          Q.lowDegreeTensorPrefixEval PS ES d x)
        (C₁ := C₁) (A := A) (τ := τ)
        (le_of_lt hA) hτ0 hτ1 hcj
    simpa [mul_assoc] using h
  exact hend n Q PR PS ER ES γ τ hγ0 hγ1 hτ0 hτhalf hlow htail

/-- The same bound as `uniform_powerLaw_of_strictScale` for `K` above the logarithm of the
absorbed invariance-principle base, assuming low-degree influences at most `τ`, low-degree
variance at most `1`, and, for each `λ ∈ (0, 1)`, a hybrid chain of one-coordinate replacement
steps between the two smoothed averages. Uniform form of
`abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionClamp_hybridSteps`. -/
theorem uniform_powerLaw_of_hybridSteps {Ω : Type*} [Fintype Ω] {m k : ℕ}
    {α K M₀ M₁ M₂ M₃ : ℝ}
    (Hprofile : SmoothTransitionC3DerivativeBounds M₀ M₁ M₂ M₃)
    (hα0 : 0 < α)
    (hK :
      Real.log
          (transitionClampProductCjAbsorbBase α
            (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k) + 1
        ≤ K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
        (PR PS : ℕ → FiniteProbabilityMass Ω)
        (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
        (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m),
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ i : Fin ((n + 1) + 1), Q.lowDegreeInfluence d i ≤ τ) →
        Q.lowDegreeVariance d ≤ 1 →
        (∀ lam : ℝ, 0 < lam → lam < 1 →
          ∃ E : ℕ → ℝ,
            E 0 =
              (FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
                (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                  truncProdSmoothApprox transitionSmoothClamp lam
                    (Q.lowDegreeTensorPrefixEval PR ER d x)) ∧
            E ((n + 1) + 1) =
              (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
                (fun x : NonemptyTensorPowerType Ω (n + 1) =>
                  truncProdSmoothApprox transitionSmoothClamp lam
                    (Q.lowDegreeTensorPrefixEval PS ES d x)) ∧
            ∀ i : Fin ((n + 1) + 1),
              Nonempty (CJHybridProductSmoothStepData (Ω := Ω) Q d α
                (transitionSmoothClamp lam)
                (E (i : ℕ)) (E ((i : ℕ) + 1)) i)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
            (fun x : NonemptyTensorPowerType Ω (n + 1) =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  let A :=
    transitionClampProductCjAbsorbBase α
      (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k
  have hA : 1 < A := by
    dsimp [A]
    exact one_lt_transitionClampProductCjAbsorbBase α
      (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k
  rcases uniform_powerLaw_of_strictScale (ΩR := Ω) (ΩS := Ω) (m := m) (k := k)
      (A := A) (K := K) (C₁ := 1) hA hK (by norm_num) with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro n Q PR PS ER ES γ τ hγ0 hγ1 hτ0 hτhalf d hsmall hvar Hsteps htail
  refine hend (n + 1) Q PR PS ER ES γ τ hγ0 hγ1 hτ0 hτhalf ?_ htail
  intro lam hlam0 hlam1
  rcases Hsteps lam hlam0 hlam1 with ⟨E, hE0, hEend, Hstep⟩
  let Hstep' : ∀ i : Fin ((n + 1) + 1),
      CJHybridProductSmoothStepData (Ω := Ω) Q d
        α (transitionSmoothClamp lam) (E (i : ℕ)) (E ((i : ℕ) + 1)) i :=
    fun i => Classical.choice (Hstep i)
  have h :=
    Q.cjProductTransitionClampEndpointError_le_absorbed_of_profileBounds_hybridStepData
      (Ω := Ω) Hprofile E hα0 hlam0 hlam1 hsmall hvar Hstep'
  calc
    |(FiniteProbabilityMass.tensorPrefixMass PR (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProdSmoothApprox transitionSmoothClamp lam
              (Q.lowDegreeTensorPrefixEval PR ER d x)) -
        (FiniteProbabilityMass.tensorPrefixMass PS (n + 1)).avg
          (fun x : NonemptyTensorPowerType Ω (n + 1) =>
            truncProdSmoothApprox transitionSmoothClamp lam
              (Q.lowDegreeTensorPrefixEval PS ES d x))|
        = |E 0 - E ((n + 1) + 1)| := by
          rw [← hE0, ← hEend]
    _ ≤ A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := h
    _ = 1 * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ) := by ring

/-- Uniform form of the `χ = truncProd` half of `smoothedTheorem_orderedHybrid_exists_constants`:
the threshold `K₀` and the constants `c, C` depend only on `α` and the output arity `k`. -/
theorem uniform_smoothedTheorem_orderedHybrid {Ω : Type*} [Fintype Ω] {m k : ℕ}
    {α : ℝ} (hα0 : 0 < α) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K →
      ∃ c C : ℝ,
        ∀ (n : ℕ) (Q : VectorMultilinearCoefficientModel ((n + 1) + 1) m k)
          (PR PS : ℕ → FiniteProbabilityMass Ω)
          (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
          (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m),
          (∀ i : ℕ, Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α) →
          (∀ i : ℕ, Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α) →
          (∀ i : Fin ((n + 1) + 1),
            DegreeTwoMomentMatch (PR i) (PS i) (ER i).basis (ES i).basis) →
          OrderedHybridProductSmoothedEndpoint Q PR PS ER ES K c C := by
  rcases exists_smoothTransitionC3DerivativeBounds with
    ⟨M₀, M₁, M₂, M₃, Hprofile⟩
  let Kχ : ℝ :=
    Real.log
        (transitionClampProductCjAbsorbBase α
          (transitionClampProductLineConstant M₀ M₁ M₂ M₃) k) + 1
  refine ⟨Kχ, ?_⟩
  intro K hK
  rcases uniform_powerLaw_of_hybridSteps (Ω := Ω) (m := m) (k := k) Hprofile hα0 hK with
    ⟨c, C, hc, hC, hend⟩
  refine ⟨c, C, ?_⟩
  intro n Q PR PS ER ES hatomR hatomS hmatch
  refine ⟨hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτhalf d hsmall hvar htail
  exact hend n Q PR PS ER ES γ τ hγ0 hγ1 hτ0 hτhalf hsmall hvar
    (fun lam _hlam0 _hlam1 =>
      exists_orderedHybridTransitionClampStepData_chain Q PR PS ER ES d α lam
        hatomR hatomS hmatch)
    htail

/-- **Uniform quantitative Theorem 6.6 of Mossel for `[0,1]`-valued role functions.**  As
`aritStability_roleFunctions_exists_constants`, but `K₀, c, C` are chosen before the tensor
length `n` and the role functions `f`: for `[0,1]`-valued `f` whose summed low-degree influences
are at most `τ`, summed low-degree variance at most `1` and summed degree-`> d` variance at most
`exp(-γ d)²`, the expectation of `∏ᵢ fᵢ` under the pairwise-independent distribution differs from
the product of the marginal expectations by at most `C * τ^(c γ / K)`. -/
theorem aritStability_roleFunctions_uniform_constants
    {I Omega : Type*} [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M k : Nat}
    (Pseq : Nat -> FiniteProbabilityMass (I -> Omega))
    (E : forall t : Nat, forall i : I,
      CompleteFiniteOrthonormalEnsemble (coordinateMarginal (Pseq t) i) m)
    (hpair : forall t : Nat, forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass (Pseq t) i j))
    (role : Fin k ≃ I)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none)
    {alpha : Real}
    (hatomSource : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast (Pseq t) alpha)
    (hatomTarget : forall t : Nat,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (piProductMass (fun i : I => coordinateMarginal (Pseq t) i)) alpha)
    (halpha : 0 < alpha) :
    ∃ K0 : Real, forall K : Real, K0 <= K ->
      ∃ c C : Real,
        0 < c ∧ 0 < C ∧
        ∀ (n : ℕ) (f : I -> NonemptyTensorPowerType Omega (n + 1) -> Real),
          (forall i y, 0 <= f i y ∧ f i y <= 1) →
          forall gamma tau : Real,
            0 < gamma ->
            gamma < 1 ->
            0 < tau ->
            tau < 1 / 2 ->
            let d := smoothedTruncationPowerDegree c K tau
            (forall t : Fin ((n + 1) + 1),
              (∑ j : Fin k,
                (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                  (fun s => E s (role j)) (n + 1)
                  (f (role j))).lowDegreeInfluence d t) <= tau) ->
            (∑ j : Fin k,
              (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                (fun s => E s (role j)) (n + 1)
                (f (role j))).lowDegreeVariance d) <= 1 ->
            (∑ j : Fin k,
              (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
                (fun s => E s (role j)) (n + 1)
                (f (role j))).highDegreeVariance d) <=
                (Real.exp (-gamma * d)) ^ (2 : Nat) ->
            |(tensorPrefixMass Pseq (n + 1)).avg
                (fun x => ∏ i : I,
                  f i (tensorRoleProjection i (n + 1) x)) -
              ∏ i : I,
                (tensorPrefixMass
                  (fun t => coordinateMarginal (Pseq t) i) (n + 1)).avg
                  (f i)|
              <= C * tau ^ (c * gamma / K) := by
  rcases uniform_smoothedTheorem_orderedHybrid (Ω := I -> Omega) (m := M) (k := k) halpha with
    ⟨K0, hK0⟩
  refine ⟨K0, ?_⟩
  intro K hK
  rcases hK0 K hK with ⟨c, C, Hall⟩
  -- positivity of the constants, read off from the endpoint at a trivial instance
  have hpos : 0 < c ∧ 0 < C := by
    have H := Hall 0
      (roleCoefficientModel E role (fun _ _ => (0 : ℝ)) decode) Pseq
      (fun t => piProductMass (fun i : I => coordinateMarginal (Pseq t) i))
      (fun t => pairwiseIndependentRoleEnsemble (Pseq t)
        (fun i => (E t i).ensemble) (hpair t) decode hzero)
      (fun t => piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
        (fun i => (E t i).ensemble) decode hzero)
      hatomSource hatomTarget
      (fun t => degreeTwoMomentMatch_pairwiseIndependent_to_piProduct
        (Pseq t) (fun i => (E t i).ensemble) (hpair t) decode hzero)
    exact ⟨H.1, H.2.1⟩
  refine ⟨c, C, hpos.1, hpos.2, ?_⟩
  intro n f hf
  have H := Hall n (roleCoefficientModel E role f decode) Pseq
      (fun t => piProductMass (fun i : I => coordinateMarginal (Pseq t) i))
      (fun t => pairwiseIndependentRoleEnsemble (Pseq t)
        (fun i => (E t i).ensemble) (hpair t) decode hzero)
      (fun t => piProductRoleEnsemble (fun i : I => coordinateMarginal (Pseq t) i)
        (fun i => (E t i).ensemble) decode hzero)
      hatomSource hatomTarget
      (fun t => degreeTwoMomentMatch_pairwiseIndependent_to_piProduct
        (Pseq t) (fun i => (E t i).ensemble) (hpair t) decode hzero)
  have Hrole := roleFunctionProductSmoothedEndpoint_of_orderedHybrid_of_mem_Icc
    Pseq E hpair role f hf decode hzero K c C H
  dsimp only at Hrole
  rcases Hrole with ⟨_hc, _hC, Hrole⟩
  intro gamma tau hgamma0 hgamma1 htau0 htauhalf
  dsimp only
  intro hsmall hvar htail
  apply Hrole gamma tau hgamma0 hgamma1 htau0 htauhalf
  · intro t
    rw [roleCoefficientModel_lowDegreeInfluence E role f decode hzero]
    exact hsmall t
  · rw [roleCoefficientModel_lowDegreeVariance E role f decode hzero]
    exact hvar
  · rw [roleCoefficientModel_highDegreeVariance E role f decode hzero]
    exact htail

end Hardness.BhangaleKhot.AMSoundness
