import Invariance.Mossel.MIST.Pair.FinalAssembly
import Invariance.Mossel.MIST.FinitePrefixVariance

/-!
# Mean preservation for left/right Bonami smoothing

This file proves the mean-preservation part of the left/right Bonami smoothing step in the proof
of Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of
functions*. Tensor-prefix Bonami smoothing is a product of one-coordinate Markov averaging
operators, so it preserves the product expectation. Applied to the two marginals of a correlated
tensor prefix, this gives the mean identities used in the final transfer of the MIST proof.
-/

namespace Invariance.Mossel

open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω X Y Γ : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Γ]

/--
Tensor-prefix Bonami smoothing preserves product expectation.

This is the finite product version of the mean-preservation step in
Mossel's Theorem 6.3.
-/
theorem avg_tensorPrefixOp_bonamiNoiseOperator
    (prob : ℕ → FiniteProbabilityMass Ω) (η : ℝ)
    (N : ℕ) (f : NonemptyTensorPowerType Ω N → ℝ) :
    (tensorPrefixMass prob N).avg
        (tensorPrefixOp (fun i : ℕ => bonamiNoiseOperator (prob i) η) N f)
      =
    (tensorPrefixMass prob N).avg f := by
  induction N generalizing prob with
  | zero =>
      change (prob 0).avg (bonamiNoiseOperator (prob 0) η f) = (prob 0).avg f
      exact avg_bonamiNoiseOperator (prob 0) η f
  | succ N ih =>
      let Ptail : ℕ → FiniteProbabilityMass Ω := fun i : ℕ => prob (i + 1)
      let Ttail : ℕ → (Ω → ℝ) → Ω → ℝ :=
        fun i : ℕ => bonamiNoiseOperator (Ptail i) η
      let tailMass := tensorPrefixMass Ptail N
      let tailOp := tensorPrefixOp Ttail N
      let Ftail :
          Ω → NonemptyTensorPowerType Ω N → ℝ :=
        fun x y => f (x, y)
      let TailEval :
          Ω → NonemptyTensorPowerType Ω N → ℝ :=
        fun x y => tailOp (Ftail x) y
      have hhead :
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N =>
                bonamiNoiseOperator (prob 0) η
                  (fun x : Ω => TailEval x z.2) z.1)
            =
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => TailEval z.1 z.2) := by
        calc
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N =>
                bonamiNoiseOperator (prob 0) η
                  (fun x : Ω => TailEval x z.2) z.1)
              =
            tailMass.avg
              (fun y : NonemptyTensorPowerType Ω N =>
                (prob 0).avg
                  (fun x : Ω =>
                    bonamiNoiseOperator (prob 0) η
                      (fun x' : Ω => TailEval x' y) x)) := by
              exact Probability.FiniteProbabilityMass.prod_avg_swap
                (prob 0) tailMass
                (fun x : Ω => fun y : NonemptyTensorPowerType Ω N =>
                  bonamiNoiseOperator (prob 0) η
                    (fun x' : Ω => TailEval x' y) x)
          _ =
            tailMass.avg
              (fun y : NonemptyTensorPowerType Ω N =>
                (prob 0).avg (fun x : Ω => TailEval x y)) := by
              congr 1
              funext y
              exact avg_bonamiNoiseOperator (prob 0) η
                (fun x : Ω => TailEval x y)
          _ =
            ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => TailEval z.1 z.2) := by
              rw [Probability.FiniteProbabilityMass.prod_avg_swap]
      have htail :
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => TailEval z.1 z.2)
            =
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => f z) := by
        calc
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => TailEval z.1 z.2)
              =
            (prob 0).avg
              (fun x : Ω => tailMass.avg (fun y => TailEval x y)) := by
              rw [Probability.FiniteProbabilityMass.prod_avg]
          _ =
            (prob 0).avg
              (fun x : Ω => tailMass.avg (fun y => Ftail x y)) := by
              congr 1
              funext x
              exact ih Ptail (Ftail x)
          _ =
            ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => f z) := by
              exact (Probability.FiniteProbabilityMass.prod_avg
                (prob 0) tailMass
                (fun x : Ω => fun y : NonemptyTensorPowerType Ω N =>
                  Ftail x y)).symm
      calc
        (tensorPrefixMass prob (N + 1)).avg
            (tensorPrefixOp (fun i : ℕ => bonamiNoiseOperator (prob i) η)
              (N + 1) f)
            =
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N =>
                bonamiNoiseOperator (prob 0) η
                  (fun x : Ω => TailEval x z.2) z.1) := by
              rfl
        _ =
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => TailEval z.1 z.2) :=
          hhead
        _ =
          ((prob 0).prod tailMass).avg
              (fun z : Ω × NonemptyTensorPowerType Ω N => f z) :=
          htail
        _ =
          (tensorPrefixMass prob (N + 1)).avg f := by
          rfl

/--
The left Bonami smoothing of the pair source preserves the mean of `f` under the left marginal.
-/
theorem avg_pairBonamiSmoothedLeft_eq_marginalLeft_avg
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ) :
    (marginalLeft (pairTensorPrefixMass PXY N)).avg
        (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
          (fun i : ℕ => marginalLeft (PXY i)) N γ f)
      =
    (marginalLeft (pairTensorPrefixMass PXY N)).avg f := by
  let PX : ℕ → FiniteProbabilityMass X :=
    fun i : ℕ => marginalLeft (PXY i)
  calc
    (marginalLeft (pairTensorPrefixMass PXY N)).avg
        (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
          (fun i : ℕ => marginalLeft (PXY i)) N γ f)
        =
      (tensorPrefixMass PX N).avg
        (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
          PX N γ f) := by
          rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]
    _ =
      (tensorPrefixMass PX N).avg f := by
          simpa [PX, CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft]
            using avg_tensorPrefixOp_bonamiNoiseOperator PX (1 - γ) N f
    _ =
      (marginalLeft (pairTensorPrefixMass PXY N)).avg f := by
          rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]

/--
The right Bonami smoothing of the pair source preserves the mean of `g` under the right marginal.
-/
theorem avg_pairBonamiSmoothedRight_eq_marginalRight_avg
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) (N : ℕ) (γ : ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    (marginalRight (pairTensorPrefixMass PXY N)).avg
        (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
          (fun i : ℕ => marginalRight (PXY i)) N γ g)
      =
    (marginalRight (pairTensorPrefixMass PXY N)).avg g := by
  let PY : ℕ → FiniteProbabilityMass Y :=
    fun i : ℕ => marginalRight (PXY i)
  calc
    (marginalRight (pairTensorPrefixMass PXY N)).avg
        (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
          (fun i : ℕ => marginalRight (PXY i)) N γ g)
        =
      (tensorPrefixMass PY N).avg
        (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
          PY N γ g) := by
          rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]
    _ =
      (tensorPrefixMass PY N).avg g := by
          simpa [PY, CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight]
            using avg_tensorPrefixOp_bonamiNoiseOperator PY (1 - γ) N g
    _ =
      (marginalRight (pairTensorPrefixMass PXY N)).avg g := by
          rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]

/--
The weighted diagonal left/right MIST transfer with the smoothing operators built from the two
marginals of the correlated source.

Given the weighted diagonal product law `Hdiag` for `(f, g)`, there is a Bonami parameter
`0 < γ < 1` such that the two-sided conclusion of Mossel's Theorem 6.3 follows from the `χ`/`ζ`
replacement estimates and the clamped Borell bounds for the replacement laws `rUpper`, `rLower`.
Because the smoothing uses the marginals, mean preservation follows from
`avg_pairBonamiSmoothedLeft_eq_marginalLeft_avg` and its right analogue and is not a hypothesis.
-/
theorem exists_gamma_pairTwoFunctionTwoSided_of_marginalWeightedDiagonalProductLaw_and_smoothedTruncProduct
    {m N : ℕ}
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    {ρ ε : ℝ} (w : MultiIndex (N + 1) m → ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hε : 0 < ε)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hfg : CompleteFiniteOrthonormalEnsemble.PairFunctionsMemIccLeftRight f g)
    (Hdiag :
      CompleteFiniteOrthonormalEnsemble.PairBonamiWeightedDiagonalProductLaw
        PXY (fun i : ℕ => marginalLeft (PXY i))
          (fun i : ℕ => marginalRight (PXY i)) EX EY N ρ w f g) :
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
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  truncProd
                    (pairLiftVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rUpper.avg (fun ξ : Γ => truncProd (replUpper ξ))|
              ≤ CχUpper * τ ^ (cχUpper * γ / K) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  trunc
                    (pairLiftVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rUpper.avg (fun ξ : Γ => trunc (replUpper ξ))|
              ≤ CζUpper * τ ^ (cζUpper * γ / K) →
            |(marginalLeft (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f) -
                rUpper.avg (fun ξ : Γ => replUpper ξ 0)| ≤ (ε / 2) / 8 →
            |(marginalRight (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                  (fun i : ℕ => marginalRight (PXY i)) N γ g) -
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
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rLower.avg (fun ξ : Γ => truncProd (replLower ξ))|
              ≤ CχLower * τ ^ (cχLower * γ / K) →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  trunc
                    (pairLiftComplementVector
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                        (fun i : ℕ => marginalLeft (PXY i)) N γ f)
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z)) -
                rLower.avg (fun ξ : Γ => trunc (replLower ξ))|
              ≤ CζLower * τ ^ (cζLower * γ / K) →
            |(marginalLeft (pairTensorPrefixMass PXY N)).avg
                (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedLeft
                  (fun i : ℕ => marginalLeft (PXY i)) N γ f) -
                rLower.avg (fun ξ : Γ => replLower ξ 0)| ≤ (ε / 2) / 8 →
            |(pairTensorPrefixMass PXY N).avg
                (fun z =>
                  1 -
                    pairLiftRight
                      (CompleteFiniteOrthonormalEnsemble.pairBonamiSmoothedRight
                        (fun i : ℕ => marginalRight (PXY i)) N γ g) z) -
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
      exists_gamma_pairTwoFunctionTwoSided_of_weightedDiagonalProductLaw_and_smoothedTruncProduct
        (X := X) (Y := Y) (Γ := Γ) (m := m) (N := N)
        PXY (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i)) EX EY w hρ hε f g hfg Hdiag with
    ⟨γ, hγ0, hγ1, hcore⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  intro rUpper rLower τ K cχUpper CχUpper cζUpper CζUpper
    cχLower CχLower cζLower CζLower hτ0 hcχUpper hCχUpper
    hcζUpper hCζUpper hcχLower hCχLower hcζLower hCζLower hK
    hτχUpper hτζUpper hτχLower hτζLower replUpper replLower
    hχUpper hζUpperDiff hmeanUpper₀ hmeanUpper₁ hclampedUpper
    hχLower hζLowerDiff hmeanLower₀ hmeanLower₁ hclampedLower
  exact
    hcore rUpper rLower hτ0
      hcχUpper hCχUpper hcζUpper hCζUpper
      hcχLower hCχLower hcζLower hCζLower hK
      hτχUpper hτζUpper hτχLower hτζLower replUpper replLower
      (avg_pairBonamiSmoothedLeft_eq_marginalLeft_avg PXY N γ f)
      (avg_pairBonamiSmoothedRight_eq_marginalRight_avg PXY N γ g)
      hχUpper hζUpperDiff hmeanUpper₀ hmeanUpper₁ hclampedUpper
      hχLower hζLowerDiff hmeanLower₀ hmeanLower₁ hclampedLower

end FiniteProbabilityMass

end

end Invariance.Mossel
