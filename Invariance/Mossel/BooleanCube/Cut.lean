import Boolean.Noise.Cut
import Invariance.Mossel.BooleanCube.Coefficients

/-!
# Gaussian bounds for Boolean noise and cuts

Mossel's two-function theorem applies to the Boolean flip kernel with
either sign of the correlation. The Gaussian extremal parameter is the
absolute correlation and the influence threshold is uniform in the
number of bits.

[Mossel]: https://arxiv.org/abs/math/0703683
-/

namespace Invariance.Mossel.BooleanNoise

open Boolean.Cube Invariance.Mossel.FiniteProbabilityMass
open Probability (FiniteProbabilityMass)
open CompleteFiniteOrthonormalEnsemble

noncomputable section

local notation "cubeEquiv" => nonemptyTensorPowerFinEquiv Bool

/-- Mossel's two-function bounds for ordinary Boolean noise and the Walsh
low-degree influence. The threshold is chosen before the cube dimension. -/
theorem exists_noisePairExpectation_product_bounds
    (ρ ε : ℝ) (hρ : |ρ| < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (n : ℕ) (f g : Ω (Fin (n + 1)) → ℝ),
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ y, 0 ≤ g y ∧ g y ≤ 1) →
        (∀ i, max
          (walshLowDegreeInfluence f (mistPaperLowDegreeCutoff ((1 - |ρ|) / 4) τ) i)
          (walshLowDegreeInfluence g (mistPaperLowDegreeCutoff ((1 - |ρ|) / 4) τ) i) ≤ τ) →
        stabThrMin₂ |ρ| (avg f) (avg g) - ε ≤
            noisePairExpectation ρ (fun x y => f x * g y) ∧
          noisePairExpectation ρ (fun x y => f x * g y) ≤
            stabThrMax₂ |ρ| (avg f) (avg g) + ε := by
  let P : ℕ → FiniteProbabilityMass (Bool × Bool) := fun _ => bitPairMass ρ hρ.le
  have hL (i : ℕ) (b : Bool) : (paperLeftMarginalSeq P i).weight b = 1 / 2 :=
    bitPairMass_left_weight ρ hρ.le b
  have hR (i : ℕ) (b : Bool) : (paperRightMarginalSeq P i).weight b = 1 / 2 :=
    bitPairMass_right_weight ρ hρ.le b
  let EX := fun i => bitEnsemble (paperLeftMarginalSeq P i) (hL i)
  let EY := fun i => bitEnsemble (paperRightMarginalSeq P i) (hR i)
  obtain ⟨_, _, hMIST, _⟩ :=
    mossel_thm_MIST_paper_final_uniformPrefix (X := Bool) (Y := Bool) (m := 1)
  obtain ⟨τ, ht0, ht1, ht⟩ := hMIST P EX EY
    (α := (1 - |ρ|) / 4) (ρ := |ρ|) (ε := ε)
    (by linarith) (by linarith [abs_nonneg ρ]) (abs_nonneg ρ) hρ hε
    (fun _ => bitPairMass_atomLower ρ hρ.le) (fun _ => bitPairMass_maxCorrelation ρ hρ.le)
  refine ⟨τ, ht0, ht1, fun n f g hf hg hInf => ?_⟩
  let F := f ∘ cubeEquiv n
  let G := g ∘ cubeEquiv n
  have htInf : MistPaperLowDegreeInfluence P EX EY n ((1 - |ρ|) / 4) τ F G := by
    intro i
    change max ((prefixCoefficientModel EX n F).lowDegreeInfluence _ i)
      ((prefixCoefficientModel EY n G).lowDegreeInfluence _ i) ≤ τ
    rw [prefixCoefficientModel_lowDegreeInfluence_eq _ hL,
      prefixCoefficientModel_lowDegreeInfluence_eq _ hR]
    exact hInf i
  have h := ht n F G ⟨fun x => hf (cubeEquiv n x), fun y => hg (cubeEquiv n y)⟩ htInf
  have hleft : (marginalLeft (mistPaperPairSource P n)).avg F = avg f := by
    rw [marginalLeft_avg]
    change (pairTensorPrefixMass (fun _ => bitPairMass ρ hρ.le) n).avg
      (fun p => f (cubeEquiv n p.1)) = _
    rw [bitPairPrefix_avg_eq_noisePairExpectation ρ hρ.le n (fun x _ => f x),
      noisePairExpectation_left]
  have hright : (marginalRight (mistPaperPairSource P n)).avg G = avg g := by
    rw [marginalRight_avg]
    change (pairTensorPrefixMass (fun _ => bitPairMass ρ hρ.le) n).avg
      (fun p => g (cubeEquiv n p.2)) = _
    rw [bitPairPrefix_avg_eq_noisePairExpectation ρ hρ.le n (fun _ y => g y),
      noisePairExpectation_right]
  have hpair : pairAvg (mistPaperPairSource P n) F G =
      noisePairExpectation ρ (fun x y => f x * g y) :=
    bitPairPrefix_avg_eq_noisePairExpectation ρ hρ.le n (fun x y => f x * g y)
  unfold MistPaperTwoFunctionConclusion at h
  rwa [hleft, hright, hpair] at h

/-- The cut indicator is the sum of the two bit values minus twice
their product. -/
theorem noiseCutProbability_eq_marginal_means_sub_product
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (f g : Ω ι → Bool) :
    noiseCutProbability ρ f g = avg (fun x => ((f x).toNat : ℝ)) +
      avg (fun y => ((g y).toNat : ℝ)) -
      2 * noisePairExpectation ρ (fun x y => ((f x).toNat : ℝ) * (g y).toNat) := by
  have h : (fun x y => if f x ≠ g y then (1 : ℝ) else 0) =
      fun x y => (-2 : ℝ) * (((f x).toNat : ℝ) * (g y).toNat) +
        (1 * ((f x).toNat : ℝ) + (g y).toNat) := by
    funext x y
    cases hx : f x <;> cases hy : g y <;> norm_num [hx, hy, Bool.toNat]
  rw [noiseCutProbability, h, noisePairExpectation_linear, noisePairExpectation_linear,
    noisePairExpectation_left, noisePairExpectation_right]
  ring

/-- Two-sided Gaussian bounds for the probability that two Boolean
functions differ on a correlated pair. -/
theorem exists_noiseCutProbability_bounds (ρ ε : ℝ) (hρ : |ρ| < 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      ∀ (n : ℕ) (f g : Ω (Fin (n + 1)) → Bool),
        let F : Ω (Fin (n + 1)) → ℝ := fun x => (f x).toNat
        let G : Ω (Fin (n + 1)) → ℝ := fun y => (g y).toNat
        (∀ i, max
          (walshLowDegreeInfluence F (mistPaperLowDegreeCutoff ((1 - |ρ|) / 4) τ) i)
          (walshLowDegreeInfluence G (mistPaperLowDegreeCutoff ((1 - |ρ|) / 4) τ) i) ≤ τ) →
        avg F + avg G - 2 * stabThrMax₂ |ρ| (avg F) (avg G) - ε ≤ noiseCutProbability ρ f g ∧
          noiseCutProbability ρ f g ≤
            avg F + avg G - 2 * stabThrMin₂ |ρ| (avg F) (avg G) + ε := by
  obtain ⟨τ, ht0, ht1, h⟩ := exists_noisePairExpectation_product_bounds ρ (ε / 2) hρ (by positivity)
  refine ⟨τ, ht0, ht1, fun n f g => ?_⟩
  dsimp only
  intro hInf
  have hf (x : Ω (Fin (n + 1))) : 0 ≤ ((f x).toNat : ℝ) ∧ ((f x).toNat : ℝ) ≤ 1 := by
    cases hx : f x <;> norm_num [hx, Bool.toNat]
  have hg (y : Ω (Fin (n + 1))) : 0 ≤ ((g y).toNat : ℝ) ∧ ((g y).toNat : ℝ) ≤ 1 := by
    cases hy : g y <;> norm_num [hy, Bool.toNat]
  have hprod := h n _ _ hf hg hInf
  rw [noiseCutProbability_eq_marginal_means_sub_product]
  constructor
  · linarith [hprod.2]
  · linarith [hprod.1]

end

end Invariance.Mossel.BooleanNoise
