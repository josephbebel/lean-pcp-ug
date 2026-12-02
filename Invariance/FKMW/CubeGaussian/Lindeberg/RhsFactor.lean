import Invariance.FKMW.CubeGaussian.Swap.Basic
import Invariance.FKMW.CubeGaussian.RhsFactorization
import Invariance.FKMW.CubeGaussian.Lindeberg.Measurability
open Finset

/-!
# Factorization of the Lindeberg right-hand side

In the Lindeberg hybrid `Z_s = replaceOn (X n p0) (Y n) s` on the product space `Ω n`, write a
multilinear polynomial as `A + x_k · B` along coordinate `k` (`Lindeberg.polySplitA`,
`Lindeberg.polySplitB`). For `k ∉ s`, the factor `B` evaluated at `Z_s` depends only on the
coordinates other than `k`, so it is independent of `Z_s(k)` and

  ∫ |B(Z_s)|³ · |Z_s(k)|³ dμ = (∫ |B(Z_s)|³ dμ) · (∫ |Z_s(k)|³ dμ).

This is the step of the cube-to-Gaussian invariance argument of Filmus–Kindler–Mossel–Wimmer
(*Invariance principle on the slice*) that precedes the hypercontractive bound on `B`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ} {p0 : ℝ} {s : Finset (Fin n)} {k : Fin n}

/-- For `k ∉ s`, the swapped coordinate `Z_s(k)` is independent of `polySplitB poly k` evaluated
at `Z_s`. -/
lemma indep_replaceOn_coord_polySplitB (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (poly : MultilinearPoly n) (hk : k ∉ s) :
    IndepFun
      (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      (μΩ (n := n) p0) := by
  classical
  -- Start from the independence of the swapped coordinate from the pair `(polySplitA, polySplitB)`.
  have hind_pair :=
    indep_replaceOn_coord_polySplits (n := n) (p0 := p0) hp0 hp1 (p := poly) (k := k) (s := s) hk
  -- Project out the second component (`polySplitB`) using `IndepFun.comp`.
  have := ProbabilityTheory.IndepFun.comp (μ := μΩ (n := n) p0) hind_pair measurable_id measurable_snd
  simpa [Function.comp_def] using this

/-- For `k ∉ s`, the expectation of `|polySplitB poly k (Z_s)|³ · |Z_s(k)|³` is the product of the
two expectations. -/
lemma integral_abs_polySplitB_pow_three_mul_abs_coord_pow_three_eq_mul
    (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (poly : MultilinearPoly n) (hk : k ∉ s) :
    (∫ ω : Ω n,
        (|Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) *
          (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
        ∂(μΩ (n := n) p0)) =
      (∫ ω : Ω n,
          (|Lindeberg.polySplitB poly k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) *
        (∫ ω : Ω n, (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
          ∂(μΩ (n := n) p0)) := by
  classical
  have hind0 := indep_replaceOn_coord_polySplitB (n := n) (p0 := p0) (s := s) (k := k)
    hp0 hp1 poly hk
  -- Upgrade independence to the `|·|^3` functions.
  have hφ := lindeberg_measurable_abs_pow_three
  have hind : (fun ω : Ω n =>
      (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))) ⟂ᵢ[μΩ (n := n) p0]
      (fun ω : Ω n =>
        (|Lindeberg.polySplitB poly k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) := by
    simpa [Function.comp_def] using (IndepFun.comp (μ := μΩ (n := n) p0) hind0 hφ hφ)
  have hmeas1 :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          |Lindeberg.polySplitB poly k
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
        (μΩ (n := n) p0) := by
    exact lindeberg_aestronglyMeasurable_abs_polySplitB_pow_three_replaceOn
      (n := n) (p0 := p0) (s := s) (k := k) poly
  have hmeas2 :
      AEStronglyMeasurable
        (fun ω : Ω n =>
          |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
        (μΩ (n := n) p0) := by
    exact lindeberg_aestronglyMeasurable_abs_replaceOn_pow_three
      (n := n) (p0 := p0) (s := s) k
  have hind' :
      (fun ω : Ω n =>
          |Lindeberg.polySplitB poly k
              (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) ⟂ᵢ[μΩ (n := n) p0]
        (fun ω : Ω n =>
          |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) := by
    simpa using hind.symm
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (hind'.integral_fun_mul_eq_mul_integral (μ := μΩ (n := n) p0)
      (X := fun ω : Ω n =>
        |Lindeberg.polySplitB poly k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))
      (Y := fun ω : Ω n =>
        |LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ))
      hmeas1 hmeas2)

end CubeGaussian

end

end Invariance.FKMW
