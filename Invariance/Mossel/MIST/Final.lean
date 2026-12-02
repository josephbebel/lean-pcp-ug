import Invariance.Mossel.MIST.ExplicitTau

/-!
# Final form of Mossel's two-function MIST theorem

This file states the finite-prefix two-function form of Theorem 6.3 (Majority Is Stablest, MIST)
of Mossel, *Gaussian bounds for noise correlation of functions*, with the threshold uniform in the
prefix length:

* for every `ε > 0`, there is a uniform threshold `0 < τ < 1/2`;
* in the small-error range `0 < ε ≤ 1/2`, the threshold can be taken to be the power form
  `mistPaperExplicitTau` displayed in Theorem 6.3.

How the displayed formula behaves for large `ε` is recorded in the component's `ERRATA.md`
(entry E138).
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {m : ℕ}

/--
The finite-prefix form of Mossel's Theorem 6.3, for `0 < α ≤ 1/2` and `0 ≤ ρ < 1`.

The first conjunct is the existential statement: for every `ε > 0` there is `0 < τ < 1/2` such
that `MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ` holds for all prefix lengths. The
second conjunct takes `τ` to be the paper's displayed threshold `mistPaperExplicitTau Cₘ α ρ ε`,
in the small-error range `0 < ε ≤ 1/2`, where that expression has the intended sign and is less
than `1/2`.
-/
theorem mossel_thm_MIST_paper_final_uniformPrefix :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
      (∀ (PXY : ℕ → FiniteProbabilityMass (X × Y))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) m)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) m)
        {α ρ ε : ℝ},
        0 < α →
        α ≤ 1 / 2 →
        0 ≤ ρ →
        ρ < 1 →
        0 < ε →
        (∀ i : ℕ,
          FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
            MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ) ∧
      (∀ (PXY : ℕ → FiniteProbabilityMass (X × Y))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) m)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) m)
        {α ρ ε : ℝ},
        0 < α →
        α ≤ 1 / 2 →
        0 ≤ ρ →
        ρ < 1 →
        0 < ε →
        ε ≤ 1 / 2 →
        (∀ i : ℕ,
          FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          let τ : ℝ := mistPaperExplicitTau Cₘ α ρ ε
          0 < τ ∧ τ < 1 / 2 ∧
            MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ) := by
  rcases
      exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix_explicitTau with
    ⟨Cₘ, hCₘ, hExplicit⟩
  refine ⟨Cₘ, hCₘ, ?_, ?_⟩
  · intro PXY EX EY α ρ ε hα0 hαhalf hρ0 hρ1 hε0 hatom hmax
    exact
      mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
        PXY EX EY hα0 hαhalf hρ0 hρ1 hε0 hatom hmax
  · intro PXY EX EY α ρ ε hα0 hαhalf hρ0 hρ1 hε0 hεhalf hatom hmax
    exact
      hExplicit PXY EX EY hα0 hαhalf hρ0 hρ1 hε0 hεhalf hatom hmax

/--
The form of Mossel's Theorem 6.3 for all finite sources.

The same statement as `mossel_thm_MIST_paper_final_uniformPrefix`, except that the constant `Cₘ`
of the displayed threshold is chosen before the finite alphabets, the ensemble dimension and the
correlated product-source sequence. Applications of the theorem to families of sources need this
quantifier order.
-/
theorem mossel_thm_MIST_paper_final_allFiniteSources :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
      (∀ {Xsrc Ysrc : Type*} [Fintype Xsrc] [Fintype Ysrc] {msrc : ℕ}
        (PXY : ℕ → FiniteProbabilityMass (Xsrc × Ysrc))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) msrc)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) msrc)
        {α ρ ε : ℝ},
        0 < α →
        α ≤ 1 / 2 →
        0 ≤ ρ →
        ρ < 1 →
        0 < ε →
        (∀ i : ℕ,
          FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
            MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ) ∧
      (∀ {Xsrc Ysrc : Type*} [Fintype Xsrc] [Fintype Ysrc] {msrc : ℕ}
        (PXY : ℕ → FiniteProbabilityMass (Xsrc × Ysrc))
        (EX : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperLeftMarginalSeq PXY i) msrc)
        (EY : ∀ i : ℕ,
          CompleteFiniteOrthonormalEnsemble
            (paperRightMarginalSeq PXY i) msrc)
        {α ρ ε : ℝ},
        0 < α →
        α ≤ 1 / 2 →
        0 ≤ ρ →
        ρ < 1 →
        0 < ε →
        ε ≤ 1 / 2 →
        (∀ i : ℕ,
          FiniteProbabilityMass.nonzeroAtomMassAtLeast (PXY i) α) →
        (∀ i : ℕ, FiniteProbabilityMass.maxCorrelationAtMost (PXY i) ρ) →
          let τ : ℝ := mistPaperExplicitTau Cₘ α ρ ε
          0 < τ ∧ τ < 1 / 2 ∧
            MistPaperUniformTwoFunctionConclusion PXY EX EY α ρ ε τ) := by
  rcases
      exists_constant_mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix_explicitTau with
    ⟨Cₘ, hCₘ, hExplicit⟩
  refine ⟨Cₘ, hCₘ, ?_, ?_⟩
  · intro Xsrc Ysrc _instX _instY msrc PXY EX EY α ρ ε
      hα0 hαhalf hρ0 hρ1 hε0 hatom hmax
    let := Classical.decEq Xsrc
    let := Classical.decEq Ysrc
    exact
      mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
        PXY EX EY hα0 hαhalf hρ0 hρ1 hε0 hatom hmax
  · intro Xsrc Ysrc _instX _instY msrc PXY EX EY α ρ ε
      hα0 hαhalf hρ0 hρ1 hε0 hεhalf hatom hmax
    exact
      hExplicit PXY EX EY hα0 hαhalf hρ0 hρ1 hε0 hεhalf hatom hmax

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
