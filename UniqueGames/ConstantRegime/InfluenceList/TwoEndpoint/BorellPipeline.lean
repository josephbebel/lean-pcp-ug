import UniqueGames.InfluenceList.Replacement.Tensorization
import Gaussian.Borell.J.ProductDomination

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.BorellPipeline

Assembly lemmas for the two-endpoint Borell route.

The one-coordinate replacement proof and tensorization produce a bound for the
regularized comparison functional `Jρ,δ`.  Product domination and uniform
endpoint regularization then convert that estimate into the unregularized
Borell comparison for the original bounded product statistic.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/--
Tensorized regularized replacement plus endpoint regularization implies the
unregularized product Borell bound.

`E` is the martingale-reveal comparison sequence: `E 0` is the regularized
comparison at the endpoint means, `E m` dominates the final regularized
comparison average, and each coordinate step has the common-influence error
from `TwoEndpointTensorization`.
-/
theorem avg_mul_le_borellJ_avg_add_of_tensorizedReplacement
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ρ δ C τ B ε : ℝ}
    (F G : Ω → ℝ) (E : ℕ → ℝ) (m : ℕ) (α β : ℕ → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hmin : ∀ k, k < m → min (α k) (β k) ≤ τ)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ B)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ B)
    (hfinal :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) ≤ E m)
    (hinitial :
      E 0 = borellJRegularized ρ δ (Probability.avg F) (Probability.avg G))
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - Probability.avg F| ≤ δ →
        |y' - Probability.avg G| ≤ δ →
        |borellJ x' y' ρ - borellJ (Probability.avg F) (Probability.avg G) ρ| ≤ ε) :
    Probability.avg (fun ω => F ω * G ω)
      ≤
    borellJ (Probability.avg F) (Probability.avg G) ρ +
      C * (2 * B * Real.sqrt τ) + (3 * δ + ε) := by
  have htensor :
      E m ≤ E 0 + C * (2 * B * Real.sqrt τ) :=
    tensorizedReplacement_le_initial_add_commonInfluenceBudget
      E m α β hC_nonneg hα_nonneg hβ_nonneg hmin hαsum hβsum hstep
  have hreplace :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤
      borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
        C * (2 * B * Real.sqrt τ) := by
    calc
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
          ≤ E m := hfinal
      _ ≤ E 0 + C * (2 * B * Real.sqrt τ) := htensor
      _ = borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
          C * (2 * B * Real.sqrt τ) := by rw [hinitial]
  exact avg_mul_le_borellJ_avg_add_of_regularizedReplacement
    (ρ := ρ) (δ := δ) (ε := ε)
    (R := C * (2 * B * Real.sqrt τ)) F G hF hG hρ hδ hreplace hmod

/--
Tail-aware form of the previous pipeline theorem.

This is the version used after smoothing/truncation controls the actual
martingale variances by low-degree influence profiles plus a common tail.
-/
theorem avg_mul_le_borellJ_avg_add_of_lowBudgetTailTensorizedReplacement
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ρ δ C τ tail B ε : ℝ}
    (F G : Ω → ℝ) (E : ℕ → ℝ) (m : ℕ)
    (α β lowα lowβ : ℕ → ℝ)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1 / 2)
    (hC_nonneg : 0 ≤ C)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hα_tail : ∀ k, k < m → α k ≤ lowα k + tail)
    (hβ_tail : ∀ k, k < m → β k ≤ lowβ k + tail)
    (hmin_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ)
    (hlowαsum : (Finset.range m).sum (fun k => lowα k) ≤ B)
    (hlowβsum : (Finset.range m).sum (fun k => lowβ k) ≤ B)
    (hfinal :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) ≤ E m)
    (hinitial :
      E 0 = borellJRegularized ρ δ (Probability.avg F) (Probability.avg G))
    (hstep :
      ∀ k, k < m →
        E (k + 1) ≤
          E k + C * commonInfluenceStepError α β k)
    (hmod :
      ∀ x' y',
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - Probability.avg F| ≤ δ →
        |y' - Probability.avg G| ≤ δ →
        |borellJ x' y' ρ - borellJ (Probability.avg F) (Probability.avg G) ρ| ≤ ε) :
    Probability.avg (fun ω => F ω * G ω)
      ≤
    borellJ (Probability.avg F) (Probability.avg G) ρ +
      C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) +
        (3 * δ + ε) := by
  have htensor :
      E m ≤
        E 0 + C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) :=
    tensorizedReplacement_le_initial_add_commonInfluenceBudget_of_lowBudgetTail
      E m α β lowα lowβ hC_nonneg hα_nonneg hβ_nonneg hα_tail hβ_tail
      hmin_low hlowαsum hlowβsum hstep
  have hreplace :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤
      borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
        C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) := by
    calc
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
          ≤ E m := hfinal
      _ ≤ E 0 + C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) :=
          htensor
      _ = borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
          C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)) := by
            rw [hinitial]
  exact avg_mul_le_borellJ_avg_add_of_regularizedReplacement
    (ρ := ρ) (δ := δ) (ε := ε)
    (R := C * (2 * (B + (m : ℝ) * tail) * Real.sqrt (τ + tail)))
    F G hF hG hρ hδ hreplace hmod

end

end UniqueGames.ConstantRegime
