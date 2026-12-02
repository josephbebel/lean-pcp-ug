import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileTensorization
import Gaussian.Borell.J.ProductDomination

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfilePipeline

Pipeline assembly for the dimension-free tail-profile tensorization theorem.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/--
Bundled hypotheses for the tail-profile Borell pipeline.

The analytic tensorization assumptions live in `replacement`; this structure
only adds the endpoint bounds, regularization comparison, and martingale
endpoint bookkeeping needed to convert the tensorized replacement estimate
into the final product/Borell inequality.
-/
structure TailProfileBorellPipelineContext
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (F G : Ω → ℝ) (E : ℕ → ℝ) (m : ℕ)
    (α β tail : ℕ → ℝ) (ρ δ C τ Rtail ε : ℝ) : Prop where
  F_bounds : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1
  G_bounds : ∀ ω, 0 ≤ G ω ∧ G ω ≤ 1
  rho_mem : 0 < ρ ∧ ρ < 1
  delta_mem : 0 ≤ δ ∧ δ ≤ 1 / 2
  replacement : TailProfileReplacementContext E m α β tail C τ Rtail
  final_bound :
    Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω)) ≤ E m
  initial_eq :
    E 0 = borellJRegularized ρ δ (Probability.avg F) (Probability.avg G)
  modulus :
    ∀ x' y',
      (0 ≤ x' ∧ x' ≤ 1) →
      (0 ≤ y' ∧ y' ≤ 1) →
      |x' - Probability.avg F| ≤ δ →
      |y' - Probability.avg G| ≤ δ →
      |borellJ x' y' ρ - borellJ (Probability.avg F) (Probability.avg G) ρ| ≤ ε

/--
Tail-profile form of the two-endpoint Borell pipeline.

This is the smoothed no-common-influence assembly with the corrected
dimension-free tail profile.  The total replacement loss is controlled by
`2 sqrt τ + 2 sqrt Rtail`, rather than by a coordinatewise `m * tail` budget.
-/
theorem avg_mul_le_borellJ_avg_add_of_tailProfileTensorizedReplacement
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {ρ δ C τ Rtail ε : ℝ}
    (F G : Ω → ℝ) (E : ℕ → ℝ) (m : ℕ)
    (α β tail : ℕ → ℝ)
    (h : TailProfileBorellPipelineContext
      F G E m α β tail ρ δ C τ Rtail ε) :
    Probability.avg (fun ω => F ω * G ω)
      ≤
    borellJ (Probability.avg F) (Probability.avg G) ρ +
      C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) + (3 * δ + ε) := by
  have htensor :
      E m ≤
        E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
    tensorizedReplacement_le_initial_add_tailProfileBudget h.replacement
  have hreplace :
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
        ≤
      borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
        C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
    calc
      Probability.avg (fun ω => borellJRegularized ρ δ (F ω) (G ω))
          ≤ E m := h.final_bound
      _ ≤ E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := htensor
      _ = borellJRegularized ρ δ (Probability.avg F) (Probability.avg G) +
          C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by rw [h.initial_eq]
  exact avg_mul_le_borellJ_avg_add_of_regularizedReplacement
    (ρ := ρ) (δ := δ) (ε := ε)
    (R := C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail))
    F G h.F_bounds h.G_bounds h.rho_mem h.delta_mem hreplace h.modulus

end

end UniqueGames.ConstantRegime
