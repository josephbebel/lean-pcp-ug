import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.OuterSoundness
import UniqueGames.ConstantRegime.InfluenceList.Borell.PowerMargin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Mossel product-overlap folded gap

This file packages the Mossel/product-overlap analytic theorem in the
ConstantRegime benchmark notation.  The main point is to use the direct Mossel
route,
`ProductInfluenceGaussianBoundQary`, instead of the older no-common-influence
availability interfaces.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open Filter

noncomputable section

/-- The balanced `borellJ` expression is the same as the `borelGamma` notation. -/
theorem borellJ_one_div_one_div_eq_borelGamma
    (q : ℕ) [NeZero q] (ρ : ℝ) :
    borellJ (1 / q) (1 / q) ρ = borelGamma ρ (1 / q) := by
  rfl

/--
The Mossel product-overlap benchmark, written with `borellJ`, is the
ConstantRegime Borell partition benchmark.
-/
theorem q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark
    (q : ℕ) [NeZero q] (ρ η : ℝ) :
    (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η =
      longCodeBorellPartitionBenchmark q ρ η := by
  unfold longCodeBorellPartitionBenchmark borelGamma
  ring

/--
For `rho = 1 - alpha`, the power-law Borell estimate and a local error budget
`η ≤ δ/4` imply the direct small benchmark `τ ≤ δ/2`.
-/
theorem longCodeBorellPartitionBenchmark_rhoOfAlpha_le_delta_half
    (q : ℕ) [NeZero q] {α η δ : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1)
    (hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ / 4)
    (hη : η ≤ δ / 4) :
    longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η ≤ δ / 2 := by
  have hbench :=
    longCodeBorellPartitionBenchmark_rhoOfAlpha_le_power_add
      q hq hα (ε := η)
  linarith

/--
Paper-facing form of the direct one-shot benchmark bound: in the near-one
parameterization, the Mossel endpoint
`q * borellJ(1/q,1/q,1 - alpha) + η` is at most `δ/2` under the explicit power
and local-error budgets.
-/
theorem q_mul_borellJ_rhoOfAlpha_add_le_delta_half
    (q : ℕ) [NeZero q] {α η δ : ℝ}
    (hq : 2 ≤ q) (hα : 0 < α ∧ α < 1)
    (hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ / 4)
    (hη : η ≤ δ / 4) :
    (q : ℝ) * borellJ (1 / q) (1 / q) (longCodeRhoOfAlpha α) + η
      ≤ δ / 2 := by
  rw [q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
  exact longCodeBorellPartitionBenchmark_rhoOfAlpha_le_delta_half
    q hq hα hpow hη

/--
For every `0 < alpha < 1` and `δ > 0`, some `q ≥ 2` makes the explicit
power benchmark at most `δ/4`.
-/
theorem exists_q_rhoOfAlpha_powerBenchmark_le_quarter_delta
    {α δ : ℝ} (hα : 0 < α ∧ α < 1) (hδ : 0 < δ) :
    ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) ^ (-(α / (2 - α))) ≤ δ / 4 := by
  let c : ℝ := α / (2 - α)
  have hc_pos : 0 < c := by
    dsimp [c]
    have hden : 0 < 2 - α := by linarith
    exact div_pos hα.1 hden
  have htendsto :
      Tendsto (fun q : ℕ => (q : ℝ) ^ (-c)) atTop (nhds 0) := by
    exact (tendsto_rpow_neg_atTop hc_pos).comp tendsto_natCast_atTop_atTop
  have hδ4 : 0 < δ / 4 := by linarith
  have hsmall : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-c) < δ / 4 :=
    htendsto.eventually_lt_const hδ4
  rcases Filter.eventually_atTop.1 hsmall with ⟨Q, hQ⟩
  refine ⟨max 2 Q, le_max_left _ _, ?_⟩
  have hpow : ((max 2 Q : ℕ) : ℝ) ^ (-c) < δ / 4 :=
    hQ (max 2 Q) (le_max_right _ _)
  have hc_def : -c = -(α / (2 - α)) := by rfl
  simpa [c] using le_of_lt hpow

/--
For fixed `0 < alpha < 1` and positive target `δ`, choosing `q` large enough
makes the paper-facing Mossel endpoint small, provided the local error satisfies
`η ≤ δ/4`.
-/
theorem exists_q_q_mul_borellJ_rhoOfAlpha_add_le_delta_half
    {α η δ : ℝ} (hα : 0 < α ∧ α < 1) (hδ : 0 < δ)
    (hη : η ≤ δ / 4) :
    ∃ q : ℕ, ∃ hq0 : NeZero q,
      letI : NeZero q := hq0
      2 ≤ q ∧
        (q : ℝ) * borellJ (1 / q) (1 / q) (longCodeRhoOfAlpha α) + η
          ≤ δ / 2 := by
  rcases exists_q_rhoOfAlpha_powerBenchmark_le_quarter_delta
      (α := α) (δ := δ) hα hδ with
    ⟨q, hq, hpow⟩
  have hq0 : NeZero q :=
    ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 2) hq)⟩
  let : NeZero q := hq0
  exact ⟨q, hq0, hq,
    q_mul_borellJ_rhoOfAlpha_add_le_delta_half q hq hα hpow hη⟩

section

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Direct folded YES/NO gap from Mossel's product-influence Gaussian bound.

The soundness benchmark is stated in the ConstantRegime notation
`longCodeBorellPartitionBenchmark`, while the proof uses Mossel's
`q * borellJ(1/q,1/q,rho) + η` endpoint.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_foldedGap
    {q : ℕ} [NeZero q] {ρ η ν epsOut : ℝ}
    (H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          longCodeBorellPartitionBenchmark q ρ η ≤ 1 →
            (∃ F : G.FoldedProofFamily q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ G.foldedInnerValue (q := q) ρ F) ∧
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) ρ F
                  ≤
                longCodeBorellPartitionBenchmark q ρ η +
                  (1 - longCodeBorellPartitionBenchmark q ρ η) * ν := by
  rcases
      UniqueGames.ConstantRegime.PermutationOuter.exists_degree_threshold_mossel_foldedCompletenessSoundness
        (G := G) (q := q) (ρ := ρ) (η := η) (ν := ν) H hρ hη with
    ⟨Ldeg, θ, hθ, _hdict, hsound⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN hBench_le_one
  constructor
  · rcases hOuterComplete with ⟨lab, houter⟩
    refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    exact G.dictator_foldedInnerValue_ge_one_sub_losses
      (q := q) hρ hepsOut lab houter
  · intro F
    have hτ_le_one :
        ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) ≤ 1 := by
      rwa [q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
    have hF := hsound hListSound hN hτ_le_one F
    simpa [longCodeBorellPartitionBenchmark, borelGamma] using hF

/--
Actual-margin form of the Mossel folded gap.  If the Borell benchmark is at
most `1 - γ` and outer list soundness is at most `γ/2`, then every folded proof
has value at most `1 - γ/2`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_foldedGap_actualMargin
    {q : ℕ} [NeZero q] {ρ η ν epsOut γ : ℝ}
    (H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hBenchNonneg : 0 ≤ longCodeBorellPartitionBenchmark q ρ η)
    (hBenchGap : longCodeBorellPartitionBenchmark q ρ η ≤ 1 - γ)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ γ / 2) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
            (∃ F : G.FoldedProofFamily q,
              1 - epsOut - longCodeDictatorCompletenessLoss q ρ
                ≤ G.foldedInnerValue (q := q) ρ F) ∧
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) ρ F ≤ 1 - γ / 2 := by
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap
        (q := q) (ρ := ρ) (η := η) (ν := ν) (epsOut := epsOut)
        H hρ hη hOuterComplete hepsOut with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN
  have hγ_nonneg : 0 ≤ γ := by nlinarith
  have hBench_le_one : longCodeBorellPartitionBenchmark q ρ η ≤ 1 := by
    nlinarith
  rcases hgap hListSound hN hBench_le_one with ⟨hyes, hno⟩
  constructor
  · exact hyes
  · intro F
    have hF := hno F
    have hmargin :
        longCodeBorellPartitionBenchmark q ρ η +
            (1 - longCodeBorellPartitionBenchmark q ρ η) * ν
          ≤
        1 - γ / 2 :=
      borellBenchmark_listSound_margin hBenchNonneg hBenchGap hν_nonneg hν
    exact hF.trans hmargin

/--
Direct small-soundness folded gap in the near-one parametrization
`rho = 1 - alpha`.  The analytic Mossel input plus the power-law Borell bound
give YES value at least `1 - epsFinal` and NO value at most `δ`.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_mosselProduct_foldedGap_rhoOfAlpha_smallSoundness
    {q : ℕ} [NeZero q] {α η ν epsOut epsFinal δ : ℝ}
    (H :
      Invariance.Mossel.ProductInfluenceGaussianBoundQary q (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hη_pos : 0 < η)
    (hη_delta : η ≤ δ / 4)
    (hpow : (q : ℝ) ^ (-(α / (2 - α))) ≤ δ / 4)
    (hOuterComplete :
      ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν : ν ≤ δ / 2)
    (hδ_le_two : δ ≤ 2) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
            (∃ F : G.FoldedProofFamily q,
              1 - epsFinal
                ≤
              G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
              ∀ F : G.FoldedProofFamily q,
                G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F ≤ δ := by
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hρ_unit :
      0 ≤ longCodeRhoOfAlpha α ∧ longCodeRhoOfAlpha α ≤ 1 :=
    longCodeRhoOfAlpha_unitInterval hα_unit
  have hρ_strict := longCodeRhoOfAlpha_pos_lt_one hα
  have hBenchNonneg :
      0 ≤ longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η :=
    longCodeBorellPartitionBenchmark_nonneg q
      (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict hη_pos.le
  have hBench_delta :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η ≤ δ / 2 :=
    longCodeBorellPartitionBenchmark_rhoOfAlpha_le_delta_half
      q hq hα hpow hη_delta
  have hBench_le_one :
      longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η ≤ 1 := by
    nlinarith
  rcases
      G.exists_degree_threshold_mosselProduct_foldedGap
        (q := q) (ρ := longCodeRhoOfAlpha α) (η := η) (ν := ν)
        (epsOut := epsOut) H hρ_unit hη_pos hOuterComplete hepsOut with
    ⟨Ldeg, θ, hθ, hgap⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN
  rcases hgap hListSound hN hBench_le_one with ⟨hyes, hno⟩
  constructor
  · rcases hyes with ⟨F, hF⟩
    refine ⟨F, ?_⟩
    have hloss_le_alpha :
        longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α) ≤ α := by
      rw [longCodeDictatorCompletenessLoss_rhoOfAlpha_eq]
      have hq_pos : (0 : ℝ) < q := by
        exact_mod_cast Nat.pos_of_neZero q
      have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
      have hfactor_le_one : 1 - (1 : ℝ) / q ≤ 1 := by linarith
      exact mul_le_of_le_one_right hα.1.le hfactor_le_one
    have htarget :
        1 - epsFinal
          ≤
        1 - epsOut -
          longCodeDictatorCompletenessLoss q (longCodeRhoOfAlpha α) := by
      linarith
    exact htarget.trans hF
  · intro F
    have hF := hno F
    have hmul :
        (1 - longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η) * ν
          ≤ ν := by
      have hone_sub_le_one :
          1 - longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η ≤ 1 := by
        linarith
      exact mul_le_of_le_one_left hν_nonneg hone_sub_le_one
    have htarget :
        longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η +
            (1 - longCodeBorellPartitionBenchmark q (longCodeRhoOfAlpha α) η) * ν
          ≤ δ := by
      nlinarith
    exact hF.trans htarget

end

end

end UniqueGames.ConstantRegime
