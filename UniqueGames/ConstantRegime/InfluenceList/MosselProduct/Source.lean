import UniqueGames.ConstantRegime.InfluenceList.MosselProduct.Gap

/-!
# Source-level packaging for the Mossel product-overlap route

This file records the last finite bookkeeping step for the permutation-outer
Mossel product route: once an external PCP/outer reduction supplies a
permutation outer game with the requested completeness and list soundness, the
Mossel product-overlap theorem gives the folded long-code YES/NO gap directly.

The genuinely external input is isolated in
`MosselProductOuterListSoundnessFamily`; everything after that is parameter
selection and already-formalized finite composition.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

universe u v

noncomputable section

/-- Keep the requested soundness target in a small range without weakening the final target. -/
def mosselProductSoundnessScale (δ : ℝ) : ℝ :=
  min δ 1

/-- A concrete completeness-loss split for the near-one parameter `rho = 1 - alpha`. -/
def mosselProductAlphaForEpsilon (ε : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (ε / 4)

theorem mosselProductSoundnessScale_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < mosselProductSoundnessScale δ := by
  unfold mosselProductSoundnessScale
  exact lt_min hδ (by norm_num)

theorem mosselProductSoundnessScale_le_target (δ : ℝ) :
    mosselProductSoundnessScale δ ≤ δ := by
  unfold mosselProductSoundnessScale
  exact min_le_left _ _

theorem mosselProductSoundnessScale_le_one (δ : ℝ) :
    mosselProductSoundnessScale δ ≤ 1 := by
  unfold mosselProductSoundnessScale
  exact min_le_right _ _

theorem mosselProductSoundnessScale_le_two (δ : ℝ) :
    mosselProductSoundnessScale δ ≤ 2 := by
  exact (mosselProductSoundnessScale_le_one δ).trans (by norm_num)

theorem mosselProductAlphaForEpsilon_pos {ε : ℝ} (hε : 0 < ε) :
    0 < mosselProductAlphaForEpsilon ε := by
  unfold mosselProductAlphaForEpsilon
  exact lt_min (by norm_num) (by linarith)

theorem mosselProductAlphaForEpsilon_lt_one (ε : ℝ) :
    mosselProductAlphaForEpsilon ε < 1 := by
  unfold mosselProductAlphaForEpsilon
  exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)

theorem mosselProductAlphaForEpsilon_le_quarter (ε : ℝ) :
    mosselProductAlphaForEpsilon ε ≤ ε / 4 := by
  unfold mosselProductAlphaForEpsilon
  exact min_le_right _ _

/--
External PCP/list-soundness contract needed by the Mossel product route.

For any requested alphabet size `q`, decoded-list budget `(Ldeg, θ)`,
completeness loss, and list-soundness target, the external reduction supplies a
finite permutation outer game whose YES value and `(N,N)` list soundness match
those requests, with `N` large enough for the decoded influence lists.
-/
structure MosselProductOuterListSoundnessFamily : Prop where
  exists_outer :
    ∀ {q : ℕ} [NeZero q] {Ldeg : ℕ} {θ epsOut ν : ℝ},
      0 < θ →
      0 ≤ epsOut →
      0 ≤ ν →
      ∃ R : ℕ, ∃ hR : NeZero R,
        letI : NeZero R := hR
        ∃ G : PermutationOuter.{u, v} R, ∃ N : ℕ,
          (∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab) ∧
            G.ListSound N ν ∧
              ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ)

/--
Source-level folded long-code gap from Mossel's product-overlap theorem and an
external outer list-soundness family.

The conclusion is intentionally folded-proof-facing: the native canonical-query
UG bridge is handled by the existing canonical/sampled-cross UG modules.  This
theorem closes the analytic/list-soundness pipeline with no no-common
availability hypothesis.
-/
theorem exists_permutationOuter_foldedGap_of_mosselProduct_outerListSoundness
    {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (Hanalytic :
      ∀ (q : ℕ) [NeZero q] (ρ : ℝ),
        Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ)
    (Houter : MosselProductOuterListSoundnessFamily.{u, v}) :
    ∃ q : ℕ, ∃ hq0 : NeZero q, ∃ R : ℕ, ∃ hR : NeZero R,
      letI : NeZero q := hq0
      letI : NeZero R := hR
      ∃ G : PermutationOuter.{u, v} R, ∃ N : ℕ, ∃ Ldeg : ℕ, ∃ θ : ℝ,
        2 ≤ q ∧
          0 < θ ∧
            G.ListSound N (mosselProductSoundnessScale δ / 2) ∧
              ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) ∧
                (∃ F : G.FoldedProofFamily q,
                  1 - ε ≤
                    G.foldedInnerValue (q := q)
                      (longCodeRhoOfAlpha (mosselProductAlphaForEpsilon ε)) F) ∧
                  ∀ F : G.FoldedProofFamily q,
                    G.foldedInnerValue (q := q)
                      (longCodeRhoOfAlpha (mosselProductAlphaForEpsilon ε)) F ≤ δ := by
  let α : ℝ := mosselProductAlphaForEpsilon ε
  let δ0 : ℝ := mosselProductSoundnessScale δ
  let epsOut : ℝ := ε / 4
  let η : ℝ := δ0 / 4
  let ν : ℝ := δ0 / 2
  have hα_pos : 0 < α := by
    simpa [α] using mosselProductAlphaForEpsilon_pos hε
  have hα_lt_one : α < 1 := by
    simpa [α] using mosselProductAlphaForEpsilon_lt_one ε
  have hα_bounds : 0 < α ∧ α < 1 := ⟨hα_pos, hα_lt_one⟩
  have hδ0_pos : 0 < δ0 := by
    simpa [δ0] using mosselProductSoundnessScale_pos hδ
  have hδ0_le_target : δ0 ≤ δ := by
    simpa [δ0] using mosselProductSoundnessScale_le_target δ
  have hδ0_le_one : δ0 ≤ 1 := by
    simpa [δ0] using mosselProductSoundnessScale_le_one δ
  rcases exists_q_rhoOfAlpha_powerBenchmark_le_quarter_delta
      (α := α) (δ := δ0) hα_bounds hδ0_pos with
    ⟨q, hq, hpow⟩
  have hq0 : NeZero q := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 2) hq)⟩
  let : NeZero q := hq0
  let ρ : ℝ := longCodeRhoOfAlpha α
  have hα_unit : 0 ≤ α ∧ α ≤ 1 := ⟨le_of_lt hα_pos, le_of_lt hα_lt_one⟩
  have hρ_unit : 0 ≤ ρ ∧ ρ ≤ 1 := by
    simpa [ρ] using longCodeRhoOfAlpha_unitInterval hα_unit
  have hρ_strict : 0 < ρ ∧ ρ < 1 := by
    simpa [ρ] using longCodeRhoOfAlpha_pos_lt_one hα_bounds
  have hη_pos : 0 < η := by
    dsimp [η]
    linarith
  have hη_le_quarter : η ≤ δ0 / 4 := by
    rfl
  have H : Invariance.Mossel.ProductInfluenceGaussianBoundQary q ρ :=
    Hanalytic q ρ
  rcases Invariance.Mossel.influenceListLocalSoundness_of_partitionProductOverlap
      (q := q) (ρ := ρ) (η := η) H hρ_unit hη_pos with
    ⟨Ldeg, θ, hθ, hlocal⟩
  have hepsOut_nonneg : 0 ≤ epsOut := by
    dsimp [epsOut]
    linarith
  have hν_nonneg : 0 ≤ ν := by
    dsimp [ν]
    linarith
  rcases Houter.exists_outer
      (q := q) (Ldeg := Ldeg) (θ := θ) (epsOut := epsOut) (ν := ν)
      hθ hepsOut_nonneg hν_nonneg with
    ⟨R, hR, houterData⟩
  let : NeZero R := hR
  rcases houterData with ⟨G, N, hOuterComplete, hListSound, hN⟩
  refine ⟨q, hq0, R, hR, G, N, Ldeg, θ, hq, hθ, ?_, hN, ?_⟩
  · simpa [ν] using hListSound
  constructor
  · rcases hOuterComplete with ⟨lab, houter⟩
    refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    have hdict :=
      G.dictator_foldedInnerValue_ge_one_sub_losses
        (q := q) (ρ := ρ) hρ_unit hepsOut_nonneg lab houter
    have hloss_le_alpha :
        longCodeDictatorCompletenessLoss q ρ ≤ α := by
      rw [show ρ = longCodeRhoOfAlpha α by rfl]
      rw [longCodeDictatorCompletenessLoss_rhoOfAlpha_eq]
      have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
      have hfactor_le_one : 1 - (1 : ℝ) / q ≤ 1 := by linarith
      exact mul_le_of_le_one_right hα_pos.le hfactor_le_one
    have hα_le_quarter : α ≤ ε / 4 := by
      simpa [α] using mosselProductAlphaForEpsilon_le_quarter ε
    have htarget : 1 - ε ≤ 1 - epsOut - longCodeDictatorCompletenessLoss q ρ := by
      dsimp [epsOut]
      linarith
    have hρ_eq : ρ = longCodeRhoOfAlpha (mosselProductAlphaForEpsilon ε) := by
      rfl
    rw [← hρ_eq]
    exact htarget.trans hdict
  · intro F
    let τ : ℝ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η
    have hBench_delta :
        longCodeBorellPartitionBenchmark q ρ η ≤ δ0 / 2 := by
      simpa [ρ, η] using
        longCodeBorellPartitionBenchmark_rhoOfAlpha_le_delta_half
          q hq hα_bounds hpow hη_le_quarter
    have hτ_delta : τ ≤ δ0 / 2 := by
      simpa [τ, q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
        using hBench_delta
    have hBench_nonneg :
        0 ≤ longCodeBorellPartitionBenchmark q ρ η := by
      simpa [ρ] using
        longCodeBorellPartitionBenchmark_nonneg q
          (le_trans (by norm_num : 1 ≤ 2) hq) hρ_strict hη_pos.le
    have hτ_nonneg : 0 ≤ τ := by
      simpa [τ, q_mul_borellJ_one_div_add_eq_longCodeBorellPartitionBenchmark]
        using hBench_nonneg
    have hτ_le_one : τ ≤ 1 := by
      nlinarith
    have hF :
        G.foldedInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
      exact G.foldedInnerValue_le_of_listSound
        (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
        (Ldeg := Ldeg) (N := N)
        hlocal hListSound F hθ hN hτ_le_one
    have hmul : (1 - τ) * ν ≤ ν := by
      have hone_sub_le_one : 1 - τ ≤ 1 := by linarith
      exact mul_le_of_le_one_left hν_nonneg hone_sub_le_one
    have htarget0 : τ + (1 - τ) * ν ≤ δ0 := by
      dsimp [ν]
      nlinarith
    have htarget : τ + (1 - τ) * ν ≤ δ := htarget0.trans hδ0_le_target
    have hρ_eq : ρ = longCodeRhoOfAlpha (mosselProductAlphaForEpsilon ε) := by
      rfl
    rw [← hρ_eq]
    exact hF.trans htarget

end

end UniqueGames.ConstantRegime
