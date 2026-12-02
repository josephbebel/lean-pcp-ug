import UniqueGames.LongCodeMOO.Soundness.Honest
import UniqueGames.LongCodeMOO.Soundness.NoteTheorem
import UniqueGames.LongCode.OuterLabels
import Gaussian.Borell.J.BaselineBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Parameter selection for the `q`-ary long-code inner verifier

This file proves the `(ε, δ)` parameter-selection lemmas for the `q`-ary long-code inner
verifier analysed with the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance principle:

* choose `ρ` close enough to `1` that the honest long-code proof is accepted with probability
  above `1 - ε`;
* choose `q` large enough that the Gaussian baseline `q · Γ_ρ(1/q)` is below `δ / 2`, where
  `Γ_ρ(μ) = borelGamma ρ μ` is the Gaussian noise stability of a halfspace of measure `μ`.

The soundness conclusions are derived under either of two sufficient hypotheses:

* the analytic package `MooAnalyticPackageQary q ρ`;
* a smoothed-clipping witness family `SmoothedInvarianceClipWitnessQary`, in particular one
  obtained from a fixed-`ρ` exact canonical family together with the explicit `zeta`
  construction.
-/

namespace UniqueGames
section
open Gaussian

open Filter

noncomputable section

/-- The choice `ρ = max (1/2) (1 - ε/2)` used for the completeness parameter: it lies in
`(0, 1)` for `ε > 0` and exceeds `1 - ε`. -/
def mooRhoForEpsilon (ε : ℝ) : ℝ :=
  max (1 / 2 : ℝ) (1 - ε / 2)

lemma zero_lt_mooRhoForEpsilon (ε : ℝ) : 0 < mooRhoForEpsilon ε := by
  unfold mooRhoForEpsilon
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  exact lt_of_lt_of_le hhalf (le_max_left _ _)

lemma mooRhoForEpsilon_lt_one {ε : ℝ} (hε : 0 < ε) :
    mooRhoForEpsilon ε < 1 := by
  unfold mooRhoForEpsilon
  refine max_lt_iff.mpr ?_
  constructor
  · norm_num
  · linarith

lemma one_sub_epsilon_lt_mooRhoForEpsilon {ε : ℝ} (hε : 0 < ε) :
    1 - ε < mooRhoForEpsilon ε := by
  unfold mooRhoForEpsilon
  by_cases hε1 : ε ≤ 1
  · have hlt : 1 - ε < 1 - ε / 2 := by linarith
    exact lt_of_lt_of_le hlt (le_max_right _ _)
  · have hlt : 1 - ε < (1 / 2 : ℝ) := by linarith
    exact lt_of_lt_of_le hlt (le_max_left _ _)

/-- With `ρ = mooRhoForEpsilon ε`, the honest acceptance probability `1/q + ρ (1 - 1/q)` exceeds
`1 - ε`. -/
lemma one_sub_epsilon_lt_honestCompletenessKernel
    {q : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hε : 0 < ε) :
    1 - ε < (1 / q : ℝ) + mooRhoForEpsilon ε * (1 - 1 / q) := by
  have hρlt : 1 - ε < mooRhoForEpsilon ε := one_sub_epsilon_lt_mooRhoForEpsilon hε
  have hqpos : (0 : ℝ) < q := by positivity
  have hρle1 : mooRhoForEpsilon ε ≤ 1 := le_of_lt (mooRhoForEpsilon_lt_one hε)
  have hnonneg : 0 ≤ (1 - mooRhoForEpsilon ε) / q := by
    exact div_nonneg (by linarith) (le_of_lt hqpos)
  have hρle : mooRhoForEpsilon ε ≤
      mooRhoForEpsilon ε + (1 - mooRhoForEpsilon ε) / q := by
    linarith
  have hEq :
      mooRhoForEpsilon ε + (1 - mooRhoForEpsilon ε) / q
        = (1 / q : ℝ) + mooRhoForEpsilon ε * (1 - 1 / q) := by
    field_simp [hqpos.ne']
    ring
  calc
    1 - ε < mooRhoForEpsilon ε := hρlt
    _ ≤ mooRhoForEpsilon ε + (1 - mooRhoForEpsilon ε) / q := hρle
    _ = (1 / q : ℝ) + mooRhoForEpsilon ε * (1 - 1 / q) := hEq

/-- For fixed `ρ ∈ (0,1)` and `δ > 0`, choose `q` large enough so that the baseline
`q * Γ_ρ(1 / q)` is below `δ / 2`. -/
theorem exists_q_baseline_lt_half_delta {ρ δ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 < δ) :
    ∃ q : ℕ, 2 ≤ q ∧ (q : ℝ) * borelGamma ρ (1 / q) < δ / 2 := by
  let a : ℝ := (1 - ρ) / (1 + ρ)
  have ha_pos : 0 < a := by
    dsimp [a]
    have hnum_pos : 0 < 1 - ρ := by linarith
    have hden_pos : 0 < 1 + ρ := by linarith
    exact div_pos hnum_pos hden_pos
  have htendsto :
      Tendsto (fun q : ℕ => (q : ℝ) ^ (-a)) atTop (nhds 0) := by
    change Tendsto ((fun x : ℝ => x ^ (-a)) ∘ fun q : ℕ => (q : ℝ)) atTop (nhds 0)
    exact (tendsto_rpow_neg_atTop ha_pos).comp tendsto_natCast_atTop_atTop
  have hδhalf : 0 < δ / 2 := by linarith
  have hsmall : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-a) < δ / 2 := by
    exact htendsto (Iio_mem_nhds hδhalf)
  rcases Filter.eventually_atTop.1 hsmall with ⟨Q, hQ⟩
  refine ⟨max 2 Q, le_max_left _ _, ?_⟩
  have hpow_lt : ((max 2 Q : ℕ) : ℝ) ^ (-a) < δ / 2 :=
    hQ (max 2 Q) (le_max_right _ _)
  have hbase_le :
      ((max 2 Q : ℕ) : ℝ) * borelGamma ρ (1 / (max 2 Q : ℕ)) ≤
        ((max 2 Q : ℕ) : ℝ) ^ (-a) := by
    have := Gaussian.q_mul_borelGamma_one_div_q_le (max 2 Q) (le_max_left _ _) hρ
    have hexp : (ρ - 1) / (1 + ρ) = -a := by
      dsimp [a]
      field_simp
      ring
    simpa [hexp] using this
  exact lt_of_le_of_lt hbase_le hpow_lt

/-- `(ε, δ)` parameter selection: there are `q ≥ 2` and `ρ ∈ (0, 1)` with
`1 - ε < 1/q + ρ (1 - 1/q)` and `q · Γ_ρ(1/q) < δ / 2`. The parameter `ρ` is chosen first, for
completeness, and then `q` for the Gaussian baseline. -/
theorem exists_qaryInnerVerifierParameters
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ q : ℕ, ∃ ρ : ℝ,
      2 ≤ q ∧
      0 < ρ ∧ ρ < 1 ∧
      1 - ε < (1 / q : ℝ) + ρ * (1 - 1 / q) ∧
      (q : ℝ) * borelGamma ρ (1 / q) < δ / 2 := by
  let ρ : ℝ := mooRhoForEpsilon ε
  have hρ : 0 < ρ ∧ ρ < 1 := by
    constructor
    · exact zero_lt_mooRhoForEpsilon ε
    · exact mooRhoForEpsilon_lt_one hε
  rcases exists_q_baseline_lt_half_delta hρ hδ with ⟨q, hq, hbase⟩
  refine ⟨q, ρ, hq, hρ.1, hρ.2, ?_, hbase⟩
  simpa [ρ] using one_sub_epsilon_lt_honestCompletenessKernel hq hε

/-- `(ε, δ)` parameter selection with rational `ρ`, for the finite shortcode Unique Games
instance.

The analytic verifier is stated for real `ρ`, but the denominator-cleared finite
`Games.Unique.UG` shortcode instance takes rational `ρ`. The proof chooses a rational `ρ`
strictly between `mooRhoForEpsilon ε` and `1`, and then `q` for that `ρ`. -/
theorem exists_rational_qaryInnerVerifierParameters
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ q : ℕ+, ∃ ρ : ℚ,
      2 ≤ (q : ℕ) ∧
      0 < (ρ : ℝ) ∧ (ρ : ℝ) < 1 ∧
      1 - ε < (1 / (q : ℕ) : ℝ) + (ρ : ℝ) * (1 - 1 / (q : ℕ)) ∧
      ((q : ℕ) : ℝ) * borelGamma (ρ : ℝ) (1 / (q : ℕ)) < δ / 2 := by
  rcases exists_rat_btwn (mooRhoForEpsilon_lt_one hε) with ⟨ρ, hρ_lower, hρ_one⟩
  have hρ_pos : 0 < (ρ : ℝ) := by
    exact lt_trans (zero_lt_mooRhoForEpsilon ε) hρ_lower
  rcases exists_q_baseline_lt_half_delta
      (ρ := (ρ : ℝ)) (δ := δ) ⟨hρ_pos, hρ_one⟩ hδ with ⟨q, hq, hbase⟩
  have hq_pos : (0 : ℝ) < q := by positivity
  have hρ_le_one : (ρ : ℝ) ≤ 1 := le_of_lt hρ_one
  have hρ_le_kernel :
      (ρ : ℝ) ≤ (1 / q : ℝ) + (ρ : ℝ) * (1 - 1 / q) := by
    have hnonneg : 0 ≤ (1 - (ρ : ℝ)) / q := by
      exact div_nonneg (sub_nonneg.mpr hρ_le_one) (le_of_lt hq_pos)
    have hEq :
        (ρ : ℝ) + (1 - (ρ : ℝ)) / q
          = (1 / q : ℝ) + (ρ : ℝ) * (1 - 1 / q) := by
      field_simp [hq_pos.ne']
      ring
    calc
      (ρ : ℝ) ≤ (ρ : ℝ) + (1 - (ρ : ℝ)) / q := by linarith
      _ = (1 / q : ℝ) + (ρ : ℝ) * (1 - 1 / q) := hEq
  have hcomp :
      1 - ε < (1 / q : ℝ) + (ρ : ℝ) * (1 - 1 / q) := by
    exact lt_of_lt_of_le (lt_trans (one_sub_epsilon_lt_mooRhoForEpsilon hε) hρ_lower)
      hρ_le_kernel
  refine ⟨⟨q, by omega⟩, ρ, hq, hρ_pos, hρ_one, ?_, ?_⟩
  · simpa using hcomp
  · simpa using hbase

/-- If the outer instance is perfectly satisfiable, the honest long-code proof has acceptance
above `1 - ε` once the parameter choice beats the exact completeness formula. -/
theorem longCodeVerifierAcceptance_honest_gt_one_sub_epsilon_of_outerValue_eq_one
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ ε : ℝ) (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hρ : 0 ≤ ρ)
    (hcomp : 1 - ε < (1 / q : ℝ) + ρ * (1 - 1 / q))
    (hval : longCodeOuterValue G labU labV = 1) :
    1 - ε <
      longCodeVerifierAcceptance (q := q) G ρ (longCodeHonestFamily (q := q) G labV) := by
  have hacc :
      (1 / q : ℝ) + ρ * (1 - 1 / q)
        ≤ longCodeVerifierAcceptance (q := q) G ρ
            (longCodeHonestFamily (q := q) G labV) := by
    have houter : (1 : ℝ) - 0 ≤ longCodeOuterValue G labU labV := by
      simp [hval]
    have hbase :=
      longCodeVerifierAcceptance_honest_ge_of_outerValue_ge
        (q := q) (R := R) (D := D) G ρ 0 labU labV (by norm_num) hρ houter
    simpa using hbase
  exact lt_of_lt_of_le hcomp hacc

/-- Soundness below `δ` follows from the analytic package once the Gaussian baseline is below
`δ / 2`. This is the parameter-selection consequence of the long-code soundness
theorem. -/
theorem exists_foldedLongCodeLocalSoundness_lt_delta_of_analyticPackage_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ δ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hpkg : MooAnalyticPackageQary q ρ)
    (hδ : 0 < δ)
    (hbase : (q : ℝ) * borelGamma ρ (1 / q) < δ / 2) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ h : LongCodePartitionFamily q R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h a)
            (longCodeNoise (q := q) (R := R) ρ (h a))
          ≤ δ := by
  have hδhalf : 0 < δ / 2 := by linarith
  rcases mooFoldedLocalSoundnessCorollary_of_analyticPackage_of_two_le
      (q := q) (R := R) ρ hq hρ hpkg (δ / 2) hδhalf with
    ⟨τ, L, hτ, hlocal⟩
  refine ⟨τ, L, hτ, ?_⟩
  intro h hnonneg hsum hfold hinf
  have hlocal_le := hlocal h hnonneg hsum hfold hinf
  have hupper : ((q : ℝ) * borelGamma ρ (1 / q)) + δ / 2 < δ := by
    linarith
  exact le_of_lt (lt_of_le_of_lt hlocal_le hupper)

/-- Conditional `(ε, δ)` inner-verifier theorem.

For every `q ≥ 2` and `ρ ∈ (0, 1)` satisfying the two parameter inequalities, and under the
analytic package `MooAnalyticPackageQary q ρ`, the verifier has

* completeness above `1 - ε` for a perfectly satisfiable outer instance;
* folded local soundness at level `δ`.

The analytic package is the only hypothesis besides the parameter inequalities. -/
theorem exists_qaryInnerVerifier_of_analyticPackage
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1) :
    ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
      2 ≤ q →
      0 < ρ →
      ρ < 1 →
      MooAnalyticPackageQary q ρ →
      (q : ℝ) * borelGamma ρ (1 / q) < δ / 2 →
      1 - ε < (1 / q : ℝ) + ρ * (1 - 1 / q) →
      1 - ε <
        longCodeVerifierAcceptance (q := q) G ρ
          (longCodeHonestFamily (q := q) G labV) ∧
      ∃ τ : ℝ, ∃ L : ℕ,
        0 < τ ∧
        ∀ h : LongCodePartitionFamily q R,
          LongCodePartitionNonneg h →
          LongCodePartitionSumsToOne h →
          LongCodePartitionFolded h →
          (∀ i : Fin R, ∀ a : LongCodeValue q,
            longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i < τ) →
          ∑ a : LongCodeValue q,
            longCodeInner (q := q) (R := R) (h a)
              (longCodeNoise (q := q) (R := R) ρ (h a))
            ≤ δ := by
  intro q _ ρ hq hρ0 hρ1 hpkg hbase hcomp
  constructor
  · exact longCodeVerifierAcceptance_honest_gt_one_sub_epsilon_of_outerValue_eq_one
      (q := q) (R := R) (D := D) G ρ ε labU labV (le_of_lt hρ0) hcomp hval
  · exact exists_foldedLongCodeLocalSoundness_lt_delta_of_analyticPackage_of_two_le
      (q := q) (R := R) (ρ := ρ) (δ := δ) hq ⟨hρ0, hρ1⟩ hpkg hδ hbase

/-- `(ε, δ)` inner-verifier theorem from a family of analytic packages.

If `MooAnalyticPackageQary q ρ` holds for all `q ≥ 2` and `ρ ∈ (0, 1)`, then there are explicit
parameters for which the long-code verifier has completeness above `1 - ε` and folded local
soundness at most `δ`. -/
theorem exists_qaryInnerVerifierParameters_and_soundness_of_packageFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hpkg :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 → MooAnalyticPackageQary q ρ) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  rcases exists_qaryInnerVerifierParameters hε hδ with
    ⟨q, ρ, hq, hρ0, hρ1, hcomp, hbase⟩
  have : NeZero q := ⟨by omega⟩
  have hpkg' : MooAnalyticPackageQary q ρ := hpkg ρ hq hρ0 hρ1
  rcases (exists_qaryInnerVerifier_of_analyticPackage
      (R := R) (D := D) G hδ labU labV hval
      (q := q) ρ hq hρ0 hρ1 hpkg' hbase hcomp) with
    ⟨hcomplete, τ, L, hτ, hsound⟩
  exact ⟨⟨q, by omega⟩, ρ, τ, L, hq, hρ0, hρ1, hτ, hcomplete, hsound⟩

/-- `(ε, δ)` inner-verifier theorem from a family of smoothed-clipping witnesses.

If `SmoothedInvarianceClipWitnessQary q ρ` holds for all `q ≥ 2` and `ρ ∈ (0, 1)`, the
conclusion of `exists_qaryInnerVerifierParameters_and_soundness_of_packageFamily` follows,
using `foldedLongCodeLocalSoundness_of_smoothedInvarianceClip` instead of the analytic package.
-/
theorem exists_qaryInnerVerifierParameters_and_soundness_of_smoothedClipFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hclip :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 → SmoothedInvarianceClipWitnessQary q ρ) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  rcases exists_qaryInnerVerifierParameters hε hδ with
    ⟨q, ρ, hq, hρ0, hρ1, hcomp, hbase⟩
  have : NeZero q := ⟨by omega⟩
  have hclip' : SmoothedInvarianceClipWitnessQary q ρ := hclip ρ hq hρ0 hρ1
  have hcomplete :=
    longCodeVerifierAcceptance_honest_gt_one_sub_epsilon_of_outerValue_eq_one
      (q := q) (R := R) (D := D) G ρ ε labU labV (le_of_lt hρ0) hcomp hval
  rcases foldedLongCodeLocalSoundness_of_smoothedInvarianceClip
      (q := q) (R := R) ρ ⟨hρ0, hρ1⟩ hclip' (δ / 2) (by positivity) with
    ⟨τ, L, hτ, hsound'⟩
  have hsound :
      ∀ h : LongCodePartitionFamily q R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue q,
          longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h a)
            (longCodeNoise (q := q) (R := R) ρ (h a))
          ≤ δ := by
    intro h hnonneg hsum hfold hinf
    have hlocal := hsound' h hnonneg hsum hfold hinf
    have hupper : ((q : ℝ) * borelGamma ρ (1 / q)) + δ / 2 < δ := by
      linarith [hbase]
    exact le_of_lt (lt_of_le_of_lt hlocal hupper)
  exact ⟨⟨q, by omega⟩, ρ, τ, L, hq, hρ0, hρ1, hτ, hcomplete, hsound⟩

/-- `(ε, δ)` inner-verifier theorem from the explicit `zeta` canonical witness family.

The hypotheses are the third-derivative bound `MooExplicitZetaC3Bound` for the explicit `zeta`
functions and the witness family `MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ` for all
`q ≥ 2`, `ρ ∈ (0, 1)`; this asks for canonical witnesses only for the `zeta` test functions used
by smoothed clipping, not for all test functions. -/
theorem exists_qaryInnerVerifierParameters_and_soundness_of_explicitZetaCanonicalFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hexpl :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 →
          MooUniformQaryExplicitZetaCanonicalWitnessFamily q ρ) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  apply exists_qaryInnerVerifierParameters_and_soundness_of_smoothedClipFamily
    (R := R) (D := D) G hε hδ labU labV hval
  intro q _ ρ hq hρ0 hρ1
  exact
    smoothedInvarianceClipWitnessQary_of_explicitZetaCanonicalWitnessFamily_of_two_le
      (q := q) ρ hq ⟨hρ0, hρ1⟩ (hexpl ρ hq hρ0 hρ1) hζc3

/-- `(ε, δ)` inner-verifier theorem from a fixed-`ρ` exact canonical family
(`MooUniformQaryExactCanonicalUpgrade q ρ` for all `q ≥ 2`, `ρ ∈ (0, 1)`) and the
third-derivative bound `MooExplicitZetaC3Bound` for the explicit `zeta` construction. -/
theorem exists_qaryInnerVerifierParameters_and_soundness_of_exactCanonicalFamily
    {R D : ℕ} [NeZero R] [NeZero D]
    (G : LongCodeOuter R D) [Nonempty G.U]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (labU : G.U → Fin R) (labV : G.V → Fin R)
    (hval : longCodeOuterValue G labU labV = 1)
    (hζc3 : MooExplicitZetaC3Bound)
    (hexact :
      ∀ {q : ℕ} [NeZero q] (ρ : ℝ),
        2 ≤ q → 0 < ρ → ρ < 1 → MooUniformQaryExactCanonicalUpgrade q ρ) :
    ∃ q : ℕ+, ∃ ρ τ : ℝ, ∃ L : ℕ,
      2 ≤ (q : ℕ) ∧
      0 < ρ ∧ ρ < 1 ∧
      0 < τ ∧
      1 - ε <
        longCodeVerifierAcceptance (q := (q : ℕ)) G ρ
          (longCodeHonestFamily (q := (q : ℕ)) G labV) ∧
      (∀ h : LongCodePartitionFamily (q : ℕ) R,
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ i : Fin R, ∀ a : LongCodeValue (q : ℕ),
          longCodeLowDegreeInfluence (q := (q : ℕ)) (R := R) L (h a) i < τ) →
        ∑ a : LongCodeValue (q : ℕ),
          longCodeInner (q := (q : ℕ)) (R := R) (h a)
            (longCodeNoise (q := (q : ℕ)) (R := R) ρ (h a))
          ≤ δ) := by
  apply exists_qaryInnerVerifierParameters_and_soundness_of_smoothedClipFamily
    (R := R) (D := D) G hε hδ labU labV hval
  intro q _ ρ hq hρ0 hρ1
  exact
    smoothedInvarianceClipWitnessQary_of_exactCanonicalUpgrade_of_explicitZeta_of_two_le
      (q := q) ρ hq ⟨hρ0, hρ1⟩ (hexact ρ hq hρ0 hρ1) hζc3

end

end
end UniqueGames
