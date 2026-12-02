import PCP.MRLowDegree.DimensionInduction.ExactPaperTheta
import PCP.MRLowDegree.Section9.FlatIndexedTransport
import PCP.MRLowDegree.Section6.Lemma65.Surface
import PCP.MRLowDegree.Section9.Claim91.Statements
import PCP.MRLowDegree.Section9.Lemma91Boundaries
import PCP.MRLowDegree.SpacePoint.FlatIndexed.Unpatched
import PCP.MRLowDegree.SpacePoint.Decoding.Acceptance

/-!
# Steps of the Section 9 induction (Claims 9.1.1 and 9.1.2)

This file proves the steps of the Section 9 induction of Moshkovitz–Raz, *Sub-constant error
low degree test of almost-linear size*: Claim 9.1.1 in flat-indexed form via the Lemma 6.3
selection (`claim1ToClaim2Selection`), Claim 9.1.2 via the Section 8 going-up step
(`claim2ToClaim1GoingUpForRestriction`), and the plane-vs-point decoding for the represented
fixed-core oracle in the case where its acceptance exceeds the soundness threshold
(`lemma9_1_planePoint_highDegree_decoding_positiveBranch`).

The claims (stated in `PCP.MRLowDegree.Section9.Claim91.Statements`) have the paper's universal
`Claim1[k]`/`Claim2[k]` form: Claim 9.1.1 applies `Claim1[k]` to a modified point word, so a
claim restricted to the original surface would not suffice.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace Section9

/-!
## Unpatched restriction and the patch-loss bound (Lemma 10.1)

Plane-table stability of the patched oracle on the base-`0` `coordIdentity`
flat is false: the patch `C (B ·)` fires on every nondegenerate sample there,
which would force `B|flat` to be low-degree. The argument therefore proceeds as follows:

* run Lemma 9.1 / `Claim2[m]` on the **unpatched** restriction oracle
  `deterministicPlanePointOracleOfSpacePointAtCore A c`, whose `coordIdentity`
  stability is `PCP.MRLowDegree.fixedCoreUnpatchedCoordIdentityStable` (independent of `B`);
* bound the patched−unpatched gap at the level of distributions: the patched
  tester accepts on every sample where the recovered space-point chart is
  linearly dependent (`spacePointDependent (planePointBasePointFromQuery …)`),
  and otherwise equals the unpatched tester, so
  `Pr[patched accepts] ≤ Pr[unpatched accepts] + Pr[patch fires]`;
* bound `Pr[patch fires] ≤ θ_m` via the affine base-recovery bijection
  (uniform `z` ↦ uniform recovered `z'`) and the degenerate-span surrogate;
* absorb that extra `θ_m` into the `2^7·Δ` margin of the plane-vs-point theorem using the
  slack inequality `(8m-10)·θ_m + θ_m ≤ 2^7·Δ`
  (`lemma9_claimTwo_slack_loss_le_planePointSoundnessScale`).

The resulting decoder `lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono` is used by
`lemma9_1_planePoint_highDegree_decoding` and `planeVsPoint_soundness_decoding`.
-/

section UnpatchedReroute

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/--
Affine reindexing of plane-point samples by the fixed-core base recovery
`z ↦ planePointBasePointFromQuery z c y₁ y₂ = c.1⁻¹·(z − c.2.1·ŷ₁ − c.2.2·ŷ₂)`.
For fixed directions this is an affine bijection in the queried point `z`
(`c.1 ≠ 0`), with inverse `spacePointLinearCombination · · · (core c)`.  Hence
the recovered chart base point is uniform whenever `z` is.
-/
def planePointBaseRecoveryEquiv {m : ℕ} (c : PlanePointFixedCore F) :
    PlowDimPlanePointSample K F m ≃ PlowDimPlanePointSample K F m where
  toFun sample :=
    (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2,
      sample.2.1, sample.2.2)
  invFun sample :=
    (spacePointLinearCombination (K := K) (F := F) sample.1 sample.2.1 sample.2.2
        (planePointCoreParam (F := F) c), sample.2.1, sample.2.2)
  left_inv := by
    intro sample
    refine Prod.ext ?_ rfl
    exact spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) sample.1 c sample.2.1 sample.2.2
  right_inv := by
    intro sample
    refine Prod.ext ?_ rfl
    ext i
    simp [planePointBasePointFromQuery, spacePointLinearCombination, planePointCoreParam,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    field_simp [c.1.ne_zero]
    ring

omit [DecidableEq F] [Fintype Fˣ] in
/--
Patch-fire bound.  The probability that the recovered space-point chart is
linearly dependent (the event on which the patched oracle returns
`C (B ·)`) is at most the degenerate-span surrogate mass, by reindexing the
queried point through the affine base-recovery bijection.
-/
theorem eventProb_patchFire_le_degenerateSpanSurrogate {m : ℕ} (c : PlanePointFixedCore F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        spacePointDependent (K := K) (F := F)
          (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
          sample.2.1 sample.2.2) ≤
      eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) := by
  rw [eventProb_equiv (planePointBaseRecoveryEquiv (K := K) (F := F) (m := m) c)
    (fun sample : PlowDimPlanePointSample K F m =>
      spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2)
    (fun sample : PlowDimPlanePointSample K F m =>
      spacePointDependent (K := K) (F := F) sample.1 sample.2.1 sample.2.2)
    (fun _ => Iff.rfl)]
  exact
    DeterministicSpacePointOracle.eventProb_spacePointDependent_le_manifoldDegenerateSpanSurrogate
      (K := K) (F := F) (m := m)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise patched→unpatched split.  Where the recovered chart is independent the
patched oracle equals the unpatched one, so the testers agree; where it is
dependent the patch auto-accepts.  Hence a patched accept implies an unpatched
accept *or* a patch-fire.
-/
theorem patched_accepts_imp_unpatched_or_patchFire {m d0 : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample →
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c) sample ∨
      spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2 := by
  classical
  intro h
  by_cases hdep :
    spacePointDependent (K := K) (F := F)
      (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
      sample.2.1 sample.2.2
  · exact Or.inr hdep
  · left
    rcases h with hbad | hvalue
    · exact Or.inl hbad
    · right
      rw [show
            deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c sample =
              deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c sample by
            simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]] at hvalue
      exact hvalue

omit [DecidableEq F] [Fintype Fˣ] in
/--
Distribution form of the patched→unpatched split:
`Pr[patched accepts] ≤ Pr[unpatched accepts] + Pr[patch fires]`.
-/
theorem eventProb_patchedAccepts_le_unpatchedAccepts_add_patchFire {m d0 : ℕ}
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
          (deterministicPlanePointOracleOfSpacePointAtCore
            (K := K) (F := F) (m := m) (d0 := d0) A c) sample) +
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        spacePointDependent (K := K) (F := F)
          (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
          sample.2.1 sample.2.2) := by
  classical
  refine (eventProb_mono (fun sample hs =>
    patched_accepts_imp_unpatched_or_patchFire
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample hs)).trans
    (eventProb_or_le _ _)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The degenerate-span surrogate mass is at most the Lemma 9.1 dimension theta scale `θ_m`, in
dimensions `m ≥ 3` with `d₀ ≥ 1`.

Each surrogate summand is dominated by a single root term of `θ_m`:
`2/|K|^{m-1} ≤ 8·√(1/|K|) ≤ 8·(1/|K|)^{1/8}` and
`|F|²/|F|^m ≤ 1/|F| ≤ (m·d₀/|F|)^{1/4}`, both far below
`θ_m = 128·(1/|K|)^{1/8} + 64·(m·d₀/|F|)^{1/4}`.
-/
theorem eventProb_manifoldDegenerateSpanSurrogate_le_mrLemma9DimensionTheta
    [DecidableEq K] {m d0 : ℕ} (hm : 3 ≤ m) (hd0 : 1 ≤ d0) :
    eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
      mrLemma9DimensionTheta K F m d0 := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hsur := eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
    (K := K) (F := F) (m := m) hm_pos
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hKge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hFge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hK1 : 2 / (Fintype.card K : ℝ) ^ (m - 1) ≤ 8 * Real.sqrt (1 / (Fintype.card K : ℝ)) :=
    two_div_card_pow_pred_le_eight_sqrt_inv_card (K := K) (m := m) (by omega)
  have hxK_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  have hxK_le1 : 1 / (Fintype.card K : ℝ) ≤ 1 := by rw [div_le_iff₀ hKpos]; nlinarith
  have hsqrtK :
      Real.sqrt (1 / (Fintype.card K : ℝ)) ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    (sqrt_le_mrFourthRoot_of_le_one hxK_nonneg hxK_le1).trans
      (mrFourthRoot_le_mrEighthRoot_of_le_one hxK_le1)
  have hF1 :
      (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m ≤ 1 / (Fintype.card F : ℝ) :=
    card_sq_div_card_pow_le_inv_card_of_three_le (F := F) (m := m) hm
  have hxF_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) := by positivity
  have hxF_le1 : 1 / (Fintype.card F : ℝ) ≤ 1 := by rw [div_le_iff₀ hFpos]; nlinarith
  have harg : 1 / (Fintype.card F : ℝ) ≤ (m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) := by
    have hmd : (1 : ℝ) ≤ (m : ℝ) * (d0 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h2 : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0
      nlinarith
    rw [mul_div_assoc']
    rw [div_le_div_iff_of_pos_right hFpos]
    linarith
  have hinvF_le :
      1 / (Fintype.card F : ℝ) ≤
        mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) := by
    calc
      1 / (Fintype.card F : ℝ)
          ≤ Real.sqrt (1 / (Fintype.card F : ℝ)) := by
            rw [Real.le_sqrt hxF_nonneg hxF_nonneg]; nlinarith
      _ ≤ mrFourthRoot (1 / (Fintype.card F : ℝ)) :=
            sqrt_le_mrFourthRoot_of_le_one hxF_nonneg hxF_le1
      _ ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
            mrFourthRoot_le harg
  have hrK_nonneg : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hrF_nonneg : 0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hsqrtK_nonneg : 0 ≤ Real.sqrt (1 / (Fintype.card K : ℝ)) := Real.sqrt_nonneg _
  unfold mrLemma9DimensionTheta mrDimensionTheta
  nlinarith [hsur, hK1, hsqrtK, hF1, hinvF_le, hrK_nonneg, hrF_nonneg, hsqrtK_nonneg]

omit [Fintype Fˣ] in
/--
**Plane-vs-point decoding above the threshold, via the unpatched oracle (Lemma 10.1).**

Let `m ≥ 3`, `d₀ ≥ 1`, `|K| ≥ 2⁴⁸`, `1048576·m·d₀ ≤ |F|`, and assume the patched-word stability
hypothesis `hPatchedStable`.  If the patched fixed-core oracle is accepted with probability
`p > C·Δ` (`C = mrPlanePointSoundnessConstant`, `Δ = mrTheorem21DeltaLowerBound`), then some
polynomial of degree `≤ m·d₀` agrees with `B` on at least `p − C·Δ` of the points.

Lemma 9.1 / `Claim2[m]` is applied to the *unpatched* restriction oracle (with stability from
`fixedCoreUnpatchedCoordIdentityStable`), and the patched−unpatched gap is bounded at the level
of distributions and absorbed into the `θ_m` slack of the `2^7·Δ` margin.  The corresponding
stability statement for the patched oracle on `coordIdentity` is false (see the section note).
-/
theorem lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono
    {m d0 : ℕ} (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hpositive :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  classical
  have hm2 : 2 ≤ m := by omega
  let Aunp :=
    deterministicPlanePointOracleOfSpacePointAtCore
      (K := K) (F := F) (m := m) (d0 := d0) A c
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfield : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
    rw [div_lt_one hFpos]
    have hcard : (1048576 * m * d0 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hF
    have hmd : (d0 : ℝ) < (1048576 * m * d0 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have h2 : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0
      nlinarith
    linarith
  have hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B Aunp :=
    fixedCoreUnpatchedCoordIdentityStable
      (K := K) (F := F) (m := m) (d0 := d0) B A c hfield
  have hClaim2Flat :
      Claim2 K F
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B Aunp) d0 :=
    planeOracleClaim2At_bounded_of_regime (K := K) (F := F) (d0 := d0) (N := m)
      hd0 hK hF hPatchedStable hm2 (le_refl m)
      (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B Aunp hstable
  have hClaim2 :
      Claim2 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B Aunp) d0 := by
    rw [← plowDimPlaneOracleFlatSurface_coordIdentity
      (K := K) (F := F) (d0 := d0) B Aunp]
    exact hClaim2Flat
  set unpCons :=
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B Aunp sample) with hunpCons
  set patCons :=
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) with hpatCons
  have : DecidableEq K := Classical.decEq K
  have hbridge :
      patCons ≤
        unpCons + eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) := by
    have h1 :=
      eventProb_patchedAccepts_le_unpatchedAccepts_add_patchFire
        (K := K) (F := F) (m := m) (d0 := d0) B A c
    have h2 :=
      eventProb_patchFire_le_degenerateSpanSurrogate (K := K) (F := F) (m := m) c
    rw [hpatCons, hunpCons]
    show
        _ ≤
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c) sample) + _
    linarith
  have htheta :=
    eventProb_manifoldDegenerateSpanSurrogate_le_mrLemma9DimensionTheta
      (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0
  have hbridge2 : patCons ≤ unpCons + mrLemma9DimensionTheta K F m d0 := by linarith
  have hslack :=
    lemma9_claimTwo_slack_loss_le_planePointSoundnessScale K F (m := m) (d := d0) hm2
  have hpat_pos :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < patCons := by
    rw [hpatCons]; exact hpositive
  have hloss_lt :
      (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 < unpCons := by
    nlinarith [hpat_pos, hbridge2, hslack]
  rcases
      plowDimPlanePointOracleSurface_decoding_of_claim2_of_error_budget
        (K := K) (F := F) (m := m) (d0 := d0) hm2 B Aunp
        (error := (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0)
        hClaim2
        (by simpa [plowDimPlanePointOracleSurface, hunpCons] using hloss_lt)
        (le_refl _) with ⟨P, hPdeg, hPdecode⟩
  refine ⟨P, hPdeg, ?_⟩
  have hPdecode' :
      unpCons - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 ≤
        lowDegreeAgreementProb B P := by
    simpa [plowDimPlanePointOracleSurface, hunpCons] using hPdecode
  have hfinal :
      patCons - mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 ≤
        unpCons - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 := by
    nlinarith [hbridge2, hslack]
  rw [hpatCons] at hfinal ⊢
  linarith [hfinal, hPdecode']

omit [Fintype Fˣ] in
/-- **Variant of `lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono` at the paper's
constant.**  The same statement with `Δ = mrTheorem21DeltaLowerBoundPaper`, the paper's own
`2⁷ · Δ_paper` normalization (coefficients `1`/`1`).  The Claim 2 loss is compared with it by
`lemma9_claimTwo_slack_loss_le_planePointSoundnessScale_exact`, which applies because
`mrDimensionTheta` is the paper's `16·(⁴√(k d/|F|) + ⁸√(1/|K|))`. -/
theorem lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono_paperTight
    {m d0 : ℕ} (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hpositive :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBoundPaper K F m d0) ≤
            lowDegreeAgreementProb B P := by
  classical
  have hm2 : 2 ≤ m := by omega
  let Aunp :=
    deterministicPlanePointOracleOfSpacePointAtCore
      (K := K) (F := F) (m := m) (d0 := d0) A c
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfield : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
    rw [div_lt_one hFpos]
    have hcard : (1048576 * m * d0 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hF
    have hmd : (d0 : ℝ) < (1048576 * m * d0 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have h2 : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0
      nlinarith
    linarith
  have hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B Aunp :=
    fixedCoreUnpatchedCoordIdentityStable
      (K := K) (F := F) (m := m) (d0 := d0) B A c hfield
  have hClaim2Flat :
      Claim2 K F
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B Aunp) d0 :=
    planeOracleClaim2At_bounded_of_regime (K := K) (F := F) (d0 := d0) (N := m)
      hd0 hK hF hPatchedStable hm2 (le_refl m)
      (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B Aunp hstable
  have hClaim2 :
      Claim2 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B Aunp) d0 := by
    rw [← plowDimPlaneOracleFlatSurface_coordIdentity
      (K := K) (F := F) (d0 := d0) B Aunp]
    exact hClaim2Flat
  set unpCons :=
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B Aunp sample) with hunpCons
  set patCons :=
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) with hpatCons
  have : DecidableEq K := Classical.decEq K
  have hbridge :
      patCons ≤
        unpCons + eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) := by
    have h1 :=
      eventProb_patchedAccepts_le_unpatchedAccepts_add_patchFire
        (K := K) (F := F) (m := m) (d0 := d0) B A c
    have h2 :=
      eventProb_patchFire_le_degenerateSpanSurrogate (K := K) (F := F) (m := m) c
    rw [hpatCons, hunpCons]
    show
        _ ≤
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c) sample) + _
    linarith
  have htheta :=
    eventProb_manifoldDegenerateSpanSurrogate_le_mrLemma9DimensionTheta
      (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0
  have hbridge2 : patCons ≤ unpCons + mrLemma9DimensionTheta K F m d0 := by linarith
  -- At the paper's theta scale the Claim 2 slack is bounded by the paper's `Δ_paper`
  -- (coefficients `1`/`1`).  `mrLemma9DimensionThetaExact` and
  -- `mrLemma9DimensionTheta` have the same body, so this is the same
  -- inequality read at the paper constant.
  have hslack :
      (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 +
          mrLemma9DimensionTheta K F m d0 ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 :=
    lemma9_claimTwo_slack_loss_le_planePointSoundnessScale_exact
      K F (m := m) (d := d0) hm2
  have hpat_pos :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 < patCons := by
    rw [hpatCons]; exact hpositive
  have hloss_lt :
      (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 < unpCons := by
    nlinarith [hpat_pos, hbridge2, hslack]
  rcases
      plowDimPlanePointOracleSurface_decoding_of_claim2_of_error_budget
        (K := K) (F := F) (m := m) (d0 := d0) hm2 B Aunp
        (error := (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0)
        hClaim2
        (by simpa [plowDimPlanePointOracleSurface, hunpCons] using hloss_lt)
        (le_refl _) with ⟨P, hPdeg, hPdecode⟩
  refine ⟨P, hPdeg, ?_⟩
  have hPdecode' :
      unpCons - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 ≤
        lowDegreeAgreementProb B P := by
    simpa [plowDimPlanePointOracleSurface, hunpCons] using hPdecode
  have hfinal :
      patCons - mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0 ≤
        unpCons - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 := by
    nlinarith [hbridge2, hslack]
  rw [hpatCons] at hfinal ⊢
  linarith [hfinal, hPdecode']


end UnpatchedReroute

omit [Fintype Fˣ] in
/--
Claim 9.1.1, Lemma 6.3 sampler-selection part, for a flat-indexed surface: the `Selection` of
the `q`-dimensional plane-oracle surface, for `2 ≤ q`.

Once Section 6 has produced a short list and Lemma 6.5 has collapsed the degrees to `≤ q*d`,
Lemma 6.3 and Corollary 5.6 select one candidate with global point agreement at least
`γ - (8q - 10)θ_q`.
-/
theorem claim1ToClaim2Selection
    {q m d0 : ℕ}
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A) :
    Selection K F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 := by
  -- The global selection statement (Lemma 6.3 / Corollary 5.6).
  exact
    planeOracleClaim1ToClaim2SelectionBoundary
      (K := K) (F := F) (d0 := d0) hq s B A hstable

omit [Fintype Fˣ] in
/--
Claim 9.1.2, the hyperplane going-up step: `GoingUpFor` holds for the `(k+1)`-dimensional
plane-oracle surface and its hyperplane restriction datum (for `2 ≤ k`, `d₀ ≥ 1` and the field
size bounds).

Given Claim2(k) on every hyperplane restriction, the restricted consistencies are averaged by
uniformity, and the Section 8 hyperplane-vs-point going-up theorem gives Claim1(k+1).
-/
theorem claim2ToClaim1GoingUpForRestriction
    {k m d0 : ℕ} (hk : 2 ≤ k) (hd0 : 1 ≤ d0)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (hK : 281474976710656 ≤ Fintype.card K)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A) :
    GoingUpFor K F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0
      (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A) := by
  -- The global going-up statement (Claim 9.1.2 / Lemma 8.3).
  exact
    planeOracleGoingUpBoundary
      (K := K) (F := F) (d0 := d0) hk hd0 hFq hK hk s B A hstable

omit [DecidableEq F] [Fintype Fˣ] in
/--
The represented plane-point decoder, once the patched plane-oracle surface is known to satisfy
Claim2.

Claim2 supplies a degree-`≤ m*d0` candidate at loss `(8m-10)θ_m`, and the paper's
plane-vs-point error term `2^7·Δ` dominates that loss
(`lemma9_claimTwo_loss_le_planePointSoundnessScale`).
-/
theorem fixedCorePatchedPlanePointDecoding_positive_of_planeOracleClaim2
    {m d0 : ℕ} (hm2 : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hClaim2 :
      Claim2 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c)) d0)
    (hpositive :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  classical
  let Aplane :=
    deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  let surface :=
    plowDimPlanePointOracleSurface
      (K := K) (F := F) (m := m) (d0 := d0) B Aplane
  have hClaim2_surface :
      Claim2 K F surface d0 := by
    change
      Claim2 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := m) (d0 := d0) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c)) d0
    exact hClaim2
  have hpositive_surface :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 <
        surface.consistency := by
    simpa [surface, Aplane, plowDimPlanePointOracleSurface] using hpositive
  have hloss :
      (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 :=
    lemma9_claimTwo_loss_le_planePointSoundnessScale
      (K := K) (F := F) (m := m) (d := d0) hm2
  rcases
      plowDimPlanePointOracleSurface_decoding_of_claim2_of_error_budget
        (K := K) (F := F) (m := m) (d0 := d0) hm2 B Aplane
        (error := mrPlanePointSoundnessConstant *
          mrTheorem21DeltaLowerBound K F m d0)
        hClaim2_surface
        hpositive_surface hloss with
    ⟨P, hPdeg, hPdecode⟩
  refine ⟨P, hPdeg, ?_⟩
  simpa [surface, Aplane, plowDimPlanePointOracleSurface] using hPdecode

omit [Fintype Fˣ] in
/--
The plane-vs-point decoding conclusion of Section 9 for the represented fixed-core oracle,
above the threshold: under the hypotheses of
`lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono`, if the patched fixed-core oracle
is accepted with probability `p > C·Δ`, some polynomial of degree `≤ m·d₀` agrees with `B` on at
least `p − C·Δ` of the points.

Lemma 9.1 is proved for the uniform flat-indexed plane sampler; the theorem following it in the
paper compares the represented tester distribution with that sampler and loses the probability
of dependent represented directions.  That comparison is why this statement concludes decoding
directly rather than asserting `FlatGeometry` for the represented surface.

`B` is an arbitrary point word, `A` is the deterministic fixed-core plane oracle, and the
probability is over represented samples `(z,y₁,y₂)`.  The case `p ≤ C·Δ` is handled in
`PCP.MRLowDegree.Section9.Lemma9` by the zero polynomial.

The proof is `lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono`.
-/
theorem lemma9_1_planePoint_highDegree_decoding_positiveBranch
    {m d0 : ℕ} (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * m * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PlowDimPlanePointOracle K F m' d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A'))
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hpositive :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  -- Lemma 10.1: `Claim2[m]` on the unpatched oracle
  -- (`fixedCoreUnpatchedCoordIdentityStable`), plus the patched−unpatched
  -- distribution split and the `θ_m`-slack bound.
  exact
    lemma9_1_planePoint_highDegree_decoding_positiveBranch_mono
      (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hF hPatchedStable B A c hpositive

end Section9

end

end
end PCP.MRLowDegree
