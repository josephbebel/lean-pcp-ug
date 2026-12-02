import PCP.MRLowDegree.Section9.Lemma9

/-!
# Plane-vs-point and subspace-vs-point soundness (Theorems 1 and 2)

Main theorems of the formalization of Moshkovitz–Raz (MR), "Sub-Constant Error Low Degree Test
of Almost Linear Size": the decoding and list-decoding clauses of the soundness theorems for the
plane-vs-point test (Theorem 1) and the subspace-vs-point test (Theorem 2).

## Main results

* `planeVsPoint_soundness_decoding`: the decoding clause (clause 1) of **Theorem 1**
  (Plane vs. Point Soundness), for `m ≥ 3`: if the fixed-core plane-point tester accepts with
  probability `γ`, there is a polynomial of degree `≤ m·d` agreeing with the point oracle with
  probability at least `γ − ε`.
* `planeVsPoint_soundness_decoding_baseTwo`: the `m = 2` case of the same clause, from the
  dimension-two base case `Claim2[2]` of the Section 9 induction.  The two theorems together
  cover the paper's range `m ≥ 2`.
* `subspaceVsPoint_soundness_decoding`: the decoding clause of **Theorem 2**
  (Subspace vs. Point Soundness, `m ≥ 3`), with the sharper degree bound `≤ d` for the
  SpacePoint sampler.
* `planeVsPoint_soundness_listDecoding_unconditional` and
  `subspaceVsPoint_soundness_listDecoding_fully_unconditional`: the list-decoding clause
  (clause 2) of Theorems 1 and 2, at degrees `m·d0` and `d0` respectively.
* `planeVsPoint_soundness_decoding_nonvacuous` and
  `subspaceVsPoint_soundness_decoding_nonvacuous`: the decoding clauses under field-size
  floors at which the soundness error is below `1`.

The soundness error is
`mrPlanePointSoundnessConstant · Δ` (Theorem 1) or `mrSubspacePointSoundnessConstant · Δ`
(Theorem 2), where `Δ = mrTheorem21DeltaLowerBound` is the lower bound
`m(8·⁸√(1/|H|) + 4·⁴√(md/|F|))` and `mrPlanePointSoundnessConstant = 128 = 2⁷` is the paper's
Theorem 1 constant; this is the paper's `ε` up to the coefficients `8` and `4`, which only
make it larger (see `mrTheorem21DeltaLowerBoundPaper_le`).

The decoding clauses are proved from the Section 9 induction
(`Section9.planeOracleLemma91_unconditional`, the paper's statement `Claim2[k]` for all `k`)
via `Section9.lemma9_1_planePoint_highDegree_decoding`, and from the degree consolidation of
Lemmas 10.1 and 10.2 via `Section9.deterministicSpacePointNonzero_decoding`.

## Implementation notes

* **List-decoding clause.**  All list-decoding theorems instantiate the §6.1 list-decoding
  theorem `PCP.subspaceLDT_listDecoding_of_decoding`, which produces the paper's list `L` of
  `≤ 2/δ'` polynomials of degree `≤ m·d0` (resp. `≤ d0`) with the clause-2 coverage
  `1 − δcov`.  Its main input is a decoder `PCP.IsSubspaceDecoder` over *every*
  point oracle (the modified oracle of the §6.1 oracle-modification step).

  - For `planeVsPoint_soundness_listDecoding_unconditional` (degree `m·d0`) this decoder is
    `isSubspaceDecoder_of_claim2`, which applies the Section 9 induction to the
    represented system `planePointSystemOfOracle` built from the *fixed* unpatched
    fixed-core plane oracle.  Paper §6.1 modifies only the point oracle (the plane oracle is
    fixed), and `Claim2[m]` is universal over all point words; the plane oracle's
    plane-table consistency holds for *every* point word
    (`PCP.MRLowDegree.fixedCoreUnpatchedCoordIdentityStable`).  This yields the *linear*
    decoder `g ↦ g − (8m−10)·θ`; the list-decoding theorem is generic in the decoding
    function.  Besides the field-size hypotheses of clause 1 (`hd0`/`hK`/`hFreg`) and
    `2 ≤ m`, the theorem takes the Schwartz–Zippel consistency-check bound `hSZ` and the slack
    conditions on `δcov`.
  - For `subspaceVsPoint_soundness_listDecoding_fully_unconditional` (degree `d0`) the
    decoder is `isSubspaceDecoder_of_lemma10_2`, from Lemma 10.2, which is
    likewise universal over point words.
  - `planeVsPoint_soundness_listDecoding` and `subspaceVsPoint_soundness_listDecoding`
    are generic forms over an abstract system `𝒮` that take a per-oracle Lemma 8.2
    list-provider hypothesis `prov` (the §8.1 pairwise count, §7.4 large-clique list and
    §6.2 cover mass of the paper's Lemma 8.2), with the *quadratic* decoder
    `g ↦ g² − 3ε₀`, via `planePoint_genericDecoder` and
    `Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs`;
    `subspaceVsPoint_soundness_listDecoding_unconditional` takes the decoder itself as a
    hypothesis.

* **Dimension hypothesis.**  Paper Theorem 1 holds for `m ≥ 2`.
  `planeVsPoint_soundness_decoding` is stated for `m ≥ 3` (a strengthened hypothesis, not a
  weakened conclusion): the degenerate-direction margin of the going-up step of Lemma 9.1 is
  obtained from the `m ≥ 3` margin `plowDimSection6DegenerateMarginBudget_of_three_le`, and at
  `m = 2` its patched SpacePoint oracle degenerates, since three vectors in `F²` are never
  independent.  The case `m = 2` is `planeVsPoint_soundness_decoding_baseTwo`: in `F²` a
  two-flat spans the whole space, so `Claim2[2]` (`Section9.planeOracleClaim2At_two`) is
  read out directly over a generic plane oracle with the plane-table-consistency
  hypothesis, with no field-size hypothesis.  Paper Theorem 2 requires `m ≥ 3`, matching
  `subspaceVsPoint_soundness_decoding`.

* **Cover-mass field-size assumption.**  The Chebyshev bound on the cover mass in the §8.3
  consolidation at the cover scale `2kd₀/|F|` follows from `|F|² < 8·|K|·d₀²`
  (`Section9.coverBudget_of_hMD`, a reading of the paper's regime `m·d ≥ |F|^{1−o(1)}` at that
  scale).  That is an upper bound on `|F|` relative to `|K|`; it is false in the inner
  `K = F` regime of the two-query PCP construction (where `|F| → ∞` with `|K|` fixed), and
  it is not assumed here.  Instead the cover-mass bound
  `2 < |K|·ρ⁴` is proved at the `|F|`-independent radius
  `ρ := goingUpCoverRadius K F k d0` (`goingUpCoverBudget_of_cardK`): the radius's subfield
  summand `2·mrFourthRoot(1/|K|)` alone forces `|K|·ρ⁴ ≥ 16 > 2`, for every `|F|`.  The
  theorems need only the subfield floor `hK : 2⁴⁸ ≤ |K|`, not any relation between `|K|`
  and `|F|`.

* **Plane-table consistency.**  The Section 9 statements `Claim1[k]`/`Claim2[k]`
  assume plane-table consistency
  (`PlowDimPlaneOracleStableOnTwoFlatRestrictions`): the plane oracle's nondegenerate
  dimension-two answers all factor through one global degree-`≤ d` polynomial.  This is the
  paper's standing assumption that the plane answer `A(s)` depends only on the plane `s`,
  not on its representation; without it the dimension-two base is false for an arbitrary
  represented oracle.  `planeVsPoint_soundness_decoding` does not take it as a hypothesis:
  for the deterministic *unpatched* restriction oracle it is
  `PCP.MRLowDegree.fixedCoreUnpatchedCoordIdentityStable`, with the difference between the
  patched and unpatched oracles charged at the distribution level as in the paper's Lemma 10.1
  (`lemma9_1_planePoint_highDegree_decoding_positiveBranch`).  The step of the Section 9
  induction in which the patched identity-flat target inherits two-flat stability from any
  stable `(s, B', A')` is `Section9.planePoint_hPatchedStable_unconditional`: the base-witness
  predicate does not depend on the word `B`, and `coordIdentity.relative t = t` reduces the
  oracle to a pullback.
-/

namespace PCP.MRLowDegree
section
open Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller PCP.MRLowDegree.Section9 Probability PCP.MRLowDegree.ReedMuller Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype Fˣ] in
/--
**Theorem 1 (Plane vs. Point Soundness), decoding clause (clause 1).**

The paper's hypothesis is `m ≥ 2`; here we assume the stronger `m ≥ 3` (see the module
docstring: the Lemma 9.1 degenerate-direction margin is obtained from the `m ≥ 3` bound;
the case `m = 2` is `planeVsPoint_soundness_decoding_baseTwo`).  For the
fixed-core patched plane-point oracle, if the represented `(z, y₁, y₂)` tester
accepts with probability `γ`, then there is a polynomial `Q` of degree `≤ m·d` with
`Pr_x[Q(x) = B(x)] ≥ γ - ε`, where `B` is the point word and
`ε = mrPlanePointSoundnessConstant · Δ = 2⁷·Δ` is the paper's Theorem 1 error.

This is `lemma9_1_planePoint_highDegree_decoding`, proved through the
Section 9 `Claim1`/`Claim2` induction.  The list-decoding clause (clause 2) is
`planeVsPoint_soundness_listDecoding_unconditional`.
-/
theorem planeVsPoint_soundness_decoding
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B Q :=
  Section9.lemma9_1_planePoint_highDegree_decoding
    (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg
    Section9.planePoint_hPatchedStable_unconditional B A c

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Theorem 1 (Plane vs. Point Soundness), decoding clause, dimension-two base
(`m = 2`).**

This is the `m = 2` case of the paper's range `m ≥ 2`.  In dimension two a represented
two-flat spans the whole ambient `F²`, so the plane oracle's local answers are already global
degree-`≤ d₀` bivariate polynomials, and the paper takes the single full-plane polynomial as
the decoder.  The proof reads out the dimension-two base `Section9.planeOracleClaim2At_two`
(the paper's `Claim2[2]`) at the identity flat via
`plowDimPlaneOracleFlatSurface_coordIdentity`, combined with the loss bound
`(8·2−10)·θ₂ = 6·θ₂ ≤ 128·Δ₂` (`lemma9_claimTwo_loss_le_planePointSoundnessScale`).

It is stated for a generic plane-point oracle `A` satisfying the standing
plane-table-consistency hypothesis
`PlowDimPlaneOracleStableOnTwoFlatRestrictions` (the same paper assumption the
Section 9 induction makes), not for the patched SpacePoint oracle of
`planeVsPoint_soundness_decoding`.  At `m = 2` the patched SpacePoint construction always
falls into its degenerate dependent case (three vectors in `F²` are never linearly
independent), where it copies the arbitrary point word `B`; the represented `(z,y₁,y₂)` test
then accepts with probability `1`, so the patched statement would be false for an arbitrary `B`.
No field-size hypotheses are needed.
-/
theorem planeVsPoint_soundness_decoding_baseTwo
    (B : ManifoldAmbient F 2 → F)
    (A : PlowDimPlanePointOracle K F 2 d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := 2)) B A) :
    ∃ Q : MvPolynomial (Fin 2) F,
      Q.totalDegree ≤ 2 * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := 2) B A sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F 2 d0) ≤
            lowDegreeAgreementProb B Q := by
  classical
  -- Read the proven `Claim2[2]` out at the identity flat.
  have hClaim2 :
      Claim2 K F
        (plowDimPlanePointOracleSurface
          (K := K) (F := F) (m := 2) (d0 := d0) B A) d0 := by
    have h :
        Claim2 K F
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0)
            (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := 2)) B A) d0 :=
      Section9.planeOracleClaim2At_two (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := 2)) B A hstable
    rwa [plowDimPlaneOracleFlatSurface_coordIdentity] at h
  by_cases hweak :
      eventProb (fun sample : PlowDimPlanePointSample K F 2 =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := 2) B A sample) ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F 2 d0
  · -- If the acceptance probability is at most the error, the zero polynomial works.
    exact
      exists_decoder_of_eventProb_le_error (F := F) (m := 2) B
        (fun sample : PlowDimPlanePointSample K F 2 =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := 2) B A sample)
        (D := 2 * d0) hweak
  · -- Otherwise apply `Claim2[2]` through the generic surface decoder.
    have hpositive := lt_of_not_ge hweak
    have hpositive_surface :
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F 2 d0 <
          (plowDimPlanePointOracleSurface
            (K := K) (F := F) (m := 2) (d0 := d0) B A).consistency := by
      simpa [plowDimPlanePointOracleSurface] using hpositive
    have hloss :
        (8 * (2 : ℝ) - 10) * mrLemma9DimensionTheta K F 2 d0 ≤
          mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F 2 d0 :=
      lemma9_claimTwo_loss_le_planePointSoundnessScale
        (K := K) (F := F) (m := 2) (d := d0) (by norm_num)
    rcases
        plowDimPlanePointOracleSurface_decoding_of_claim2_of_error_budget
          (K := K) (F := F) (m := 2) (d0 := d0) (by norm_num) B A
          (error := mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F 2 d0)
          hClaim2 hpositive_surface hloss with
      ⟨P, hPdeg, hPdecode⟩
    refine ⟨P, hPdeg, ?_⟩
    simpa [plowDimPlanePointOracleSurface] using hPdecode

/--
**Theorem 2 (Subspace vs. Point Soundness), decoding clause (clause 1).**

The hypothesis `m ≥ 3` is the paper's.  For the deterministic nonzero SpacePoint sampler, if
it accepts with probability `γ` then there is a polynomial `Q` of degree `≤ d` (the sharper
bound, not `m·d`) with `Pr_x[Q(x) = B(x)] ≥ γ - 3ε`, where `B` is the point word and
`3ε = mrSubspacePointSoundnessConstant · Δ = 3·2⁷·Δ` is the paper's
Theorem 2 error.

This is `deterministicSpacePointNonzero_decoding` under the quartic field-size condition
`formalMR21QuarticFieldBudget`, which plays the role of the paper's Theorem 2 field-size
hypothesis.  The list-decoding clause (clause 2) is
`subspaceVsPoint_soundness_listDecoding_fully_unconditional`.
-/
theorem subspaceVsPoint_soundness_decoding
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B Q :=
  Section9.deterministicSpacePointNonzero_decoding
    (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg
    Section9.planePoint_hPatchedStable_unconditional B A hfield

/-!
## List-decoding clause (clause 2)

The theorems below formalize the *list-decoding* clause (clause 2) of paper
Theorems 1 and 2.  They instantiate the §6.1 list-decoding theorem
`PCP.subspaceLDT_listDecoding_of_decoding` at a `PCP.SubspaceLDTSystem` `𝒮`.  It
produces, for every locality threshold `δcov` strictly above `ε₀ = √(d'/|F|)`, a list `L` of
at most `2/δ'` polynomials (`δ' = f(δcov−ε₀)−ε₀`) of total degree `≤ d'` such that

  `1 − δcov ≤ Pr_ω[ ¬(localVal ω = a₀ (pt ω)) ∨ ∃ Q ∈ L, subExplains Q ω ]`,

which is the paper's clause-2 coverage
`Pr[¬PlanePoint ∨ ∃ i (Qᵢ ≡ 𝒜)(affine)] ≥ 1 − δ − Oε`.

The input is a **generic-oracle decoder** `PCP.IsSubspaceDecoder 𝒮 d' f`: a decoder over
*every* point oracle `a` (the modified oracle of the §6.1 oracle-modification step), not just
the single deterministic oracle that clause 1 decodes.  In the paper this is the content of
**Lemma 8.2**, the same list provider used by the going-up chain of §8.3
(`Section9.goingUpLemma82ListProvider`).  `planePoint_genericDecoder` derives the decoder
from a per-oracle Lemma 8.2 list provider `prov`.

### The plane-point decoder from the Section 9 induction

The block below supplies the generic-oracle decoder without any provider hypothesis, for the
plane-point degree bound `m·d0`, from the Section 9 induction
(`planeOracleLemma91_unconditional`, the paper's `Claim2[k]` for all `k`).  The argument
(paper §6.1 / §9): the §6.1 oracle-modification step modifies only the *point* oracle `a`,
keeping the *plane* oracle `A` fixed; and `PlaneOracleClaim2At m d0` is
quantified over every point word `B` (with the plane oracle's
plane-table consistency fixed).  Identifying the point oracle `a` with
the point word `B` (`ManifoldAmbient F m = Fin m → F` definitionally), the
represented-surface system built from a *fixed table-consistent plane oracle*
`A` (`planePointSystemOfOracle A`) has, for every point oracle `a`:

* `consistency a = Pr_ω[eval(param, A ω) = a ω.1] ≤ surface(a, A).consistency`
  (the surface also accepts every sample with a degenerate direction, so
  this is a one-sided `≤`, in the favourable direction);
* `pointAgreementOracle a Q = surface(a, A).pointAgreement Q` (definitional).

Hence each `Claim2 (surface(a, A)) d0` (degree `≤ m·d0`, decoding function
`g ↦ g − (8m−10)·θ`) yields the abstract `IsSubspaceDecoder` clause at the same
*linear* decoding function; this is `isSubspaceDecoder_of_claim2`.
The decoding function differs from the quadratic Lemma 8.2 `g ↦ g²−3ε₀`; the
§6.1 theorem is generic in `f`, so the linear decoder is equally admissible (and
in fact yields a larger going-up slack `δ'`, hence a shorter list).  This argument
gives only the plane-point degree `m·d0`, not the sharper SpacePoint `d0` of Theorem 2,
which needs the Lemma 10.2 consolidation (see the SpacePoint block below).
-/

omit [Fintype Fˣ] in
/--
**The represented plane-point subspace-LDT system built from a fixed plane
oracle `A`** (the §6.1 model in which the point oracle is modified).

The sample space is the represented plane sampler
`PlowDimPlanePointSample K F m`; the sampled point is the plane base point
`ω.1`; the local value is the plane oracle's bivariate answer evaluated at the
plane base parameter, `eval(param, A ω)`; and `Q` explains the subspace of `ω`
exactly when `A ω` equals the represented-plane global restriction of `Q`.  The
explanation-soundness field is proved by
`eval_plowDimPlanePointGlobalRestriction_base`: an explaining `Q` matches the
local value at the sampled base point.

The plane oracle `A` is the *fixed* part (paper §6.1 keeps the plane oracle and
modifies the point oracle); the abstract point oracle `a` of
`PCP.IsSubspaceDecoder` ranges over all point words `B`. -/
noncomputable def planePointSystemOfOracle
    (A : PlowDimPlanePointOracle K F m d0) : PCP.SubspaceLDTSystem F m := by
  classical
  exact
  { Ω := PlowDimPlanePointSample K F m
    pt := fun ω => ω.1
    localVal := fun ω => MvPolynomial.eval (plowDimPlanePointParam F) (A ω)
    subExplains := fun Q ω =>
      A ω = plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) Q ω
    subExplains_pt := by
      intro Q ω hexpl
      rw [hexpl]
      exact (eval_plowDimPlanePointGlobalRestriction_base
        (K := K) (F := F) (m := m) Q ω).symm }

omit [Fintype Fˣ] in
/--
**Consistency comparison (one-sided, favourable direction).**  For the
represented plane-point system built from a fixed plane oracle `A`, the abstract
point-oracle consistency `Pr_ω[localVal ω = a ω.1]` is at most the surface
plane-vs-point consistency `Pr_ω[accepts a A ω]`.  This is `eventProb_mono`: the
value agreement `eval(param, A ω) = a ω.1` implies the acceptance
predicate `bad ω ∨ (eval(param, A ω) = a ω.1)` (the surface also accepts every
sample with a degenerate direction). -/
theorem planePointSystemOfOracle_consistency_le
    (A : PlowDimPlanePointOracle K F m d0) (a : (Fin m → F) → F) :
    (planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).consistency a ≤
      (plowDimPlanePointOracleSurface (K := K) (F := F) (m := m) (d0 := d0) a A).consistency := by
  refine eventProb_mono ?_
  intro ω hω
  exact Or.inr hω

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Point agreement (definitional).**  The abstract point agreement
`pointAgreementOracle a Q = Pr_x[a x = eval x Q]` equals the surface point
agreement `lowDegreeAgreementProb a Q`, which is the surface's `pointAgreement Q`
field. -/
theorem planePointSystemOfOracle_pointAgreement_eq
    (A : PlowDimPlanePointOracle K F m d0) (a : (Fin m → F) → F)
    (Q : MvPolynomial (Fin m) F) :
    PCP.pointAgreementOracle a Q =
      (plowDimPlanePointOracleSurface (K := K) (F := F) (m := m) (d0 := d0) a A).pointAgreement Q :=
  rfl

omit [Fintype Fˣ] in
/--
**The abstract subspace decoder from `Claim2[m]` of Section 9** (the paper's §6.1
model with a modified point oracle, plus the §9 induction).

From the flat-indexed `Claim2[m]`, quantified over all flats
(`PlaneOracleClaim2At m d0`, proved by
`planeOracleLemma91_unconditional`) and the plane oracle `A`'s
plane-table consistency (which does not depend on the word; see
`PlowDimPlaneOracleStableOnTwoFlatRestrictions.coordIdentity_iff`), the
represented plane-point system built from `A` admits an `IsSubspaceDecoder` at
degree `m·d0` with the *linear* decoding function `g ↦ g − (8m−10)·θ`.

For each point oracle `a`, applying `Claim2[m]` at the identity flat
(`plowDimPlaneOracleFlatSurface_coordIdentity`) to the surface
`plowDimPlanePointOracleSurface a A` yields a degree-`≤ m·d0` polynomial `P` with
surface point agreement `≥ γ − (8m−10)·θ`; `planePointSystemOfOracle_consistency_le`
lifts `γ ≤ 𝒮.consistency a` to `γ ≤ surface.consistency`, and
`planePointSystemOfOracle_pointAgreement_eq` transports the conclusion back to
`pointAgreementOracle a P`.  The §6.1 list-decoding theorem is generic in the decoding
function, so the linear `Claim2` decoder is admissible and gives a shorter list than the
quadratic Lemma 8.2 decoder. -/
theorem isSubspaceDecoder_of_claim2
    (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : PlaneOracleClaim2At (K := K) (F := F) m d0)
    (hStable : ∀ a : (Fin m → F) → F,
      PlowDimPlaneOracleStableOnTwoFlatRestrictions (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) a A) :
    PCP.IsSubspaceDecoder (planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A)
      (m * d0)
      (fun g => g - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0) := by
  intro a γ hγ_pos hγ_cons
  -- `Claim2` for the represented surface built from the point word `a` and the oracle `A`.
  have hC2 :
      Section9.Claim2 K F
        (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) a A) d0 :=
    hClaim2 (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) a A (hStable a)
  rw [plowDimPlaneOracleFlatSurface_coordIdentity (K := K) (F := F) (d0 := d0) a A] at hC2
  -- Lift `γ ≤ 𝒮.consistency a` to `γ ≤ surface.consistency`.
  have hγ_surf : γ ≤
      (plowDimPlanePointOracleSurface (K := K) (F := F) (m := m) (d0 := d0) a A).consistency :=
    le_trans hγ_cons
      (planePointSystemOfOracle_consistency_le (K := K) (F := F) (m := m) (d0 := d0) A a)
  obtain ⟨P, hPdeg, hPagree⟩ := hC2 hγ_pos hγ_surf
  refine ⟨P, ?_, ?_⟩
  · -- `P.totalDegree ≤ m·d0` (Claim2 gives `≤ m·d0` since the surface dimension is `m`).
    simpa [Nat.mul_comm] using hPdeg
  · -- Transport the surface point agreement back to `pointAgreementOracle a P`.
    rw [planePointSystemOfOracle_pointAgreement_eq (K := K) (F := F) (m := m) (d0 := d0) A a P]
    exact hPagree

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
**Generic-oracle decoder for the base plane-point system from a per-oracle
Lemma 8.2 provider (paper Lemma 8.2).**

For a subspace-LDT system `𝒮` over `Fin (k+1) → F` and any going-up degree `d'`,
*given* a per-oracle Lemma 8.2 list provider `prov` — which supplies, for every
point oracle `a` of subspace consistency `≥ γ > 0` (in the
`γ²−3ε₀ > 0` regime, `ε₀ = √(d'/|F|)`), the Lemma 8.2 input structure
`PCP.MRLowDegree.Lemma82Decoder.Lemma82OracleInput` (the §8.1 pairwise count, the
§7.4 large-clique list, the §6.2 distributional-oracle transport, and the
field-size condition) — every point oracle `a` of consistency `≥ γ` admits a
*single* polynomial `Q` of total degree `≤ d'` with point agreement `≥ f γ`,
where `f g = g² − 3ε₀`.  This is
`PCP.IsSubspaceDecoder 𝒮 d' (fun g => g² − 3ε₀)`, the Lemma 8.2 decoder for all
point oracles.

The universal quantifier over oracles is handled by
`PCP.MRLowDegree.Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs`; the geometric content
(constructing `prov`: the §7.4 large-clique list and §6.2 cover mass for the base plane-point
experiment, the same construction as `Section9.goingUpLemma82ListProvider` but at the base
dimension) is the hypothesis `prov`.  Some such hypothesis is necessary: for an arbitrary
`𝒮` with no §8.1/§7.4 structure no such decoder exists.

(`d' = m·d0` for the Plane-vs-Point tester of Theorem 1;
`d' = d0` for the sharper SpacePoint tester of Theorem 2.) -/
theorem planePoint_genericDecoder
    {k : ℕ} (𝒮 : PCP.SubspaceLDTSystem F (k + 1)) {d' : ℕ}
    (hd'pos : 1 ≤ d') (hFpos : 0 < Fintype.card F)
    (prov : ∀ (a : (Fin (k + 1) → F) → F) {γ : ℝ}, 0 < γ → γ ≤ 𝒮.consistency a →
      0 < γ ^ 2 - 3 * Real.sqrt (((d' : ℕ) : ℝ) / (Fintype.card F : ℝ)) →
      PCP.MRLowDegree.Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k)
        d' (Real.sqrt (((d' : ℕ) : ℝ) / (Fintype.card F : ℝ))) a γ) :
    PCP.IsSubspaceDecoder 𝒮 d'
      (fun g => g ^ 2 -
        3 * Real.sqrt (((d' : ℕ) : ℝ) / (Fintype.card F : ℝ))) := by
  -- `ε₀ = √(d'/|F|) > 0` since `d' ≥ 1` and `|F| > 0`.
  have hε₀_pos : 0 < Real.sqrt (((d' : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    apply Real.sqrt_pos.mpr
    have hd'R : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'pos
    have hFR : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hFpos
    positivity
  exact PCP.MRLowDegree.Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs
    (K := K) (F := F) (k := k) 𝒮 hε₀_pos prov

omit [Algebra K F] [Fintype Fˣ] in
/--
**Theorem 1 (Plane vs. Point Soundness), list-decoding clause (clause 2), provider form.**

For the plane-point subspace-LDT system `𝒮` (for instance the one built from the deterministic
patched plane-point sampler by `PCP.MRLowDegree.planePointSubspaceLDTSystem`) with fixed point
oracle `a₀`, the subspace Schwartz–Zippel input `hSZ`, and a locality threshold
`δcov` strictly above `ε₀ = √((m·d0)/|F|)` with the going-up slack
`δ' := f(δcov−ε₀)−ε₀ > 0` and `δ' ≥ 2ε₀` (`f g = g²−3ε₀`), there is a list `L`
of at most `2/δ'` polynomials, each of total degree `≤ m·d0`, with the paper's
list-decoding coverage

  `1 − δcov ≤ Pr_ω[ ¬(localVal ω = a₀ (pt ω)) ∨ ∃ Q ∈ L, subExplains Q ω ]`.

Proved via `PCP.subspaceLDT_listDecoding_of_decoding`; the decoder is
`planePoint_genericDecoder` (paper Lemma 8.2), built from the per-oracle Lemma 8.2
list-provider hypothesis `prov` (the §8.1/§7.4/§6.2 base construction).  The dimension is
written `k+1 ≥ 1`, the paper's `m`.  The version without `prov` is
`planeVsPoint_soundness_listDecoding_unconditional`.
-/
theorem planeVsPoint_soundness_listDecoding
    {k : ℕ} (hd' : (k + 1) * d0 + 3 ≤ Fintype.card F) (hd1 : 1 ≤ (k + 1) * d0)
    (𝒮 : PCP.SubspaceLDTSystem F (k + 1))
    (prov : ∀ (a : (Fin (k + 1) → F) → F) {γ : ℝ}, 0 < γ → γ ≤ 𝒮.consistency a →
      0 < γ ^ 2 -
        3 * Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) →
      PCP.MRLowDegree.Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k)
        ((k + 1) * d0)
        (Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) a γ)
    (hSZ : ∀ Q : MvPolynomial (Fin (k + 1)) F, Q.totalDegree ≤ (k + 1) * d0 →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧
          MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        (((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin (k + 1) → F) → F) {δcov : ℝ}
    (hδ_lo : Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' : 2 * Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      (fun g => g ^ 2 -
          3 * Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
          (δcov - Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < (fun g => g ^ 2 -
          3 * Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
          (δcov - Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin (k + 1)) F),
      (L.card : ℝ) ≤
        2 / ((fun g => g ^ 2 -
            3 * Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
            (δcov - Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ (k + 1) * d0) ∧
      1 - δcov ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
  have hFpos : 0 < Fintype.card F := by omega
  obtain ⟨L, hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := k + 1) 𝒮
      (d' := (k + 1) * d0) hd' hd1 (Nat.le_add_left 1 k)
      (f := fun g => g ^ 2 -
        3 * Real.sqrt ((((k + 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
      (planePoint_genericDecoder (K := K) (F := F) (k := k) (d' := (k + 1) * d0)
        𝒮 hd1 hFpos prov)
      hSZ a₀ hδ_lo hδ_hi hδ' hδ'_pos
  exact ⟨L, hLcard, hLdeg, hLcover⟩

omit [Fintype Fˣ] in
/--
**Theorem 1 (Plane vs. Point Soundness), list-decoding clause (clause 2).**

This is the version of `planeVsPoint_soundness_listDecoding` without the provider hypothesis
`prov`: the generic-oracle decoder comes from the Section 9 induction
(`planeOracleLemma91_unconditional`, the paper's `Claim2[m]`) via
`isSubspaceDecoder_of_claim2`.  The hypotheses are the field-size conditions of clause 1
(`hd0`, `hK`, `hFreg`), `2 ≤ m`, the Schwartz–Zippel consistency-check bound `hSZ`, and the
slack conditions `hδ'`, `hδ'_pos` on `δcov`.

The subspace-LDT system is the represented plane-point system built from
the *unpatched* deterministic fixed-core plane oracle
`deterministicPlanePointOracleOfSpacePointAtCore A c` (paper §6.1 keeps the plane
oracle fixed and modifies the point oracle, which here ranges over all point
words `a`).  Its plane-table consistency holds for *every* point word
(`fixedCoreUnpatchedCoordIdentityStable`), so `Claim2[m]` applies
uniformly, giving the *linear* decoder `g ↦ g − (8m−10)·θ`
(`θ = mrLemma9DimensionTheta K F m d0`).  The §6.1 theorem
`PCP.subspaceLDT_listDecoding_of_decoding` is generic in the decoding function,
so this gives the paper's clause-2 list `L` of at most `2/δ'` polynomials of
total degree `≤ m·d0` with the coverage `1 − δcov`.

(The sharper SpacePoint degree `d0` of Theorem 2 is not obtained this way; it
needs the per-oracle Lemma 10.2 consolidation, see
`subspaceVsPoint_soundness_listDecoding_fully_unconditional`.) -/
theorem planeVsPoint_soundness_listDecoding_unconditional
    (hm2 : 2 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (a₀ : (Fin m → F) → F) {δcov : ℝ}
    (hδ_lo : Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ m * d0 →
      eventProb (fun ω : (planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
            (deterministicPlanePointOracleOfSpacePointAtCore
              (K := K) (F := F) (m := m) (d0 := d0) A c)).Ω =>
        ¬ (planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
            (deterministicPlanePointOracleOfSpacePointAtCore
              (K := K) (F := F) (m := m) (d0 := d0) A c)).subExplains Q ω ∧
          MvPolynomial.eval
            ((planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c)).pt ω) Q =
            (planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c)).localVal ω) ≤
        (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ' : 2 * Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      (fun g => g - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0)
          (δcov - Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < (fun g => g - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0)
          (δcov - Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      (L.card : ℝ) ≤
        2 / ((fun g => g - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0)
            (δcov - Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ m * d0) ∧
      1 - δcov ≤ eventProb (fun ω : (planePointSystemOfOracle (K := K) (F := F) (m := m)
            (d0 := d0)
            (deterministicPlanePointOracleOfSpacePointAtCore
              (K := K) (F := F) (m := m) (d0 := d0) A c)).Ω =>
        ¬ ((planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c)).localVal ω =
            a₀ ((planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
              (deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c)).pt ω)) ∨
          ∃ Q ∈ L, (planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0)
            (deterministicPlanePointOracleOfSpacePointAtCore
              (K := K) (F := F) (m := m) (d0 := d0) A c)).subExplains Q ω) := by
  classical
  -- The fixed table-consistent plane oracle and its represented system.
  set Aor := deterministicPlanePointOracleOfSpacePointAtCore
    (K := K) (F := F) (m := m) (d0 := d0) A c with hAor
  set 𝒮 := planePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) Aor with hsys
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm2
  -- `d0/|F| < 1` from the field-regularity floor (needed for unpatched stability).
  have hFcard : 1048576 * m * d0 ≤ Fintype.card F := hFreg
  have hd0F : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
    have hFpos : (0 : ℕ) < Fintype.card F := by
      have : 0 < 1048576 * m * d0 := by positivity
      omega
    have hlt : d0 < Fintype.card F := by nlinarith [hmpos, hd0, hFcard, hmpos]
    rw [div_lt_one (by exact_mod_cast hFpos)]
    exact_mod_cast hlt
  -- `1 ≤ m·d0` and `m·d0+3 ≤ |F|`.
  have hd1 : 1 ≤ m * d0 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd3 : m * d0 + 3 ≤ Fintype.card F := by nlinarith [hFcard, hmpos, hd0]
  -- The generic Section 9 `Claim2[m]` quantifier.
  have hClaim2 : PlaneOracleClaim2At (K := K) (F := F) m d0 :=
    Section9.planeOracleClaim2At_bounded_of_regime
      (K := K) (F := F) (d0 := d0) (N := m) hd0 hK hFreg
      (fun hq => Section9.planePoint_hPatchedStable_unconditional hq)
      hm2 le_rfl
  -- Stability of the unpatched fixed-core oracle for every point word.
  have hStable : ∀ a : (Fin m → F) → F,
      PlowDimPlaneOracleStableOnTwoFlatRestrictions (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) a Aor := by
    intro a
    rw [hAor]
    exact PCP.MRLowDegree.fixedCoreUnpatchedCoordIdentityStable
      (K := K) (F := F) (m := m) (d0 := d0) a A c hd0F
  -- The generic decoder with linear decoding function `f`.
  have hDecode :
      PCP.IsSubspaceDecoder 𝒮 (m * d0)
        (fun g => g - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0) := by
    rw [hsys]
    exact isSubspaceDecoder_of_claim2 (K := K) (F := F) (m := m) (d0 := d0)
      Aor hClaim2 hStable
  obtain ⟨L, hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := m) 𝒮
      (d' := m * d0) hd3 hd1 hmpos
      (f := fun g => g - (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0)
      hDecode hSZ a₀ hδ_lo hδ_hi hδ' hδ'_pos
  exact ⟨L, hLcard, hLdeg, hLcover⟩

omit [Algebra K F] [Fintype Fˣ] in
/--
**Theorem 2 (Subspace vs. Point Soundness), list-decoding clause (clause 2), provider form.**

Identical to `planeVsPoint_soundness_listDecoding` but at the sharper degree bound `d0`
(the SpacePoint sampler).  Proved via
`PCP.subspaceLDT_listDecoding_of_decoding` at the SpacePoint subspace-LDT
system `𝒮`, with the generic-oracle decoder
`planePoint_genericDecoder` at degree `d0`, built from the per-oracle
Lemma 8.2 list-provider hypothesis `prov` (in the paper, the §8.1/§7.4/§6.2 base construction
together with the degree-`d0` consolidation of Lemma 10.2).  The dimension
is written `k+1 ≥ 1`, the paper's `m`.
-/
theorem subspaceVsPoint_soundness_listDecoding
    {k : ℕ} (hd' : d0 + 3 ≤ Fintype.card F) (hd1 : 1 ≤ d0)
    (𝒮 : PCP.SubspaceLDTSystem F (k + 1))
    (prov : ∀ (a : (Fin (k + 1) → F) → F) {γ : ℝ}, 0 < γ → γ ≤ 𝒮.consistency a →
      0 < γ ^ 2 - 3 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) →
      PCP.MRLowDegree.Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k)
        d0 (Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) a γ)
    (hSZ : ∀ Q : MvPolynomial (Fin (k + 1)) F, Q.totalDegree ≤ d0 →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧
          MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin (k + 1) → F) → F) {δcov : ℝ}
    (hδ_lo : Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' : 2 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      (fun g => g ^ 2 -
          3 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
          (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < (fun g => g ^ 2 -
          3 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
          (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin (k + 1)) F),
      (L.card : ℝ) ≤
        2 / ((fun g => g ^ 2 -
            3 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
            (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ d0) ∧
      1 - δcov ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
  have hFpos : 0 < Fintype.card F := by omega
  -- The generic decoder at the sharper degree `d0` (the degree-`d0` SpacePoint
  -- specialisation of paper Lemma 8.2 / the Lemma 10.2 consolidation).
  obtain ⟨L, hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := k + 1) 𝒮
      (d' := d0) hd' hd1 (Nat.le_add_left 1 k)
      (f := fun g => g ^ 2 -
        3 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
      (planePoint_genericDecoder (K := K) (F := F) (k := k) (d' := d0)
        𝒮 hd1 hFpos prov)
      hSZ a₀ hδ_lo hδ_hi hδ' hδ'_pos
  exact ⟨L, hLcard, hLdeg, hLcover⟩

omit [Algebra K F] [Fintype Fˣ] in
/--
**Theorem 2 (Subspace vs. Point Soundness), list-decoding clause (clause 2),
generic-decoder form at the sharp degree `d0`.**

The sharp SpacePoint degree `d0` is that of the intermediate degree-`d0` candidate list of
the paper's Lemma 10.2.  This is the analogue of
`subspaceVsPoint_soundness_listDecoding` without `prov`: it takes a generic-oracle
degree-`d0` decoder `PCP.IsSubspaceDecoder 𝒮 d0 f` directly as a hypothesis, rather than
the per-oracle Lemma 8.2 list-provider structure `prov` (from which
`planePoint_genericDecoder` builds such a decoder).  The list `L`, its size
`≤ 2/δ'`, the degree bound `≤ d0`, and the coverage `1 − δcov` come from the §6.1 theorem
`PCP.subspaceLDT_listDecoding_of_decoding`, as in the `prov` form.

This is a generic theorem over an arbitrary abstract `PCP.SubspaceLDTSystem`.  For the
SpacePoint system, `subspaceVsPoint_soundness_listDecoding_fully_unconditional`
below discharges `hDecode` and `hSZ` from the Lemma 10.2 degree collapse.  The decoding
function `f` is generic, matching the §6.1 theorem; the SpacePoint decoder yields the linear
function used below. -/
theorem subspaceVsPoint_soundness_listDecoding_unconditional
    {k : ℕ} (hd' : d0 + 3 ≤ Fintype.card F) (hd1 : 1 ≤ d0)
    (𝒮 : PCP.SubspaceLDTSystem F (k + 1)) {f : ℝ → ℝ}
    (hDecode : PCP.IsSubspaceDecoder 𝒮 d0 f)
    (hSZ : ∀ Q : MvPolynomial (Fin (k + 1)) F, Q.totalDegree ≤ d0 →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧
          MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (a₀ : (Fin (k + 1) → F) → F) {δcov : ℝ}
    (hδ_lo : Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' : 2 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      f (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < f (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin (k + 1)) F),
      (L.card : ℝ) ≤
        2 / (f (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ d0) ∧
      1 - δcov ≤ eventProb (fun ω : 𝒮.Ω =>
        ¬ (𝒮.localVal ω = a₀ (𝒮.pt ω)) ∨ ∃ Q ∈ L, 𝒮.subExplains Q ω) := by
  obtain ⟨L, hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := k + 1) 𝒮
      (d' := d0) hd' hd1 (Nat.le_add_left 1 k)
      (f := f) hDecode hSZ a₀ hδ_lo hδ_hi hδ' hδ'_pos
  exact ⟨L, hLcard, hLdeg, hLcover⟩

/-!
### The SpacePoint decoder at the sharp degree `d0` from Lemma 10.2

The block below supplies the generic-oracle decoder at the sharp degree `d0` (the
SpacePoint degree of Theorem 2) without any provider hypothesis, from
Lemma 10.2, which is universal over point words
(`deterministicSpacePointNonzero_decoding` in `PCP.MRLowDegree.Section9.Lemma9`,
which builds the Lemma 10.1 decoder `PlowDimLemma10_1SpacePointDecoder` with
`lemma10_1_spacePointNonzero_highDegree_decoder` and applies
`plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_formalMR21QuarticFieldBudget`).
The argument (paper §6.1 / §10): the §6.1 oracle-modification step modifies
only the *point* word `B`, keeping the *space* oracle `A` fixed; and
Lemma 10.2 is quantified over every point word `B` (with the space oracle `A`
fixed).  Identifying the abstract point oracle `a` of `PCP.IsSubspaceDecoder` with
the point word `B` (`ManifoldAmbient F m = Fin m → F` definitionally), the
represented SpacePoint system built from a *fixed* space oracle `A`
(`spacePointSystemOfOracle A`) has, for every point oracle `a`:

* `consistency a = Pr_R[A.value(view R)(query R) = a(query R)] ≤
    Pr_R[deterministicSpacePointNonzeroAccepts a A R]` (the test also accepts every sample
  with a degenerate direction, so this is a one-sided `≤`, in the favourable direction);
* `pointAgreementOracle a Q = lowDegreeAgreementProb a Q` (definitional).

Hence Lemma 10.2 (degree `≤ d0`, decoding error
`mrSubspacePointSoundnessConstant · Δ`) yields the abstract `IsSubspaceDecoder`
clause at the *linear* decoding function `g ↦ g − mrSubspacePointSoundnessConstant·Δ`
and the sharp degree `d0`; this is `isSubspaceDecoder_of_lemma10_2`.

The system's `subExplains Q R` is the *point-wise* explanation
`eval(query R) Q = A.value(view R)(query R)` ("`Q` matches the space oracle's local
answer at the sampled query point"), which is the paper's clause-2 explanation
specialised to the sampled point.  Its `hSZ` consistency-check mass is then
identically `0` (the event `¬subExplains Q ∧ eval(pt) Q = localVal` is empty by
construction), so `hSZ` needs no field-size hypothesis, as in the empty-event case of
`globalPoly_subspaceLDT_hSZ`.  The result therefore needs no `hSZ` hypothesis, unlike the
plane-point list-decoding theorem; its hypotheses are the field-size conditions of clause 1,
`formalMR21QuarticFieldBudget` and the slack conditions on `δcov`, at the sharper degree `d0`.
-/

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
**The represented SpacePoint subspace-LDT system built from a fixed space oracle
`A`** (the §6.1/§10 model in which the point word is modified).

The sample space is the nonzero manifold-LDT sampler
`ManifoldLDTNonzeroSample K F m`; the sampled point is the manifold query point
`query R = t₀ z + t₁ y₁ + t₂ y₂`; the local value is the space oracle's answer at
the query point on the sampled subspace; and `Q` explains the sample `R` exactly
when `Q` evaluated at the query point equals that local value (the point-wise
specialisation of the paper's affine explanation).  The explanation-soundness field
holds by definition.

The space oracle `A` is the *fixed* part (paper §6.1 keeps the space oracle and
modifies the point word); the abstract point oracle `a` of
`PCP.IsSubspaceDecoder` ranges over all point words `B`. -/
noncomputable def spacePointSystemOfOracle
    (A : DeterministicSpacePointOracle K F m d0) : PCP.SubspaceLDTSystem F m := by
  classical
  exact
  { Ω := ManifoldLDTNonzeroSample K F m
    pt := fun R => manifoldQuery (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)
    localVal := fun R =>
      A.value (spacePointSubspaceOfSample (K := K) (F := F)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))
        ⟨manifoldQuery (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
          manifoldQuery_mem_spacePointSpan (K := K) (F := F)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩
    subExplains := fun Q R =>
      MvPolynomial.eval
          (manifoldQuery (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)) Q =
        A.value (spacePointSubspaceOfSample (K := K) (F := F)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m) R))
          ⟨manifoldQuery (manifoldNonzeroToFull (K := K) (F := F) (m := m) R),
            manifoldQuery_mem_spacePointSpan (K := K) (F := F)
              (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)⟩
    subExplains_pt := by
      intro Q R hexpl
      exact hexpl }

/--
**Consistency comparison (one-sided, favourable direction).**  For the represented
SpacePoint system built from a fixed space oracle `A`, the abstract point-oracle
consistency `Pr_R[localVal R = a(pt R)]` is at most the SpacePoint acceptance
probability `Pr_R[deterministicSpacePointNonzeroAccepts a A R]`.  This is
`eventProb_mono`: the value agreement `localVal R = a(query R)` implies the
acceptance predicate `degenerate ∨ (localVal R = a(query R))` (the test also accepts
every sample with a degenerate direction). -/
theorem spacePointSystemOfOracle_consistency_le
    (A : DeterministicSpacePointOracle K F m d0) (a : ManifoldAmbient F m → F) :
    (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).consistency a ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) a A R) := by
  refine eventProb_mono ?_
  intro R hR
  exact Or.inr hR

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
**Point agreement (definitional).**  The abstract point agreement
`pointAgreementOracle a Q = Pr_x[a x = eval x Q]` equals `lowDegreeAgreementProb a Q`,
the agreement term in the conclusion of Lemma 10.2. -/
theorem spacePointSystemOfOracle_pointAgreement_eq
    (a : ManifoldAmbient F m → F) (Q : MvPolynomial (Fin m) F) :
    PCP.pointAgreementOracle a Q = lowDegreeAgreementProb a Q :=
  rfl

/--
**Schwartz–Zippel consistency-check bound for the SpacePoint system: identically
`0`.**  Because `subExplains Q R` is *defined* as the point-wise match
`eval(query R) Q = localVal R`, the §6.1 consistency-check event
`¬subExplains Q R ∧ eval(pt R) Q = localVal R` is empty (the two conjuncts are
contradictory), so its mass is `0 ≤ d0/|F|`.  No field-size hypothesis is needed (the
SpacePoint analogue of the explained case of `globalPoly_subspaceLDT_hSZ`). -/
theorem spacePointSystemOfOracle_hSZ
    (A : DeterministicSpacePointOracle K F m d0) :
    ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d0 →
      eventProb (fun R : (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        ¬ (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).subExplains Q R ∧
          MvPolynomial.eval
              ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R) Q =
            (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).localVal R) ≤
        ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  intro Q _hQ
  have hempty :
      (fun R : (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
          ¬ (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).subExplains Q R ∧
            MvPolynomial.eval
                ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R) Q =
              (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).localVal R) =
        fun _ => False := by
    funext R
    apply propext
    constructor
    · rintro ⟨hne, heq⟩
      exact hne heq
    · exact False.elim
  rw [hempty]
  have hzero :
      eventProb (fun _ : (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).Ω =>
        False) = 0 := by
    simp [eventProb, Probability.avg]
  rw [hzero]
  positivity

/--
**The abstract subspace decoder at the sharp degree `d0` from Lemma 10.2**
(the paper's §6.1 model with a modified point word, plus the degree-`d0` consolidation of §10).

Lemma 10.2 (`deterministicSpacePointNonzero_decoding`) is universal over point
words: under the clause-1 field-size hypotheses and `formalMR21QuarticFieldBudget` it decodes,
for every point word `B` with the space oracle `A` fixed, the SpacePoint acceptance
probability into one degree-`≤ d0` polynomial `P` with `acceptance −
mrSubspacePointSoundnessConstant·Δ ≤ lowDegreeAgreementProb B P`.  Hence the represented
SpacePoint system built from `A` admits an `IsSubspaceDecoder` at the sharp degree `d0` with
the *linear* decoding function `g ↦ g − mrSubspacePointSoundnessConstant·Δ`.

For each point oracle `a`, applying Lemma 10.2 at the point word `a`
yields a degree-`≤ d0` polynomial `P` with `Pr_R[accepts a A R] − soundnessError ≤
lowDegreeAgreementProb a P`; `spacePointSystemOfOracle_consistency_le` lifts
`γ ≤ 𝒮.consistency a` to `γ ≤ Pr_R[accepts a A R]`, and
`spacePointSystemOfOracle_pointAgreement_eq` transports the conclusion back to
`pointAgreementOracle a P`.  Chaining `f γ = γ − soundnessError ≤
acceptance − soundnessError ≤ pointAgreement` gives the decoder.  This is the
sharp-degree analogue of `isSubspaceDecoder_of_claim2`, with the degree collapse
already inside Lemma 10.2 (so it gives `d0`, not `m·d0`). -/
theorem isSubspaceDecoder_of_lemma10_2
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    PCP.IsSubspaceDecoder (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A)
      d0
      (fun g => g - mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) := by
  intro a γ _hγ_pos hγ_cons
  -- Lemma 10.2 (for every point word) at the point word `a`, space oracle `A`.
  obtain ⟨P, hPdeg, hPagree⟩ :=
    Section9.deterministicSpacePointNonzero_decoding
      (K := K) (F := F) (m := m) (d0 := d0) hm3 hd0 hK hFreg
      Section9.planePoint_hPatchedStable_unconditional a A hfield
  refine ⟨P, hPdeg, ?_⟩
  -- Lift `γ ≤ 𝒮.consistency a` to `γ ≤ acceptance`.
  have hγ_acc : γ ≤
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) a A R) :=
    le_trans hγ_cons
      (spacePointSystemOfOracle_consistency_le (K := K) (F := F) (m := m) (d0 := d0) A a)
  -- Transport the agreement conclusion back to `pointAgreementOracle a P`.
  rw [spacePointSystemOfOracle_pointAgreement_eq (m := m) a P]
  -- `f γ = γ − soundnessError ≤ acceptance − soundnessError ≤ lowDegreeAgreementProb a P`.
  simp only
  linarith [hPagree, hγ_acc]

/--
**Theorem 2 (Subspace vs. Point Soundness), list-decoding clause (clause 2), at the sharp
degree `d0`.**

This is the version of `subspaceVsPoint_soundness_listDecoding_unconditional` with neither
`prov`, `hDecode` nor `hSZ` as hypotheses: the generic-oracle decoder
comes from Lemma 10.2 (`deterministicSpacePointNonzero_decoding`) via
`isSubspaceDecoder_of_lemma10_2`, and the Schwartz–Zippel consistency-check input
`hSZ` is `spacePointSystemOfOracle_hSZ` (identically `0`).  The hypotheses are the
field-size conditions of clause 1 (`hm3`, `hd0`, `hK`, `hFreg`),
`formalMR21QuarticFieldBudget` (in the role of the paper's Theorem 2 field-size
hypothesis, as in `subspaceVsPoint_soundness_decoding`), and the slack conditions
`hδ'`, `hδ'_pos` on `δcov`.

The subspace-LDT system is the represented SpacePoint system built from the
fixed space oracle `A` (`spacePointSystemOfOracle A`; paper §6.1 keeps the space
oracle fixed and modifies the point word, which here ranges over all point words
`a`).  The §6.1 theorem `PCP.subspaceLDT_listDecoding_of_decoding` is generic in the
decoding function, so this gives the paper's clause-2 list `L` of at most `2/δ'`
polynomials of total degree `≤ d0` (the sharp degree, not `m·d0`) with the coverage
`1 − δcov`.  The decoding function is the linear `g ↦ g − mrSubspacePointSoundnessConstant·Δ`. -/
theorem subspaceVsPoint_soundness_listDecoding_fully_unconditional
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d0 ≤ Fintype.card F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0)
    (a₀ : ManifoldAmbient F m → F) {δcov : ℝ}
    (hδ_lo : Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδ_hi : δcov < 1)
    (hδ' : 2 * Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      (fun g => g - mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0)
          (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 <
      (fun g => g - mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0)
          (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
        Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) :
    ∃ L : Finset (MvPolynomial (Fin m) F),
      (L.card : ℝ) ≤
        2 / ((fun g => g - mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0)
            (δcov - Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ Q ∈ L, Q.totalDegree ≤ d0) ∧
      1 - δcov ≤ eventProb (fun R : (spacePointSystemOfOracle (K := K) (F := F) (m := m)
            (d0 := d0) A).Ω =>
        ¬ ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).localVal R =
            a₀ ((spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).pt R)) ∨
          ∃ Q ∈ L, (spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A).subExplains Q R) := by
  classical
  set 𝒮 := spacePointSystemOfOracle (K := K) (F := F) (m := m) (d0 := d0) A with hsys
  have hmpos : 0 < m := lt_of_lt_of_le (by norm_num) hm3
  -- `1 ≤ d0` and `d0 + 3 ≤ |F|` from the field-regularity floor.
  have hFcard : 1048576 * m * d0 ≤ Fintype.card F := hFreg
  have hd3 : d0 + 3 ≤ Fintype.card F := by nlinarith [hFcard, hmpos, hd0]
  -- The sharp-degree decoder from Lemma 10.2.
  have hDecode :
      PCP.IsSubspaceDecoder 𝒮 d0
        (fun g => g - mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) := by
    rw [hsys]
    exact isSubspaceDecoder_of_lemma10_2 (K := K) (F := F) (m := m) (d0 := d0)
      hm3 hd0 hK hFreg A hfield
  -- The Schwartz–Zippel consistency-check input (identically `0`).
  have hSZ : ∀ Q : MvPolynomial (Fin m) F, Q.totalDegree ≤ d0 →
      eventProb (fun R : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q R ∧
          MvPolynomial.eval (𝒮.pt R) Q = 𝒮.localVal R) ≤
        ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    rw [hsys]
    exact spacePointSystemOfOracle_hSZ (K := K) (F := F) (m := m) (d0 := d0) A
  obtain ⟨L, hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := m) 𝒮
      (d' := d0) hd3 hd0 hmpos
      (f := fun g => g - mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0)
      hDecode hSZ a₀ hδ_lo hδ_hi hδ' hδ'_pos
  exact ⟨L, hLcard, hLdeg, hLcover⟩

/-!
## Non-vacuous regime (`ε < 1`)

The displayed soundness error `ε = mrPlanePointSoundnessConstant · Δ = 2⁷·Δ`
(`Δ = mrTheorem21DeltaLowerBound`) is only an *informative* bound when `ε < 1`:
the conclusion `eventProb − ε ≤ agreement` is otherwise vacuous (it holds
trivially whenever `eventProb ≤ ε`, and `eventProb ∈ [0,1]`).

At the field-size floor `|K| = 2⁴⁸` of the general theorems above, the first summand
alone gives `ε = 2⁷·Δ ≥ 2⁷·m·8·2⁻⁶ = 16·m > 1`, so the conclusion there is trivially
true.  Because `Δ = m·(8·(1/|K|)^(1/8) +
4·(m·d/|F|)^(1/4))` has an overall factor of `m`, no `m`-independent floor
can force `ε < 1`.  The two corollaries below raise the floors to the
`m`- (and `d`-)dependent non-vacuity thresholds
`|K| ≥ 2¹⁰⁴·m⁸ = (2¹³·m)⁸` and `|F| ≥ 2⁴⁸·m⁵·d = (2¹²·m)⁴·m·d`,
which force `Δ ≤ 1/512`, hence `2⁷·Δ ≤ 1/4 < 1` (plane) and
`3·2⁷·Δ ≤ 3/4 < 1` (subspace).

These are *strengthened hypotheses*, not weakened conclusions: each new floor
implies the corresponding general-theorem floor
(`2¹⁰⁴·m⁸ ≥ 2⁴⁸` for `m ≥ 1`, and `2⁴⁸·m⁵·d ≥ 2²⁰·m·d`), so the corollaries
give the *same* decoding conclusion as the general theorems together with the
explicit non-vacuity certificate `ε < 1`.  No upper bound on `|F|` in terms of `|K|` is
assumed (see the module docstring), and the floors are jointly satisfiable (e.g. `m = 3`,
`d₀ = 1` and `K = F` with `|F| = 2¹²⁰` satisfy `hFreg`, `hK` and both floors, with
`ε ≈ 0.09 < 1`).
-/

omit [Field K] in
/-- The plane-point non-vacuity floor implies the general-theorem floor
`2⁴⁸ ≤ |K|`. -/
theorem planeVsPoint_nonvacuityKFloor_le_card
    (hm1 : 1 ≤ m) (hKnv : (2 : ℕ) ^ 104 * m ^ 8 ≤ Fintype.card K) :
    (281474976710656 : ℕ) ≤ Fintype.card K := by
  have hbase : (281474976710656 : ℕ) ≤ (2 : ℕ) ^ 104 * m ^ 8 := by
    have hm8 : 1 ≤ m ^ 8 := Nat.one_le_pow _ _ hm1
    calc (281474976710656 : ℕ) = 2 ^ 48 := by norm_num
      _ ≤ 2 ^ 104 := by norm_num
      _ = 2 ^ 104 * 1 := by ring
      _ ≤ 2 ^ 104 * m ^ 8 := by exact Nat.mul_le_mul_left _ hm8
  exact hbase.trans hKnv

omit [Field F] [DecidableEq F] [Fintype Fˣ] in
/-- The plane-point non-vacuity floor implies the general-theorem
field-regularity floor `2²⁰·m·d ≤ |F|`. -/
theorem planeVsPoint_nonvacuityFFloor_le_card
    (hm1 : 1 ≤ m) (hFnv : (2 : ℕ) ^ 48 * m ^ 5 * d0 ≤ Fintype.card F) :
    1048576 * m * d0 ≤ Fintype.card F := by
  have hbase : 1048576 * m * d0 ≤ (2 : ℕ) ^ 48 * m ^ 5 * d0 := by
    have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ hm1
    have hstep : 1048576 * m ≤ 2 ^ 48 * m ^ 5 := by
      calc 1048576 * m = 2 ^ 20 * m := by ring
        _ ≤ 2 ^ 48 * m := by exact Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ 48 * m * 1 := by ring
        _ ≤ 2 ^ 48 * m * m ^ 4 := Nat.mul_le_mul_left _ hm4
        _ = 2 ^ 48 * m ^ 5 := by ring
    exact Nat.mul_le_mul_right _ hstep
  exact hbase.trans hFnv

omit [Fintype Fˣ] in
/--
**Theorem 1 (Plane vs. Point Soundness), decoding clause, non-vacuous regime.**

Same decoding conclusion as `planeVsPoint_soundness_decoding`, but at the
`m`-dependent non-vacuity floors `|K| ≥ 2¹⁰⁴·m⁸` and `|F| ≥ 2⁴⁸·m⁵·d₀`.  These
strengthen (imply) the general-theorem floors, and additionally certify that the
displayed soundness error `ε = mrPlanePointSoundnessConstant · Δ = 2⁷·Δ`
satisfies `ε < 1`, so the bound `eventProb − ε ≤ agreement` is informative
(not trivially true). -/
theorem planeVsPoint_soundness_decoding_nonvacuous
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hKnv : (2 : ℕ) ^ 104 * m ^ 8 ≤ Fintype.card K)
    (hFnv : (2 : ℕ) ^ 48 * m ^ 5 * d0 ≤ Fintype.card F)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1 ∧
      ∃ Q : MvPolynomial (Fin m) F,
        Q.totalDegree ≤ m * d0 ∧
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
              plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
                (deterministicPlanePointOracleOfSpacePointAtCorePatched
                  (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
            (mrPlanePointSoundnessConstant *
              mrTheorem21DeltaLowerBound K F m d0) ≤
              lowDegreeAgreementProb B Q := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm3
  have hK : (281474976710656 : ℕ) ≤ Fintype.card K :=
    planeVsPoint_nonvacuityKFloor_le_card (m := m) hm1 hKnv
  have hFreg : 1048576 * m * d0 ≤ Fintype.card F :=
    planeVsPoint_nonvacuityFFloor_le_card (m := m) (d0 := d0) hm1 hFnv
  refine ⟨?_, planeVsPoint_soundness_decoding
    (K := K) (F := F) (m := m) (d0 := d0)
    hm3 hd0 hK hFreg B A c⟩
  exact PCP.MRLowDegree.mrPlanePointSoundnessError_lt_one_of_floors
    (K := K) (F := F) (m := m) (d := d0) (by omega) hKnv hFnv

/--
**Theorem 2 (Subspace vs. Point Soundness), decoding clause, non-vacuous
regime.**

Same decoding conclusion as `subspaceVsPoint_soundness_decoding`, but at the
`m`-dependent non-vacuity floors `|K| ≥ 2¹⁰⁴·m⁸` and `|F| ≥ 2⁴⁸·m⁵·d₀`, with the
additional certificate that the displayed soundness error
`3ε = mrSubspacePointSoundnessConstant · Δ = 3·2⁷·Δ` satisfies `3ε < 1`. -/
theorem subspaceVsPoint_soundness_decoding_nonvacuous
    (hm3 : 3 ≤ m) (hd0 : 1 ≤ d0)
    (hKnv : (2 : ℕ) ^ 104 * m ^ 8 ≤ Fintype.card K)
    (hFnv : (2 : ℕ) ^ 48 * m ^ 5 * d0 ≤ Fintype.card F)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1 ∧
      ∃ Q : MvPolynomial (Fin m) F,
        Q.totalDegree ≤ d0 ∧
          eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
              deterministicSpacePointNonzeroAccepts
                (K := K) (F := F) (m := m) B A R) -
            (mrSubspacePointSoundnessConstant *
              mrTheorem21DeltaLowerBound K F m d0) ≤
              lowDegreeAgreementProb B Q := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm3
  have hK : (281474976710656 : ℕ) ≤ Fintype.card K :=
    planeVsPoint_nonvacuityKFloor_le_card (m := m) hm1 hKnv
  have hFreg : 1048576 * m * d0 ≤ Fintype.card F :=
    planeVsPoint_nonvacuityFFloor_le_card (m := m) (d0 := d0) hm1 hFnv
  refine ⟨?_, subspaceVsPoint_soundness_decoding
    (K := K) (F := F) (m := m) (d0 := d0)
    hm3 hd0 hK hFreg B A hfield⟩
  exact PCP.MRLowDegree.mrSubspacePointSoundnessError_lt_one_of_floors
    (K := K) (F := F) (m := m) (d := d0) (by omega) hKnv hFnv

end

end
end PCP.MRLowDegree
