import PCP.MRLowDegree.Section9.Claim91.Proofs
import PCP.MRLowDegree.Section9.Claim91.ViaSection6
import PCP.MRLowDegree.Section6.FlatListProduction
import PCP.MRLowDegree.Section6.ShiftEquivariance
import PCP.MRLowDegree.Section6.SameViewPointwise
import PCP.MRLowDegree.DimensionInduction.BaseClaimFlatIndexed
import PCP.MRLowDegree.Section6.PatchCollisionBudget
import PCP.MRLowDegree.Section8.FixedCore
import PCP.MRLowDegree.Section8.Relation
import PCP.MRLowDegree.Section8.Carrier.PolynomialView
import PCP.MRLowDegree.Section8.Carrier.ChartChange
import PCP.MRLowDegree.Section8.Spotting.SuccessCoverWired
import PCP.MRLowDegree.Section8.Lemma82.Engine
import PCP.MRLowDegree.Section8.Lemma81Fibration
import PCP.MRLowDegree.Section8.Lemma82.Eq5EventDecomposition
import PCP.MRLowDegree.SpacePoint.FlatIndexed.BaseConcrete
import PCP.MRLowDegree.Section7.Lemma73.Carrier
import PCP.LDT.Graph.Partition
import PCP.LDT.GraphDeletion.FiniteTraceStageAccounting
import PCP.MRLowDegree.Section7.Selection.FieldDischarge
import PCP.MRLowDegree.Section7.ListDecoding.GeometryLocal
import PCP.MRLowDegree.Section7.Frame.SelectionDatum
import PCP.MRLowDegree.Section7.Frame.Geometry
import PCP.MRLowDegree.Section7.ListDecoding.CarrierIntersection
import PCP.MRLowDegree.Section8.Lemma83
import PCP.MRLowDegree.Section8.Lemma82.Eq5CoverMass
import PCP.MRLowDegree.Section8.Lemma82.Decoder
import PCP.MRLowDegree.Section8.Lemma82.Regime
import PCP.MRLowDegree.Section8.Lemma82.CoverRadius
import PCP.MRLowDegree.Section8.Lemma82.Provider
import PCP.MRLowDegree.Section8.Lemma82.ListDatum
import Probability.Events.Zero
import PCP.MRLowDegree.Section4.SchwartzZippel
import PCP.MRLowDegree.Section8.FiniteGeometrySteps
import PCP.MRLowDegree.Sampling.InternalLineDecomposition
import PCP.MRLowDegree.Sampling.InternalLineNonzeroMarginal
import PCP.MRLowDegree.Sampling.FlagTranspose

/-!
# Lemma 9.1 of Moshkovitz–Raz via the global Claim1[k]/Claim2[k] statements

This module proves Lemma 9.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, through the *global* `Claim1[k]`/`Claim2[k]`
statements of `PCP.MRLowDegree.Section9.Claim91.Statements`, quantified over all plane oracles
of a given dimension, rather than through a per-surface recursion.

The global assembly `planeOracleLemma91_of_boundaries`
(`PCP.MRLowDegree.Section9.Claim91.Proofs`) takes:

* a dimension-two base, valid for *plane-table* oracles, i.e. carrying the
  plane-table-consistency hypothesis `PlowDimPlaneOracleStableOnTwoFlatRestrictions`, the
  paper's standing assumption that `A(s)` depends only on the plane `s` (paper: "Claim₁[2]
  holds by taking `Q` to be `A(s)` for the only plane `s`").  This base is
  `planeOracleClaim2At_two`; for an arbitrary represented oracle it is false (see its
  docstring);
* the three plane-table-conditioned Section 6/8 step statements
  `PlaneOracleClaim1ToClaim2ListBoundary`, `PlaneOracleClaim1ToClaim2SelectionBoundary` and
  `PlaneOracleGoingUpBoundary`.

This file supplies those four inputs.  The three step statements are reduced to the paper's
Lemma 6.1 Schwartz--Zippel point/plane leak, the Lemma 6.3 / Corollary 5.6 selection, and the
Lemma 8.3 going-up step, and assembled into `planeOracleLemma91` and
`planeOracleLemma91_unconditional`.  Both still take one paper step as a hypothesis: that
the Lemma 6.1 patched surface inherits plane-table consistency (`hPatchedStable`, a field of
`PlaneOracleSection6ListResidual` in `planeOracleLemma91`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.Graph PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller

noncomputable section

/- Shared universe variable used to tie the `Pair` sample-space universe of
`PlaneOracleGoingUpLinearDatum` to the `Ω` universe of the underlying
`PCP.SubspaceLDTSystem` in the §8.3 going-up constructions.  Binding `F` at this
explicit universe lets the going-up geometry carry the polymorphic sample space
`Σ h, (Fin k → F)`. -/
universe u

variable {K : Type*} {F : Type u} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace Section9

/-! ## Dimension-two base (paper `Claim₁[2]`) -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
The content of paper `Claim₁[2]`, isolated as a lemma over the plane-table-consistency
witness.

Given one represented two-flat `s`, a point word `B`, and a plane oracle `A`,
together with the paper's single-plane base witness
`PlowDimPlaneOracleFlatIndexedBaseWitness` — i.e. a degree-`≤ d0` polynomial
whose nondegenerate local restrictions match `A` (`local_eq`) — the flat-indexed
surface satisfies `Claim2[2]`.

This is the paper's "take `Q := A(s)` for the only plane `s`", supplied directly as
`Claim2[2]` (no Section 6 list at the base): the witness is the single plane polynomial, and
point agreement dominates consistency up to the degenerate direction-pair mass
(`PlowDimPlaneOracleFlatIndexedBaseWitness.consistency_le_pointAgreement_add_bad`),
which is charged to the `6θ_2` Claim 2 loss (`MRLemma9BaseClaim1Data.toClaim2`).
-/
theorem planeOracleClaim2At_two_of_baseWitness
    {m : ℕ}
    (s : SubfieldAffineFlat K F 2 m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (data : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A) :
    Claim2 K F
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 :=
  MRLemma9BaseClaim1Data.toClaim2
    (K := K) (F := F) (d0 := d0) data.toBaseClaim1Data

omit [DecidableEq F] [Fintype Fˣ] in
/--
Paper `Claim₁[2]` for flat-indexed plane oracles.

Paper source: proof of Lemma 9.1 — "Claim₁[2] holds by taking `Q` to be
`A(s)` for the only plane `s`".  In dimension two the set `S₂²` of represented
two-flats is the single ambient plane `s`, so the paper takes `Q := A(s)`, the
plane-oracle's *single* local polynomial of degree `≤ d ≤ 2(2-1)d`.  Then
`Pr_x[Q(x) = A(x)]` equals the plane-vs-point consistency
`Pr_x[A(s)(x) = A(x)]` and the `8·2-16 = 0` theta slack makes the loss vanish,
so point agreement is exactly the consistency mass.

In the paper the plane answer `A(s)` is a *single*
polynomial for the unique plane `s`, because `A` is a plane-table
oracle: `A(s)` depends only on the plane, not on its representation.  For an
*arbitrary* represented `A : PlowDimPlanePointOracle` (a function of the whole
sample `(point, dir₁, dir₂)`) this base case would be **false** — take `B` an
arbitrary high-degree word and `A sample := C (B sample.1)` the constant
bivariate `= B(point)`; then `consistency = 1` yet no low-degree `Q` agrees with
generic `B`, so `pointAgreement Q ≪ 1 = consistency`.  `PlaneOracleClaim1At`
therefore carries the *plane-table-consistency* hypothesis
`PlowDimPlaneOracleStableOnTwoFlatRestrictions`, exactly the content of
`PCP.MRLowDegree.PlowDimPlaneOracleFlatIndexedBaseWitness` (`local_eq` only; the
degenerate direction-pair case is charged to the error, not forced into
agreement).  Restricting that hypothesis along
the identity coordinate flat (`.baseWitness`) recovers the single-plane witness,
and `planeOracleClaim2At_two_of_baseWitness` (`MRLemma9BaseClaim1Data.toClaim2`)
closes the base directly as `Claim2[2]`: the degenerate mass is charged to the
`6θ_2` Claim 2 loss.  The hypothesis is discharged for the deterministic
*unpatched* restriction oracle fed to the induction via
`PCP.MRLowDegree.fixedCoreUnpatchedCoordIdentityStable` (which never inspects
`B`), with the patched−unpatched gap charged at the distribution level in
`lemma9_1_planePoint_highDegree_decoding_positiveBranch`.
-/
theorem planeOracleClaim2At_two : PlaneOracleClaim2At (K := K) (F := F) 2 d0 := by
  intro m s B A hstable
  -- The dimension-two base: restrict the plane-table consistency `hstable` along the
  -- identity coordinate flat to get the paper's single-plane base witness, then apply
  -- `planeOracleClaim2At_two_of_baseWitness` (the degenerate direction-pair mass is charged to
  -- the `6θ_2` Claim 2 loss).  This is the paper's "take `Q := A(s)` for the only plane `s`".
  exact planeOracleClaim2At_two_of_baseWitness
    (K := K) (F := F) (d0 := d0) s B A
    (PlowDimPlaneOracleStableOnTwoFlatRestrictions.baseWitness
      (K := K) (F := F) (d0 := d0) hstable)

/-! ## Field-size regime arithmetic (paper standing field-size assumption) -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
The paper degree regime `(2(q-1)d₀)/|F| < 1` from the field-size lower bound
`2^20·q·d₀ ≤ |F|` (the paper's standing assumption `d ≪ |F|` of Theorem 1).
-/
theorem mrLemma9PlaneOracle_degree_lt_one_of_card_ge
    {q d0 : ℕ}
    (hF : 1048576 * q * d0 ≤ Fintype.card F) :
    ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
  classical
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  rw [div_lt_one hcardF_pos]
  have hnat : 2 * (q - 1) * d0 < Fintype.card F := by
    by_cases hd0 : d0 = 0
    · subst hd0; simpa using Fintype.card_pos
    · by_cases hq0 : q = 0
      · subst hq0; simpa using Fintype.card_pos
      · have hq1 : 1 ≤ q := by omega
        have hd1 : 1 ≤ d0 := by omega
        have hstep : 2 * (q - 1) < 1048576 * q := by omega
        have h1 : 2 * (q - 1) * d0 < 1048576 * q * d0 := by
          have := Nat.mul_lt_mul_of_lt_of_le hstep (le_refl d0) hd1
          calc 2 * (q - 1) * d0 = (2 * (q - 1)) * d0 := by ring
            _ < (1048576 * q) * d0 := this
            _ = 1048576 * q * d0 := by ring
        omega
  exact_mod_cast hnat

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The paper theta regime `θ_q ≤ 4` from the field-size lower bounds
`2^48 ≤ |K|` and `2^20·q·d₀ ≤ |F|`.

The field-direction fourth-root summand is bounded `(q d₀/|F|)^{1/4} ≤ 1/32`,
and the eighth-root subfield summand is bounded `(1/|K|)^{1/8} ≤ 1/64`, which needs
`|K| ≥ 64^8 = 2^48`.  Hence
`θ_q = 16((q d₀/|F|)^{1/4} + (1/|K|)^{1/8}) ≤ 16·(1/32 + 1/64) ≤ 4`.

These are the paper's standing field-size assumptions (Theorem 1: `|H|` and `|F|` large
relative to the degree).
-/
theorem mrLemma9DimensionTheta_le_four_of_card_ge
    {q d0 : ℕ}
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * q * d0 ≤ Fintype.card F) :
    mrLemma9DimensionTheta K F q d0 ≤ 4 := by
  classical
  unfold mrLemma9DimensionTheta mrDimensionTheta
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
  have hcardK_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
  -- field-direction summand: (q d₀/|F|) ≤ (1/32)^4 = 1/1048576, hence root ≤ 1/32
  have hqd_le : (q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) ≤ (1 / 32 : ℝ) ^ (4 : ℕ) := by
    have hkd_eq : (q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) =
        ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by push_cast; ring
    rw [hkd_eq]
    have h4 : ((1 : ℝ) / 32) ^ (4 : ℕ) = 1 / 1048576 := by norm_num
    rw [h4, div_le_div_iff₀ hcardF_pos (by norm_num : (0 : ℝ) < 1048576)]
    have hnat : q * d0 * 1048576 ≤ 1 * Fintype.card F := by
      have heq : 1048576 * q * d0 = q * d0 * 1048576 := by ring
      omega
    have hcast : ((q * d0 : ℕ) : ℝ) * 1048576 ≤ 1 * (Fintype.card F : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsqrt_kd_le :
      mrFourthRoot ((q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) ≤ 1 / 32 := by
    have h := mrFourthRoot_le hqd_le
    calc mrFourthRoot ((q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)))
        ≤ mrFourthRoot ((1 / 32 : ℝ) ^ (4 : ℕ)) := h
      _ = 1 / 32 := by
          unfold mrFourthRoot
          rw [show ((1 : ℝ) / 32) ^ (4 : ℕ) = (((1 : ℝ) / 32) ^ (2 : ℕ)) ^ (2 : ℕ) by ring,
            Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  -- subfield summand (eighth root): (1/|K|) ≤ (1/64)^8 = 1/2^48, hence root ≤ 1/64
  have hK_le : (1 : ℝ) / (Fintype.card K : ℝ) ≤ (1 / 64 : ℝ) ^ (8 : ℕ) := by
    have h8 : ((1 : ℝ) / 64) ^ (8 : ℕ) = 1 / 281474976710656 := by norm_num
    rw [h8, div_le_div_iff₀ hcardK_pos (by norm_num : (0 : ℝ) < 281474976710656)]
    have hcast : (281474976710656 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hK
    linarith
  have hsqrt_K_le :
      mrEighthRoot (1 / (Fintype.card K : ℝ)) ≤ 1 / 64 := by
    have h := mrEighthRoot_le hK_le
    calc mrEighthRoot (1 / (Fintype.card K : ℝ))
        ≤ mrEighthRoot ((1 / 64 : ℝ) ^ (8 : ℕ)) := h
      _ = 1 / 64 := by
          unfold mrEighthRoot mrFourthRoot
          rw [show ((1 : ℝ) / 64) ^ (8 : ℕ) =
                ((((1 : ℝ) / 64) ^ (2 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ) by ring,
            Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
            Real.sqrt_sq (by norm_num)]
  nlinarith [hsqrt_kd_le, hsqrt_K_le, mrFourthRoot_nonneg
      (x := (q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))),
    mrEighthRoot_nonneg (x := 1 / (Fintype.card K : ℝ))]

/-! ## §7.3 Lemma 7.3 step-1 sampling threshold (Markov regime) -/

/-- Pure numeric core of the §7.3 Lemma 7.3 sampling threshold.  With `cA ≥ cF` (slice at
least the field), `cB ≥ cK` (direction at least the subfield), and `0 < t < 4` for
`t = 2P/cF + 1/cK`, the Markov density `2P/cA + 1/cB` lies strictly below the
call-site half-bound `2·√t = (8√t)/4`. -/
theorem mrLemma73Threshold_numeric_core
    (P : ℕ) (cF cK cA cB : ℝ)
    (hF : 0 < cF) (hK : 0 < cK)
    (hA : cF ≤ cA) (hB : cK ≤ cB)
    (ht_lt_four : (2 * P : ℝ) / cF + 1 / cK < 4) :
    (2 * P : ℝ) / cA + 1 / cB <
      2 * Real.sqrt ((2 * P : ℝ) / cF + 1 / cK) := by
  set t : ℝ := (2 * P : ℝ) / cF + 1 / cK with ht
  have hcA : 0 < cA := lt_of_lt_of_le hF hA
  have hcB : 0 < cB := lt_of_lt_of_le hK hB
  have hP0 : (0 : ℝ) ≤ (2 * P : ℝ) := by positivity
  have hle1 : (2 * P : ℝ) / cA ≤ (2 * P : ℝ) / cF :=
    div_le_div_of_nonneg_left hP0 hF hA
  have hle2 : (1 : ℝ) / cB ≤ 1 / cK := one_div_le_one_div_of_le hK hB
  have hLHS : (2 * P : ℝ) / cA + 1 / cB ≤ t := by rw [ht]; linarith
  have ht_pos : 0 < t := by rw [ht]; positivity
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_lt : Real.sqrt t < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (le_of_lt ht_pos) ht_lt_four
  have ht_sq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht_pos)
  have key : t < 2 * Real.sqrt t := by nlinarith [hsqrt_pos, hsqrt_lt, ht_sq]
  linarith

/-- The §7.3 regime bound `t < 4` for `t = 2P/|F| + 1/|K|`, from the standing
field-size lower bounds `2^20·P ≤ |F|` and `1 ≤ |K|`. -/
theorem mrLemma73Threshold_lt_four
    (P : ℕ) (cF cK : ℝ)
    (hF : 0 < cF) (hK : 0 < cK)
    (hregF : (1048576 * P : ℝ) ≤ cF) (hregK : (1 : ℝ) ≤ cK) :
    (2 * P : ℝ) / cF + 1 / cK < 4 := by
  have h1 : (2 * P : ℝ) / cF ≤ 2 := by
    rcases Nat.eq_zero_or_pos P with hP | hP
    · simp [hP]
    · rw [div_le_iff₀ hF]
      have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
      nlinarith [hregF]
  have h2 : (1 : ℝ) / cK ≤ 1 := by rw [div_le_one hK]; exact hregK
  linarith

/-! ## Claim 9.1.1 list-production step (Lemma 6.1 / 6.2) -/

/--
Section 6 list-production residual for the flat-indexed plane-oracle model.

This bundles the paper inputs of Lemmas 6.1 and 6.2 for one flat-indexed
surface: the degree/field regime `hdegree_lt_one`, the theta regime
`htheta_le_four`, and the substantive Lemma 6.1 raw full-explanation estimate
`hRawFull`.

`hRawFull` is stated exactly as the conclusion of the flat lemma
`Section6.planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_candidateNonbadLeak`:
*given* `Claim1[q]` for the canonical patched point word (the modified oracle of
Lemma 6.1), the canonical raw heavy list explains
all but `plowDimSection6Claim1RawLoss` of the accepting mass.  This is the
Schwartz--Zippel point/plane leak content of Lemma 6.1: on the nondegenerate
case a per-candidate leak forces the nonzero bivariate discrepancy
`localPlaneAnswer − P|plane` (degree `≤ 2(q-1)d`) to vanish at the sampled chart
point, bounded by the bivariate Schwartz--Zippel lemma
`eventProb_fiber_bivariate_root_le_degree_div_card`, with the degenerate
directions charged separately.

`hRawFull` is conditioned on the patched `Claim1[q]`, as in the paper, so no specific
budget shape is asserted: the global Claim 9.1.1 assembly below
supplies that patched `Claim1[q]` from universal `Claim1[q]` and then turns the
estimate into the `CandidateList` at the paper losses.
-/
structure PlaneOracleSection6ListResidual
    (q d0 : ℕ) where
  hdegree_lt_one :
    ∀ {m : ℕ} (_s : SubfieldAffineFlat K F q m),
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1
  htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4
  /--
  Plane-table-consistency of the Lemma 6.1 *patched* surface, inherited from the
  plane-table-consistency of the original `(s, B, A)`.

  Paper source: Lemma 6.1.  The patched point word
  `planeOracleFlatCanonicalPatchedWord` and pulled-back plane oracle
  `planeOracleFlatOracle s A` are built from a plane-table oracle `A`, so
  they are themselves plane-table consistent: their nondegenerate dimension-two
  answers factor through the same global polynomials as `A`'s.  This is the
  hypothesis needed to apply the plane-table-conditioned universal
  `Claim1[q]` to the patched word.
  -/
  hPatchedStable :
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F q m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0)
      (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B A →
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
          (Section6.planeOracleFlatCanonicalPatchedWord
            (K := K) (F := F) (d0 := d0) s B hdeg)
          (Section6.planeOracleFlatOracle
            (K := K) (F := F) (d0 := d0) s A)
  /--
  Lemma 6.1 raw full-explanation estimate from the patched-oracle `Claim1[q]`.

  The raw loss carries the paper degenerate-direction charge
  `2/|K|^{q-1}` on top of `(8q-14)θ_q`; this extra term
  is absorbed into the `θ_q`-scale residual loss downstream via
  `plowDimSection6_total_loss_with_degenerate_le_paper`.
  -/
  hRawFull :
    ∀ {m : ℕ}
      (s : SubfieldAffineFlat K F q m)
      (B : ManifoldAmbient F m → F)
      (A : PlowDimPlanePointOracle K F m d0)
      (_ :
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
          (K := K) (F := F) (d0 := d0) s B A)
      (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
      Claim1 K F
          (Section6.planeOracleFlatCanonicalPatchedSurface
            (K := K) (F := F) (d0 := d0) s B A hdeg) d0 →
        1 - (plowDimSection6Claim1RawLoss K F q d0 +
            2 / (Fintype.card K : ℝ) ^ (q - 1)) ≤
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            ¬ Section6.planeOracleFlatAccept
                (K := K) (F := F) (d0 := d0) s B A sample ∨
              ListSoundness.goodIndexedEvent
                (Section6.planeOracleFlatCanonicalRawList
                  (K := K) (F := F) (d0 := d0) s B hdeg).candidates
                (Section6.planeOracleFlatExplains
                  (K := K) (F := F) (d0 := d0) s A)
                sample)

omit [Fintype Fˣ] in
/--
The global Section 6 list-production step `PlaneOracleClaim1ToClaim2ListBoundary`
(`Claim1[q] → CandidateList`) of
Lemmas 6.1 and 6.2, proved from the paper residual above.

The universal `Claim1[q]` is applied to the canonical patched point word
(via `claim1At_planeOracleFlatCanonicalPatchedSurface`), giving the canonical
raw full-explanation estimate, which is turned into the `CandidateList` at the
paper losses.
-/
def planeOracleClaim1ToClaim2ListBoundary_of_residual
    {q d0 : ℕ} (hq : 2 ≤ q)
    (hres : PlaneOracleSection6ListResidual (K := K) (F := F) q d0) :
    PlaneOracleClaim1ToClaim2ListBoundary (K := K) (F := F) q d0 := by
  classical
  intro hClaim1 m s B A hstable
  have hdeg :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 :=
    hres.hdegree_lt_one s
  -- Apply the universal `Claim1[q]` to the canonical *patched* point word, as in
  -- Lemma 6.1.  The patched surface inherits
  -- plane-table-consistency from the original `(s, B, A)` via `hres.hPatchedStable`.
  have hClaim1Patched :
      Claim1 K F
        (Section6.planeOracleFlatCanonicalPatchedSurface
          (K := K) (F := F) (d0 := d0) s B A hdeg) d0 :=
    claim1At_planeOracleFlatCanonicalPatchedSurface
      (K := K) (F := F) (d0 := d0) hClaim1 s B A hdeg
      (hres.hPatchedStable s B A hdeg hstable)
  -- The Lemma 6.1 raw full-explanation estimate, obtained by feeding the
  -- patched `Claim1[q]` to the residual's Schwartz--Zippel point/plane leak.
  have hraw_full :
      1 - (plowDimSection6Claim1RawLoss K F q d0 +
          2 / (Fintype.card K : ℝ) ^ (q - 1)) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          ¬ Section6.planeOracleFlatAccept
              (K := K) (F := F) (d0 := d0) s B A sample ∨
            ListSoundness.goodIndexedEvent
              (Section6.planeOracleFlatCanonicalRawList
                (K := K) (F := F) (d0 := d0) s B hdeg).candidates
              (Section6.planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A)
              sample) :=
    hres.hRawFull s B A hstable hdeg hClaim1Patched
  -- The degenerate-direction charge `2/|K|^{q-1}` is absorbed into the
  -- `θ_q`-scale Section 6 residual loss (as in the paper).
  have habsorb :
      (plowDimSection6Claim1RawLoss K F q d0 +
            2 / (Fintype.card K : ℝ) ^ (q - 1)) +
          plowDimSection6PlotkinPruneLoss K F q d0 ≤
        mrLemma9Section6ResidualLoss K F q d0 :=
    Section6.plowDimSection6_total_loss_with_degenerate_le_paper
      K F (q := q) (d0 := d0) hq hres.htheta_le_four
  exact
    Section6.planeOracleFlat_claim1ToClaim2ListDataOfCanonicalRawFull
      (K := K) (F := F) (d0 := d0) s B A hdeg hres.htheta_le_four habsorb hraw_full

/-! ## Lemma 6.3 / Corollary 5.6 selection step -/

/-!
### Lemma 6.3 inputs, discharged from the paper degree regime

The paper's Lemma 6.3 plus Corollary 5.6 select one globally heavy candidate from a pruned
list, using the well-sampling property of the plane distribution.  The finite-probability
statement behind this is
`Section6.planeOracleFlatSameViewSelection_of_budgets`, which builds the compact
`Selection` field for the same-view (uniform-point-in-plane) surface
`Section6.planeOracleFlatSameViewSurface` from two numeric inputs:

* `mrLemma9PointwiseOffDiagFieldBudget K F q d0` — the off-diagonal field
  budget `(q d₀)/|F| ≤ θ³/4` of the pruning union bound; and
* `Section6.SameViewVarianceBudget K F q d0` — the Corollary 5.6 sampler
  variance budget `1/|K| + 2/|K|^{q-1} ≤ η·ε²`.

Both budgets are forced by the paper's theta scale
`θ = 16((q d₀/|F|)^{1/4} + (1/|K|)^{1/8})`: the variance budget holds
unconditionally for `q ≥ 2`, and the off-diagonal budget holds whenever
`(q d₀)/|F| ≤ 1` (the paper's degree regime `d ≤ |F|`).  This subsection
discharges both, giving the same-view Lemma 6.3 selection with no
extra numeric hypotheses beyond the degree regime.
-/

section SameView
variable {K F : Type*}
variable [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {q m d0 : ℕ}

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
Corollary 5.6 sampler variance budget for the represented same-view plane
sampler, discharged unconditionally for `q ≥ 2`.

Paper source: Corollary 5.6 and the theta scale of `mrDimensionTheta`.  Because
`θ ≥ 16·(1/|K|)^{1/8} ≥ 16·(1/|K|)^{1/4}`, the product `η·ε²`, a fixed multiple of `θ⁴`,
dominates `1/|K| + 2/|K|^{q-1} ≤ 3/|K|` for `q ≥ 2` (using `|K|^{q-1} ≥ |K|`).
-/
theorem sameViewVarianceBudget_of_two_le (hq : 2 ≤ q) :
    Section6.SameViewVarianceBudget K F q d0 := by
  classical
  unfold Section6.SameViewVarianceBudget mrLemma9PointwiseSelectionEta
    mrLemma9PointwiseSelectionEps
  set theta : ℝ := mrLemma9DimensionTheta K F q d0 with htheta_def
  have hKpos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
  have hroot4 :
      (mrFourthRoot (1 / (Fintype.card K : ℝ))) ^ (4 : ℕ) =
        1 / (Fintype.card K : ℝ) :=
    mrFourthRoot_pow_four (by positivity)
  have hrootnn : 0 ≤ mrFourthRoot (1 / (Fintype.card K : ℝ)) := mrFourthRoot_nonneg
  have hKinv_le_one : (1 : ℝ) / (Fintype.card K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    have : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
      have : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
      exact_mod_cast this
    linarith
  have hKfr_le_er :
      mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤
        mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrFourthRoot_le_mrEighthRoot_of_le_one hKinv_le_one
  have hlow : 16 * mrFourthRoot (1 / (Fintype.card K : ℝ)) ≤ theta := by
    rw [htheta_def]
    unfold mrLemma9DimensionTheta mrDimensionTheta
    have h1 : 0 ≤ mrFourthRoot ((q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith [h1, hKfr_le_er]
  have hthetann : 0 ≤ theta := by
    rw [htheta_def]; exact mrLemma9DimensionTheta_nonneg K F q d0
  have htheta4K : (65536 : ℝ) ≤ theta ^ 4 * (Fintype.card K : ℝ) := by
    have hpow :
        (16 * mrFourthRoot (1 / (Fintype.card K : ℝ))) ^ 4 ≤ theta ^ 4 :=
      pow_le_pow_left₀ (by positivity) hlow 4
    have hexp :
        (16 * mrFourthRoot (1 / (Fintype.card K : ℝ))) ^ 4 =
          65536 * (1 / (Fintype.card K : ℝ)) := by
      rw [mul_pow, hroot4]; norm_num
    rw [hexp] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hKpos.le
    have hcancel :
        65536 * (1 / (Fintype.card K : ℝ)) * (Fintype.card K : ℝ) =
          65536 := by field_simp
    rw [hcancel] at hmul
    exact hmul
  have hKge : (Fintype.card K : ℝ) ≤ (Fintype.card K : ℝ) ^ (q - 1) := by
    have h1 : 1 ≤ q - 1 := by omega
    have hKge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
      have : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨(0 : K)⟩
      exact_mod_cast this
    calc (Fintype.card K : ℝ) = (Fintype.card K : ℝ) ^ 1 := by ring
      _ ≤ (Fintype.card K : ℝ) ^ (q - 1) := pow_le_pow_right₀ hKge1 h1
  have hLHS :
      1 / (Fintype.card K : ℝ) + 2 / (Fintype.card K : ℝ) ^ (q - 1) ≤
        3 / (Fintype.card K : ℝ) := by
    have h2div :
        2 / (Fintype.card K : ℝ) ^ (q - 1) ≤ 2 / (Fintype.card K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hKpos hKge
    have h3 :
        1 / (Fintype.card K : ℝ) + 2 / (Fintype.card K : ℝ) =
          3 / (Fintype.card K : ℝ) := by ring
    linarith
  have hRHS_eq : theta ^ 2 / 8 * (theta / 2) ^ 2 = theta ^ 4 / 32 := by ring
  rw [hRHS_eq]
  have hfin : 3 / (Fintype.card K : ℝ) ≤ theta ^ 4 / 32 := by
    rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 32)]
    nlinarith [htheta4K]
  linarith

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The Lemma 6.1/6.3 off-diagonal field budget for the flat plane-oracle model,
discharged from the paper degree regime `(q d₀)/|F| ≤ 1`.

Paper source: Lemma 6.2 pruning union bound and the theta scale.  Because
`θ ≥ 16·((q d₀)/|F|)^{1/4}`, we get `θ³/4 ≥ 1024·((q d₀)/|F|)^{3/4} ≥ (q d₀)/|F|` once
`(q d₀)/|F| ≤ 1`.
-/
theorem planeOracleSameViewOffDiagFieldBudget_of_degree_le_one
    (hdeg_le : ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1) :
    mrLemma9PointwiseOffDiagFieldBudget K F q d0 := by
  classical
  unfold mrLemma9PointwiseOffDiagFieldBudget
  set r : ℝ := ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hr_def
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  set tl : ℝ := 16 * mrFourthRoot r with htl_def
  have hroot4 : (mrFourthRoot r) ^ (4 : ℕ) = r := mrFourthRoot_pow_four hr_nonneg
  have hrootnn : 0 ≤ mrFourthRoot r := mrFourthRoot_nonneg
  have htl_le : tl ≤ mrLemma9DimensionTheta K F q d0 := by
    rw [htl_def]
    unfold mrLemma9DimensionTheta mrDimensionTheta
    have h2 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
    have hqd :
        ((q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) =
          ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by push_cast; ring
    rw [hqd, ← hr_def]
    nlinarith [h2]
  have htl_nonneg : 0 ≤ tl := by rw [htl_def]; positivity
  have hroot_le_one : mrFourthRoot r ≤ 1 := by
    have : mrFourthRoot r ≤ mrFourthRoot 1 := mrFourthRoot_le hdeg_le
    simpa [mrFourthRoot, Real.sqrt_one] using this
  have hr_le_tl3 : r ≤ tl ^ 3 / 4 := by
    rw [htl_def]
    nth_rewrite 1 [← hroot4]
    have hp3 : 0 ≤ (mrFourthRoot r) ^ 3 := pow_nonneg hrootnn 3
    have key : (mrFourthRoot r) ^ 4 = (mrFourthRoot r) * (mrFourthRoot r) ^ 3 := by ring
    nlinarith [hp3, mul_le_mul_of_nonneg_right hroot_le_one hp3, key]
  have htl3 :
      tl ^ 3 ≤ (mrLemma9DimensionTheta K F q d0) ^ 3 :=
    pow_le_pow_left₀ htl_nonneg htl_le 3
  calc r ≤ tl ^ 3 / 4 := hr_le_tl3
    _ ≤ (mrLemma9DimensionTheta K F q d0) ^ 3 / 4 := by linarith

omit [Fintype Fˣ] in
/--
The Lemma 6.3 / Corollary 5.6 selection for the flat-indexed same-view
plane-oracle surface, discharged from the paper degree regime.

Paper source: Lemma 6.3 and Corollary 5.6.
This is the substantive selection content with no extra numeric hypotheses
beyond `2 ≤ q` and the degree regime `(q d₀)/|F| ≤ 1`: the off-diagonal and
sampler-variance budgets are both forced by the paper theta scale and proved
above.  It is the well-sampling selection step on the same-view
(uniform-point-in-plane) surface, which is exactly the distribution Lemma 6.3
operates on.
-/
theorem planeOracleFlatSameViewSelection_of_degree_le_one
    (hq : 2 ≤ q)
    (hdeg_le : ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    Selection K F
      (Section6.planeOracleFlatSameViewSurface
        (K := K) (F := F) (d0 := d0) s B A) d0 :=
  Section6.planeOracleFlatSameViewSelection_of_budgets
    (K := K) (F := F) (q := q) (m := m) (d0 := d0)
    (by omega) s B A
    (planeOracleSameViewOffDiagFieldBudget_of_degree_le_one
      (K := K) (F := F) (q := q) (d0 := d0) hdeg_le)
    (sameViewVarianceBudget_of_two_le
      (K := K) (F := F) (q := q) (d0 := d0) hq)

end SameView

omit [Field K] [Algebra K F] [Fintype Fˣ] in
/--
Generic `Selection` transport along surface masses.

`Selection.select_global` (`PCP.MRLowDegree.Section9.SurfaceInduction`) reads only the three
numeric fields `consistency`, `acceptExplainedMass`, `pointAgreement`.  Its hypotheses
are monotone in `consistency` (`γ ≤ surface.consistency`) and in the
accept-explained sum (`γ - (8k-13)θ ≤ ∑ acceptExplainedMass`), while its
conclusion is on `pointAgreement`.  Hence a `Selection` for a surface `surface'`
whose `consistency` and per-candidate `acceptExplainedMass` *dominate* those of
`surface`, and whose `pointAgreement` *coincides* with that of `surface`,
transports to a `Selection` for `surface`.

This is the surface-congruence lemma for the represented-tester comparison: the
Lemma 6.3 selection is proved on the same-view surface, and the base-point
surface has the same `pointAgreement` but possibly smaller `consistency` /
`acceptExplainedMass`, so it inherits the selection.
-/
theorem Selection.transport_of_le
    {k d : ℕ} {surface surface' : Section9.Surface F k}
    (hcons : surface.consistency ≤ surface'.consistency)
    (hacc : ∀ P, surface.acceptExplainedMass P ≤ surface'.acceptExplainedMass P)
    (hagree : surface.pointAgreement = surface'.pointAgreement)
    (h : Section9.Selection K F surface' d) :
    Section9.Selection K F surface d := by
  refine ⟨?_⟩
  intro Good γ hγ_pos hγ_le htarget hcard hdeg hresid
  have hresid' : γ - (8 * (k : ℝ) - 13) * mrLemma9DimensionTheta K F k d ≤
      ∑ P ∈ Good, surface'.acceptExplainedMass P :=
    hresid.trans (Finset.sum_le_sum (fun P _ => hacc P))
  obtain ⟨P, hPmem, hPdeg, hPagree⟩ :=
    h.select_global Good hγ_pos (hγ_le.trans hcons) htarget hcard hdeg hresid'
  exact ⟨P, hPmem, hPdeg, by rw [hagree]; exact hPagree⟩

/-! ## Lemma 6.3 / Corollary 5.6 selection step (assembly) -/

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The paper degree regime `(q d₀)/|F| ≤ 1` from `θ_q < 1`.

Because `θ_q = 16(((q d₀)/|F|)^{1/4} + (1/|K|)^{1/8}) ≥ 16·((q d₀)/|F|)^{1/4}`,
`θ_q < 1` forces the fourth root `< 1/16 < 1`, hence `(q d₀)/|F| < 1`.  This is
the form of the paper's standing degree assumption `d ≪ |F|` used inside the
selection step, derived from the loss-positivity hypothesis there.
-/
theorem mr_degree_le_one_of_theta_lt_one
    {q d0 : ℕ}
    (htheta : mrLemma9DimensionTheta K F q d0 < 1) :
    ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
  classical
  set r : ℝ := ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hr_def
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hroot4 : (mrFourthRoot r) ^ (4 : ℕ) = r := mrFourthRoot_pow_four hr_nonneg
  have hrootnn : 0 ≤ mrFourthRoot r := mrFourthRoot_nonneg
  have hlow : 16 * mrFourthRoot r ≤ mrLemma9DimensionTheta K F q d0 := by
    unfold mrLemma9DimensionTheta mrDimensionTheta
    have h2 : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
    have hqd : ((q : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) = r := by
      rw [hr_def]; push_cast; ring
    rw [hqd]
    nlinarith [h2]
  have hroot_lt : mrFourthRoot r < 1 := by nlinarith [hlow, htheta, hrootnn]
  have hroot_le : mrFourthRoot r ≤ 1 := le_of_lt hroot_lt
  calc r = (mrFourthRoot r) ^ (4 : ℕ) := hroot4.symm
    _ ≤ 1 ^ (4 : ℕ) := by apply pow_le_pow_left₀ hrootnn hroot_le
    _ = 1 := by norm_num


omit [DecidableEq F] [Fintype Fˣ] in
/-- Additive split of an event probability along a predicate. -/
theorem eventProb_split_pred {Ω : Type*} [Fintype Ω] (E C : Ω → Prop) :
    eventProb E = eventProb (fun ω => E ω ∧ C ω) + eventProb (fun ω => E ω ∧ ¬ C ω) := by
  classical
  unfold eventProb Probability.avg
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hE : E ω <;> by_cases hC : C ω <;> simp [hE, hC]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Local pointwise acceptance at `u` matches base acceptance of the base-shifted
sample, given the (nonbad) shift-equivariance of the local oracle answer.
This holds for *all* samples — the degenerate disjunct passes through directly. -/
theorem planeOracleFlatLocalPointwiseAccept_shift_base_iff_of_eval_shift
    {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m) (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F)
    (heval : MvPolynomial.eval u
        (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample) =
      MvPolynomial.eval (plowDimPlanePointParam F)
        (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
          (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u))) :
    Section6.planeOracleFlatLocalPointwiseAccept
        (K := K) (F := F) (d0 := d0) s B A sample u ↔
      Section6.planeOracleFlatLocalPointwiseAccept
        (K := K) (F := F) (d0 := d0) s B A
        (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u)
        (plowDimPlanePointParam F) := by
  rw [Section6.planeOracleFlatLocalPointwiseAccept_base_iff]
  show Section6.planeOracleFlatLocalPointwiseAccept
      (K := K) (F := F) (d0 := d0) s B A sample u ↔
    Section6.planeOracleFlatShiftedBaseAccept (K := K) (F := F) (d0 := d0) s B A sample u
  unfold Section6.planeOracleFlatLocalPointwiseAccept
    Section6.planeOracleFlatShiftedBaseAccept plowDimPlanePointAccepts
  have hq1 : (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u).1
      = plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u := rfl
  rw [hq1]
  constructor
  · rintro (hb | hv)
    · exact Or.inl hb
    · exact Or.inr (by rw [← heval]; exact hv)
  · rintro (hb | hv)
    · exact Or.inl hb
    · exact Or.inr (by rw [heval]; exact hv)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Under two-flat stability, the explanation event `planeOracleFlatExplains` is invariant
under the base shift on *nondegenerate* samples.  Under `hstable` the local oracle answer for
`sample` and its base shift are both global restrictions of the single two-flat witness `W`
(`planeOracleFlatOracle_eq_globalRestriction_witness`); both the witness side and
the represented-plane restriction of `P` reparametrize by the *same* affine
translation substitution (`globalRestriction_shift_eq_aeval`), which is injective
(`aeval_translation_injective`), so the formal equality "`oracle = restriction P`"
is preserved.  The degenerate case is excluded by `hgood`, as in the paper. -/
theorem planeOracleFlatExplains_shift_iff_of_stable_of_not_bad
    {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m) (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable : PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F)
    (sample : PlowDimPlanePointSample K F q) (u : Fin 2 → F)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :
    Section6.planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A P sample ↔
      Section6.planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A P
        (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) := by
  classical
  set t := flatOfSample (K := K) (F := F) sample hgood with ht
  obtain ⟨W⟩ := hstable t
  have ho_s :
      Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A sample =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2)
          W.witness (id2Sample (K := K) (F := F)) := by
    rw [← flatOfSample_lift_id2 (K := K) (F := F) sample hgood]
    exact planeOracleFlatOracle_eq_globalRestriction_witness
      (K := K) (F := F) (d0 := d0) s B A t W (id2Sample (K := K) (F := F))
      (id2Sample_not_bad (K := K) (F := F))
  have ho_su :
      Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
          (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) =
        plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := 2) W.witness
          (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
            (id2Sample (K := K) (F := F)) u) := by
    rw [← flatOfSample_lift_shift_id2 (K := K) (F := F) sample hgood u]
    exact planeOracleFlatOracle_eq_globalRestriction_witness
      (K := K) (F := F) (d0 := d0) s B A t W
      (Section6.planePointSampleShift (K := K) (F := F) (q := 2)
        (id2Sample (K := K) (F := F)) u)
      (shift_id2Sample_not_bad (K := K) (F := F) u)
  unfold Section6.planeOracleFlatExplains
  rw [ho_s, ho_su,
    globalRestriction_shift_eq_aeval (K := K) (F := F) W.witness
      (id2Sample (K := K) (F := F)) u,
    globalRestriction_shift_eq_aeval (K := K) (F := F) P sample u]
  constructor
  · intro h; rw [h]
  · intro h; exact aeval_translation_injective (F := F) u h

omit [DecidableEq F] [Fintype Fˣ] in
/-- Under two-flat stability the accepted-and-explained mass is the same at every plane
coordinate `u` as at the base coordinate, because under `hstable` both the local answer
(shift-equivariant) and the explanation event (the answer being the global
restriction of `P`) are invariant under the measure-preserving base shift
`Section6.planePointSampleShift` (`eventProb_planePointSampleShift_eq`).  See the
paper's Lemma 6.3 (Section 6.3).

This is assembled from: the additive split along the degenerate predicate
(`eventProb_split_pred`); on the degenerate part both acceptance disjuncts hold
automatically, so both sides reduce to `Explains ∧ bad`; on the nondegenerate part
the change of variables `eventProb_planePointSampleShift_eq` plus the (nonbad)
acceptance shift-equivariance (`...Accept_shift_base_iff_of_eval_shift`) and the explanation
shift-invariance (`planeOracleFlatExplains_shift_iff_of_stable_of_not_bad`)
match the two integrands pointwise. -/
theorem eventProb_planeOracleFlatLocalPointwiseAccept_and_explains_eq_base_of_stable
    {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (P : MvPolynomial (Fin q) F) (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        Section6.planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A sample u ∧
          Section6.planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A P sample) =
      eventProb (fun sample : PlowDimPlanePointSample K F q =>
        Section6.planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A sample (plowDimPlanePointParam F) ∧
          Section6.planeOracleFlatExplains
            (K := K) (F := F) (d0 := d0) s A P sample) := by
  classical
  set Bad : PlowDimPlanePointSample K F q → Prop := fun sample =>
    manifoldDirectionPairBad (K := K) (F := F) (m := q) sample with hBad
  set Acc : (Fin 2 → F) → PlowDimPlanePointSample K F q → Prop := fun w sample =>
    Section6.planeOracleFlatLocalPointwiseAccept
      (K := K) (F := F) (d0 := d0) s B A sample w with hAcc
  set E : PlowDimPlanePointSample K F q → Prop := fun sample =>
    Section6.planeOracleFlatExplains (K := K) (F := F) (d0 := d0) s A P sample with hE
  rw [eventProb_split_pred (fun sample => Acc u sample ∧ E sample) Bad,
    eventProb_split_pred
      (fun sample => Acc (plowDimPlanePointParam F) sample ∧ E sample) Bad]
  -- degenerate parts: acceptance is automatic, both reduce to `E ∧ bad`
  have hbad_part : ∀ w : Fin 2 → F,
      eventProb (fun sample => (Acc w sample ∧ E sample) ∧ Bad sample) =
        eventProb (fun sample => E sample ∧ Bad sample) := by
    intro w
    apply eventProb_eq_of_iff
    intro sample
    exact ⟨fun ⟨⟨_, he⟩, hb⟩ => ⟨he, hb⟩, fun ⟨he, hb⟩ => ⟨⟨Or.inl hb, he⟩, hb⟩⟩
  rw [hbad_part u, hbad_part (plowDimPlanePointParam F)]
  congr 1
  -- nondegenerate parts: change of variables
  have hcov := Section6.eventProb_planePointSampleShift_eq
    (K := K) (F := F) (q := q)
    (fun sample => (Acc (plowDimPlanePointParam F) sample ∧ E sample) ∧ ¬ Bad sample) u
  rw [← hcov]
  apply eventProb_eq_of_iff
  intro sample
  by_cases hnb : Bad sample
  · -- both sides false on degenerate samples (the `¬ Bad` conjuncts fail)
    have hnbshift : Bad (Section6.planePointSampleShift
        (K := K) (F := F) (q := q) sample u) := hnb
    exact ⟨fun h => absurd hnb h.2, fun h => absurd hnbshift h.2⟩
  · have hiffAcc := planeOracleFlatLocalPointwiseAccept_shift_base_iff_of_eval_shift
      (K := K) (F := F) (d0 := d0) s B A sample u
      (planeOracleFlatOracle_eval_shift_eq_of_stable_of_not_bad
        (K := K) (F := F) (d0 := d0) s B A hstable sample u hnb)
    have hiffE := planeOracleFlatExplains_shift_iff_of_stable_of_not_bad
      (K := K) (F := F) (d0 := d0) s B A hstable P sample u hnb
    constructor
    · rintro ⟨⟨hacc, he⟩, _⟩
      exact ⟨⟨hiffAcc.mp hacc, hiffE.mp he⟩, hnb⟩
    · rintro ⟨⟨hacc, he⟩, _⟩
      exact ⟨⟨hiffAcc.mpr hacc, hiffE.mpr he⟩, hnb⟩

omit [DecidableEq F] [Fintype Fˣ] in
/--
Represented-tester mass comparison for the plane-table-stable flat oracle
(paper Lemma 9.1, comparison of the represented tester with the paper's).

Under the plane-table-consistency hypothesis `hstable`, the base-point flat
surface masses (`consistency`, `acceptExplainedMass`) are dominated by the
same-view (uniform-point-in-plane) surface masses, because the nondegenerate
local plane answer is the global restriction of the per-two-flat witness
(`eval_plowDimPlanePointGlobalRestriction_at`), so both the represented base
coordinate and every uniform same-view coordinate query a uniform chart point
of the *same* plane and observe the *same* point-agreement event.  The base
point is one such coordinate, so its mass is at most the same-view average over
all coordinates.  Both surfaces share `pointAgreement` definitionally, so this
comparison is exactly the hypothesis pair of `Selection.transport_of_le`.

The Lemma 6.3 / Corollary 5.6 well-sampling selection itself is proved on the same-view
surface (`planeOracleFlatSameViewSelection_of_degree_le_one`).
-/
theorem planeOracleFlatSameView_masses_ge_of_stable
    {q d0 m : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (_hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A) :
    (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency ≤
      (Section6.planeOracleFlatSameViewSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency ∧
    ∀ P : MvPolynomial (Fin q) F,
      (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P ≤
        (Section6.planeOracleFlatSameViewSurface
          (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P := by
  classical
  have : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
  have hconst :
      ∀ u : Fin 2 → F,
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          Section6.planeOracleFlatLocalPointwiseAccept
            (K := K) (F := F) (d0 := d0) s B A sample u) =
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A).consistency := by
    intro u
    have hiff :
        ∀ sample : PlowDimPlanePointSample K F q,
          Section6.planeOracleFlatLocalPointwiseAccept
              (K := K) (F := F) (d0 := d0) s B A sample u ↔
            Section6.planeOracleFlatShiftedBaseAccept
              (K := K) (F := F) (d0 := d0) s B A sample u := by
      intro sample
      unfold Section6.planeOracleFlatLocalPointwiseAccept
        Section6.planeOracleFlatShiftedBaseAccept plowDimPlanePointAccepts
      have hq1 : (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u).1
          = plowDimPlanePointQuery (K := K) (F := F) (m := q) sample u := rfl
      have hbad : manifoldDirectionPairBad (K := K) (F := F) (m := q)
            (Section6.planePointSampleShift (K := K) (F := F) (q := q) sample u) ↔
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample := Iff.rfl
      rw [hq1]
      -- Split on degeneracy: in the `bad` case both sides hold via the invariant
      -- `bad`-disjunct; in the nondegenerate case use the
      -- nonbad shift-equivariance lemma.
      by_cases hsbad : manifoldDirectionPairBad (K := K) (F := F) (m := q) sample
      · exact ⟨fun _ => Or.inl (hbad.mpr hsbad), fun _ => Or.inl hsbad⟩
      constructor
      · rintro (hb | hv)
        · exact Or.inl (hbad.mpr hb)
        · exact Or.inr (by
            rw [← planeOracleFlatOracle_eval_shift_eq_of_stable_of_not_bad
              (K := K) (F := F) (d0 := d0) s B A _hstable sample u hsbad]; exact hv)
      · rintro (hb | hv)
        · exact Or.inl (hbad.mp hb)
        · exact Or.inr (by
            rw [planeOracleFlatOracle_eval_shift_eq_of_stable_of_not_bad
              (K := K) (F := F) (d0 := d0) s B A _hstable sample u hsbad]; exact hv)
    rw [eventProb_eq_of_iff hiff]
    exact Section6.eventProb_planeOracleFlatShiftedBaseAccept_eq_consistency
      (K := K) (F := F) (d0 := d0) s B A u
  refine ⟨?_, ?_⟩
  · have hsv :
        (Section6.planeOracleFlatSameViewSurface
          (K := K) (F := F) (d0 := d0) s B A).consistency =
        Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            Section6.planeOracleFlatLocalPointwiseAccept
              (K := K) (F := F) (d0 := d0) s B A sample u)) := by
      show
        (Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
          eventProb (fun u : Fin 2 → F =>
            Section6.planeOracleFlatLocalPointwiseAccept
              (K := K) (F := F) (d0 := d0) s B A sample u))) = _
      rw [← eventProb_prod_eq_avg_right
            (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
              Section6.planeOracleFlatLocalPointwiseAccept
                (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2)]
      rw [eventProb_prod_eq_avg_left]
    rw [hsv, Probability.avg_eq_of_const hconst]
    refine le_of_eq ?_
    rw [Probability.avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp
  · intro P
    have hconst_acc :
        ∀ u : Fin 2 → F,
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            Section6.planeOracleFlatLocalPointwiseAccept
                (K := K) (F := F) (d0 := d0) s B A sample u ∧
              Section6.planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A P sample) =
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            Section6.planeOracleFlatLocalPointwiseAccept
                (K := K) (F := F) (d0 := d0) s B A sample (plowDimPlanePointParam F) ∧
              Section6.planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A P sample) := by
      intro u
      exact eventProb_planeOracleFlatLocalPointwiseAccept_and_explains_eq_base_of_stable
        (K := K) (F := F) (d0 := d0) s B A _hstable P u
    have hbase :
        (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P =
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            Section6.planeOracleFlatLocalPointwiseAccept
                (K := K) (F := F) (d0 := d0) s B A sample (plowDimPlanePointParam F) ∧
              Section6.planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A P sample) := by
      apply eventProb_eq_of_iff
      intro sample
      constructor
      · rintro ⟨hacc, hexpl⟩
        exact ⟨(Section6.planeOracleFlatLocalPointwiseAccept_base_iff
          (K := K) (F := F) (d0 := d0) s B A sample).2 hacc, hexpl⟩
      · rintro ⟨hacc, hexpl⟩
        exact ⟨(Section6.planeOracleFlatLocalPointwiseAccept_base_iff
          (K := K) (F := F) (d0 := d0) s B A sample).1 hacc, hexpl⟩
    have hsv :
        (Section6.planeOracleFlatSameViewSurface
          (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P =
        Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            Section6.planeOracleFlatLocalPointwiseAccept
                (K := K) (F := F) (d0 := d0) s B A sample u ∧
              Section6.planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A P sample)) := by
      show
        (Probability.avg (fun sample : PlowDimPlanePointSample K F q =>
          eventProb (fun u : Fin 2 → F =>
            Section6.planeOracleFlatLocalPointwiseAccept
                (K := K) (F := F) (d0 := d0) s B A sample u ∧
              Section6.planeOracleFlatExplains
                (K := K) (F := F) (d0 := d0) s A P sample))) = _
      rw [← eventProb_prod_eq_avg_right
            (fun pair : PlowDimPlanePointSample K F q × (Fin 2 → F) =>
              Section6.planeOracleFlatLocalPointwiseAccept
                  (K := K) (F := F) (d0 := d0) s B A pair.1 pair.2 ∧
                Section6.planeOracleFlatExplains
                  (K := K) (F := F) (d0 := d0) s A P pair.1)]
      rw [eventProb_prod_eq_avg_left]
    rw [hbase, hsv, Probability.avg_eq_of_const hconst_acc]
    refine le_of_eq ?_
    rw [Probability.avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin 2 → F) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp

omit [Fintype Fˣ] in
/--
The Lemma 6.3 / Corollary 5.6 selection for the represented base-point
flat plane-oracle surface, stated universe-polymorphically for the `Type*`-level
Section 9 statements.

This is the universe-polymorphic counterpart of the monomorphic same-view
selection `planeOracleFlatSameViewSelection_of_degree_le_one` (which lives over
`Type` in the `SameView` section).  Under the plane-table-consistency hypothesis
`hstable` the nondegenerate local plane answer is the global restriction of the
two-flat witness, so the base-point masses agree with the same-view masses and
the same-view well-sampling selection applies.  The same-view selection
is transported to this `Type*` surface by `Selection.transport_of_le`; the
preceding mass-comparison theorem supplies the two inequalities required by
that transport.
-/
theorem planeOracleFlatSelection_of_stable
    {q d0 m : ℕ} (hq : 2 ≤ q)
    (hdeg_le : ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (_hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A) :
    Section9.Selection K F
      (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A) d0 := by
  obtain ⟨hcons, hacc⟩ :=
    planeOracleFlatSameView_masses_ge_of_stable
      (K := K) (F := F) (q := q) (m := m) (d0 := d0) s B A _hstable
  refine Selection.transport_of_le hcons hacc rfl
    (planeOracleFlatSameViewSelection_of_degree_le_one
      (K := K) (F := F) (q := q) (m := m) (d0 := d0) hq hdeg_le s B A)

omit [Fintype Fˣ] in
/--
The represented-tester selection step (paper Lemma 9.1, represented-tester
comparison; Section 5 well-sampling / Corollary 5.6).

This applies `Selection.select_global` to the represented base-point
flat surface `plowDimPlaneOracleFlatSurface`.  The substantive Lemma 6.3 /
Corollary 5.6 selection is proved on the same-view
(uniform-point-in-plane) surface
(`planeOracleFlatSameViewSelection_of_degree_le_one`) and is transported to the
base-point surface by `Selection.transport_of_le`.  The preceding theorem
supplies the required mass inequalities under `hstable`, and the result yields
the globally heavy candidate at the paper loss `(8q-10)θ_q`.
-/
theorem selectionBoundary_residual_select
    {q d0 m : ℕ} (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (_hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (Good : Finset (MvPolynomial (Fin q) F)) {γ : ℝ}
    (_hγ_pos : 0 < γ)
    (_hγ_le : γ ≤
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency)
    (_htarget : 0 < γ - (8 * (q : ℝ) - 10) * mrLemma9DimensionTheta K F q d0)
    (_hcard : (Good.card : ℝ) ≤ 2 / mrLemma9DimensionTheta K F q d0)
    (_hdeg : ∀ P : MvPolynomial (Fin q) F, P ∈ Good → P.totalDegree ≤ q * d0)
    (_hresid : γ - (8 * (q : ℝ) - 13) * mrLemma9DimensionTheta K F q d0 ≤
      ∑ P ∈ Good,
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0) s B A).acceptExplainedMass P) :
    ∃ P : MvPolynomial (Fin q) F,
      P ∈ Good ∧ P.totalDegree ≤ q * d0 ∧
        γ - (8 * (q : ℝ) - 10) * mrLemma9DimensionTheta K F q d0 ≤
          (plowDimPlaneOracleFlatSurface
            (K := K) (F := F) (d0 := d0) s B A).pointAgreement P := by
  -- Paper degree regime `(q d₀)/|F| ≤ 1` from loss-positivity: since
  -- `(8q-10)θ_q < γ ≤ consistency ≤ 1`, we get `θ_q < 1`
  -- hence the regime via
  -- `mr_degree_le_one_of_theta_lt_one`.
  have hcons_le_one :
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency ≤ 1 :=
    eventProb_le_one _
  have htheta_nonneg : 0 ≤ mrLemma9DimensionTheta K F q d0 :=
    mrLemma9DimensionTheta_nonneg K F q d0
  have hq6 : (6 : ℝ) ≤ 8 * (q : ℝ) - 10 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have htheta_lt_one : mrLemma9DimensionTheta K F q d0 < 1 := by
    nlinarith [_htarget, _hγ_le, hcons_le_one, htheta_nonneg, hq6]
  have hdeg_le : ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
    mr_degree_le_one_of_theta_lt_one (K := K) (F := F) htheta_lt_one
  -- The Lemma 6.3 / Corollary 5.6 selection for the base-point surface
  -- (`planeOracleFlatSelection_of_stable`).
  have hsel :
      Section9.Selection K F
        (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A) d0 :=
    planeOracleFlatSelection_of_stable
      (K := K) (F := F) (q := q) (m := m) (d0 := d0) hq hdeg_le s B A _hstable
  exact hsel.select_global Good _hγ_pos _hγ_le _htarget _hcard _hdeg _hresid

omit [Fintype Fˣ] in
/--
The global Lemma 6.3 / Corollary 5.6 selection step `PlaneOracleClaim1ToClaim2SelectionBoundary`
for `q ≥ 2`: on every plane-table-consistent flat-indexed surface, `Selection.select_global`
turns a candidate list meeting the loss hypotheses into a globally heavy candidate.  The
degree regime `(q d₀)/|F| ≤ 1` is derived from the loss-positivity hypothesis via
`mr_degree_le_one_of_theta_lt_one`.
-/
theorem planeOracleClaim1ToClaim2SelectionBoundary
    {q d0 : ℕ} (hq : 2 ≤ q) :
    PlaneOracleClaim1ToClaim2SelectionBoundary (K := K) (F := F) q d0 := by
  classical
  intro m s B A _hstable
  refine ⟨?_⟩
  intro Good γ hγ_pos hγ_le htarget hcard hdeg hresid
  -- The paper degree regime `(q d₀)/|F| ≤ 1`: `(8q-10)θ_q < γ ≤ consistency ≤ 1` gives
  -- `θ_q < 1`, hence the regime via `mr_degree_le_one_of_theta_lt_one`.
  have hcons_le_one :
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency ≤ 1 :=
    eventProb_le_one _
  have htheta_nonneg : 0 ≤ mrLemma9DimensionTheta K F q d0 :=
    mrLemma9DimensionTheta_nonneg K F q d0
  have hq6 : (6 : ℝ) ≤ 8 * (q : ℝ) - 10 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have htheta_lt_one : mrLemma9DimensionTheta K F q d0 < 1 := by
    nlinarith [htarget, hγ_le, hcons_le_one, htheta_nonneg, hq6]
  have _hdeg_le : ((q * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
    mr_degree_le_one_of_theta_lt_one (K := K) (F := F) htheta_lt_one
  -- The mass comparison under `_hstable` transports the same-view selection to the
  -- represented base-point surface; both surfaces share `pointAgreement` definitionally.
  exact selectionBoundary_residual_select
    (K := K) (F := F) (d0 := d0) hq s B A _hstable Good hγ_pos hγ_le
    htarget hcard hdeg hresid

/-! ## Section 8 / Lemma 8.3 going-up step -/

/-- Zero deterministic SpacePoint oracle used as the dummy fixed-core oracle in
the represented-plane-oracle Section 8 transfer (its only role is to supply an
oracle argument to the fixed-core success identity, which ignores it). -/
def planeOracleSection8ChartZeroOracle
    {k d0 : ℕ} : DeterministicSpacePointOracle K F (k + 1) d0 :=
  { value := fun _ _ => 0
    degree_le := by intro S z y₁ y₂ hS; exact ⟨0, by simp, by intro a; simp⟩ }

omit [DecidableEq F] [Fintype Fˣ] in
/-- The represented plane-oracle restriction localAgreementAvg coincides with the
fixed-core restriction localAgreementAvg for the chart `B ∘ s.point` (both
restricted point agreements are `eventProb (B(s.point(h.point ·)) = eval · P)`). -/
theorem localAgreementAvg_planeOracle_eq_fixedCore
    {k m d0 : ℕ}
    (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m) (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) (Adet : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    mrLemma9Section8LocalAgreementAvg
      (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk s B A) localPolynomial
    = mrLemma9Section8LocalAgreementAvg
      (plowDimFixedCoreHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk (fun y => B (s.point y)) Adet c) localPolynomial := by
  let : Fintype (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk s B A).Hyperplane :=
    (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk s B A).hyperplaneFintype
  let : Fintype (plowDimFixedCoreHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk (fun y => B (s.point y)) Adet c).Hyperplane :=
    (plowDimFixedCoreHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk (fun y => B (s.point y)) Adet c).hyperplaneFintype
  simp only [mrLemma9Section8LocalAgreementAvg]
  apply congrArg Probability.avg
  funext i
  rw [show ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i).pointAgreement (localPolynomial i)
      = eventProb (fun x : ManifoldAmbient F k =>
          B (s.point ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x)) = MvPolynomial.eval x (localPolynomial i)) from by
        simp only [plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData, plowDimPlaneOracleFlatSurface,
          plowDimPlanePointOracleSurface, lowDegreeAgreementProb, SubfieldAffineFlat.relative_point]]
  simp only [plowDimFixedCoreHyperplaneRestrictionData]
  rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- The represented plane-oracle flat-surface point agreement is the low-degree
agreement probability of the chart `B ∘ s.point`. -/
theorem planeOraclePointAgreement_eq_lowDegree
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m) (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) (P : MvPolynomial (Fin (k+1)) F) :
    (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A).pointAgreement P
    = lowDegreeAgreementProb (fun y => B (s.point y)) P := by
  simp only [plowDimPlaneOracleFlatSurface, plowDimPlanePointOracleSurface]

omit [DecidableEq F] [Fintype Fˣ] in
/-- Paper Lemma 7.1 plane-table reduction: a
represented-index polynomial family `p` carrying a coordinate-free ambient value
witness `value` (the oracle reply depends only on the carrier, not the
representation) is same-carrier consistent.  Proved by viewing `p` as a per-carrier
`PolynomialView` family and applying `sameCarrierConsistent_representedLocalPolynomial`. -/
theorem sameCarrierConsistent_of_carrierValue
    {k : ℕ} (d : ℕ)
    (p : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (value : PlowDimFixedCoreSection8CarrierVertex K F k →
        ManifoldAmbient F (k + 1) → F)
    (hdeg : ∀ i, (p i).totalDegree ≤ d)
    (heval : ∀ (i : PlowDimRepresentedHyperplaneIndex K F k)
        (x : ManifoldAmbient F k),
        MvPolynomial.eval x (p i) =
          value (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i)
            ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x)) :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) p := by
  classical
  let views : ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
      PlowDimFixedCoreSection8CarrierVertex.PolynomialView (K := K) (F := F) (k := k) V d :=
    fun V =>
      { value := value V
        polynomial := fun i _hi => p i
        eval_polynomial := fun i hi x => by
          have hV : PlowDimFixedCoreSection8CarrierVertex.ofIndex
              (K := K) (F := F) (k := k) i = V := Subtype.ext hi
          rw [heval i x, hV]
        totalDegree_le := fun i _hi => hdeg i }
  have hcons :=
    PlowDimFixedCoreSection8CarrierVertex.sameCarrierConsistent_representedLocalPolynomial
      (K := K) (F := F) (k := k) d views
  have hpeq :
      PlowDimFixedCoreSection8CarrierVertex.representedLocalPolynomial
        (K := K) (F := F) (k := k) d views = p := rfl
  rw [hpeq] at hcons
  exact hcons

/--
The per-carrier representative decoder of a represented hyperplane restriction:
for a carrier vertex `V`, the Claim2 decoder of the restricted surface of `V`'s
representative chart (paper Claim 9.1.2 per-hyperplane decoder, ambient and
carrier-canonical).
-/
def goingUpDecoderOf
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) : MvPolynomial (Fin k) F :=
  Claim2.localDecoder K F
    ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
      (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface
      (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)) d0
    (hClaim2 (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))

omit [Fintype Fˣ] in
/-- The per-carrier representative decoder is degree `≤ kd₀`. -/
theorem goingUpDecoderOf_totalDegree_le
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) :
    (goingUpDecoderOf (K := K) (F := F) hk s B A hClaim2 V).totalDegree ≤ k * d0 :=
  Claim2.localDecoder_totalDegree_le (K := K) (F := F)
    (surface := (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
      (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface
      (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))
    (d := d0)
    (hClaim2 (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))

/--
The per-carrier going-up decoder family on represented hyperplanes.

Each carrier carries one polynomial (its representative chart's Claim2 decoder),
re-expressed in every chart of the same carrier by the affine chart change
(`goingUpCarrierLocalPolynomial`).  Same-carrier consistency therefore holds by
construction (no plane-table well-definedness obligation).
-/
def goingUpCarrierFamily
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0) :
    PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F :=
  goingUpCarrierLocalPolynomial (K := K) (F := F) (k := k) (k * d0)
    (goingUpDecoderOf (K := K) (F := F) hk s B A hClaim2)
    (goingUpDecoderOf_totalDegree_le (K := K) (F := F) hk s B A hClaim2)

omit [Fintype Fˣ] in
/-- The per-carrier going-up decoder family is degree `≤ kd₀`. -/
theorem goingUpCarrierFamily_totalDegree_le
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    (goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2 i).totalDegree ≤ k * d0 :=
  goingUpCarrierLocalPolynomial_totalDegree_le (K := K) (F := F) (k := k) (k * d0) _ _ i

omit [Fintype Fˣ] in
/--
Paper Lemma 7.1 plane-table consistency, **by construction**: the per-carrier
going-up decoder family is same-carrier consistent (nothing needs to be checked: it is the
represented form of carrier-keyed polynomial views).
-/
theorem goingUpCarrierFamily_sameCarrierConsistent
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0) :
    Section8.DistinctNonedge.sameCarrierConsistent (K := K) (F := F) (k := k)
      (goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2) :=
  goingUpCarrierLocalPolynomial_sameCarrierConsistent (K := K) (F := F) (k := k) (k * d0) _ _

omit [DecidableEq F] [Fintype Fˣ] in
/-- The restricted-surface point agreement in chart `i` is the low-degree
agreement of the ambient word `B ∘ s.point` composed with the chart-`i`
parametrization. -/
theorem pointAgreement_restrictedSurface_eq
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (i : PlowDimRepresentedHyperplaneIndex K F k) (P : MvPolynomial (Fin k) F) :
    ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i).pointAgreement P =
      lowDegreeAgreementProb (fun x : Fin k → F =>
        B (s.point ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point x))) P := by
  simp only [plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData,
    plowDimPlaneOracleFlatSurface, plowDimPlanePointOracleSurface, lowDegreeAgreementProb,
    SubfieldAffineFlat.relative_point]
  rfl

omit [Fintype Fˣ] in
/-- **Chart invariance** of the going-up family point
agreement: the chart-`i` point agreement of `goingUpCarrierFamily ... i` equals
the representative chart's point agreement of `goingUpDecoderOf ... (ofIndex i)`.
The family value is the representative decoder pulled along the affine chart
change (`carrierChartChangeToIndex`), whose agreement is reparametrization
invariant (`agreement_pull_relative_eq`). -/
theorem goingUpCarrierFamily_pointAgreement_eq_representative
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i).pointAgreement
        (goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2 i) =
      ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))).pointAgreement
        (goingUpDecoderOf (K := K) (F := F) hk s B A hClaim2
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i)) := by
  set r := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i) with hr
  set dec := goingUpDecoderOf (K := K) (F := F) hk s B A hClaim2
    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i) with hdec
  set cc := carrierChartChangeToIndex (K := K) (F := F) (k := k)
    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i) i rfl with hcc
  have hfam : goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2 i = cc.pull dec := rfl
  rw [hfam, pointAgreement_restrictedSurface_eq hk s B A i (cc.pull dec),
    pointAgreement_restrictedSurface_eq hk s B A r dec]
  exact PCP.MRLowDegree.agreement_pull_relative_eq s cc B dec

omit [DecidableEq F] [Fintype Fˣ] in
/-- The pulled-back plane-vs-point consistency on a represented flat `g`, written
as the acceptance mass of the ambient oracle over lifted samples
(`liftPlanePointSample`). -/
theorem consistency_eq_lift
    {k m d0 : ℕ} (g : SubfieldAffineFlat K F k m) (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) g B A).consistency =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A (g.liftPlanePointSample sample)) := by
  show eventProb (fun sample : PlowDimPlanePointSample K F k =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := k)
        (fun x : ManifoldAmbient F k => B (g.point x))
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat (K := K) (F := F) (d0 := d0) g A)
        sample) = _
  refine eventProb_equiv (Equiv.refl _) _ _ ?_
  intro sample
  exact plowDimPlanePointAccepts_pullbackSubfieldAffineFlat (K := K) (F := F) (d0 := d0) g B A sample

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier invariance of the pulled-back consistency.**  Two
equal-carrier represented flats give the same plane-vs-point consistency: the
sample reparametrization `sampleChangeEquiv` lifts identically into the ambient
space, so the acceptance masses coincide.  (Paper plane-table fact
`A_s(s') := A(affine_s(r'))`: the oracle is queried
on the carrier, never the chart.) -/
theorem consistency_eq_of_carrier_eq
    {k m d0 : ℕ} (R T : SubfieldAffineFlat K F k m) (hcarr : R.carrier = T.carrier)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0) :
    (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) T B A).consistency =
      (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) R B A).consistency := by
  rw [consistency_eq_lift T B A, consistency_eq_lift R B A]
  refine eventProb_equiv (sampleChangeEquiv R T hcarr) _ _ ?_
  intro sample
  rw [liftPlanePointSample_sampleChange R T hcarr sample]

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier invariance of the restricted consistency**:
a represented frame `i` and the representative of its carrier vertex address the
same affine carrier (`carrier_representative` +
`relative_carrier_eq_of_carrier_eq`), so the pulled-back plane-oracle
consistencies agree.  This is the paper plane-table carrier-canonicity;
it holds unconditionally — the subfield
direction-frame change is `K`-rational by the scalar-extension closure, so
`hstable` is not required for this equality. -/
theorem consistency_restrictedSurface_eq_representative
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i).consistency =
      ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))).consistency := by
  set r := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i) with hr
  have hcarr_kp1 : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) r).carrier := by
    rw [PlowDimFixedCoreSection8CarrierVertex.carrier_representative]; rfl
  have hcarr :
      (s.relative (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)).carrier =
        (s.relative (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) r)).carrier :=
    SubfieldAffineFlat.relative_carrier_eq_of_carrier_eq s _ _ hcarr_kp1
  show (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0)
      (s.relative (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)) B A).consistency =
    (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0)
      (s.relative (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) r)) B A).consistency
  exact consistency_eq_of_carrier_eq _ _ hcarr.symm B A

/--
Per-hyperplane mass of the per-carrier going-up decoder family (paper Lemma 7.1
chart invariance + Claim2 maximizer).

For each chart `i`, the per-carrier family value `goingUpCarrierFamily ... i`
equals (in chart `i`) the representative chart's Claim2 decoder of the same
carrier (`goingUpCarrierFamily_pointAgreement_eq_representative`, proved via the
reparametrization-invariant chart change); under the carrier-canonicity of the
restricted consistency (`consistency_restrictedSurface_eq_representative`) the
representative Claim2 maximizer bound transports to chart `i`.
-/
theorem goingUpCarrierFamily_pointAgreement_ge
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (_hstable : PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0) s B A)
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i).consistency
      - mrLemma9GoingUpPreviousLoss K F k d0 ≤
      ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
        (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i).pointAgreement
        (goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2 i) := by
  -- MR Lemma 7.1 chart invariance.  Set
  -- `r := representative (ofIndex i)`.  By `goingUpCarrierFamily_pointAgreement_eq_representative`
  -- (reparametrization-invariant chart change) the chart-`i` family agreement
  -- equals the representative's agreement of `goingUpDecoderOf ... (ofIndex i)`; by
  -- `consistency_restrictedSurface_eq_representative` the restricted consistency is
  -- carrier-invariant.  Since `goingUpDecoderOf ... (ofIndex i)` is
  -- `Claim2.localDecoder (restrictedSurface r)`, the representative bound
  -- `Claim2.consistency_sub_loss_le_localDecoder_agreement` closes the goal.
  rw [goingUpCarrierFamily_pointAgreement_eq_representative hk s B A hClaim2 i,
    consistency_restrictedSurface_eq_representative hk s B A i]
  set r := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i) with hr
  have hdeceq : goingUpDecoderOf (K := K) (F := F) hk s B A hClaim2
      (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i) =
        Claim2.localDecoder K F ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface r) d0 (hClaim2 r) := rfl
  rw [hdeceq]
  exact Claim2.consistency_sub_loss_le_localDecoder_agreement
    (K := K) (F := F)
    (surface := (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
      (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface r) (d := d0) hk (hClaim2 r)

/--
Average mass of the per-carrier going-up decoder family meets the paper Claim2
loss budget (assembled from the per-hyperplane chart-invariant bound and the
`consistency_le_average` uniformity).
-/
theorem goingUpCarrierFamily_avg_mass
    {k m d0 : ℕ} (hk : 2 ≤ k) (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (hstable : PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0) s B A)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (hClaim2 : ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
      Claim2 K F
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface i) d0)
    {γ : ℝ}
    (hγ_le : γ ≤ (plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0) s B A).consistency) :
    letI := (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
      (K := K) (F := F) (d0 := d0) hk s B A).hyperplaneFintype
    γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
      Probability.avg (fun h : (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).Hyperplane =>
        ((plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A).restrictedSurface h).pointAgreement
          (goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2 h)) := by
  classical
  set hRestrict := plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
    (K := K) (F := F) (d0 := d0) hk s B A with hres
  let := hRestrict.hyperplaneFintype
  have : Nonempty hRestrict.Hyperplane :=
    (inferInstance : Nonempty (PlowDimRepresentedHyperplaneIndex K F k))
  set loss := mrLemma9GoingUpPreviousLoss K F k d0 with hloss
  have hper : ∀ h : hRestrict.Hyperplane,
      (hRestrict.restrictedSurface h).consistency - loss ≤
        (hRestrict.restrictedSurface h).pointAgreement
          (goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2 h) := fun h =>
    goingUpCarrierFamily_pointAgreement_ge (K := K) (F := F) hk s B A hstable hClaim2 h
  have h1 : γ - loss ≤ (plowDimPlaneOracleFlatSurface
      (K := K) (F := F) (d0 := d0) s B A).consistency - loss := sub_le_sub_right hγ_le loss
  have h2 : (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) s B A).consistency - loss ≤
      Probability.avg (fun h : hRestrict.Hyperplane =>
        (hRestrict.restrictedSurface h).consistency) - loss :=
    sub_le_sub_right hRestrict.consistency_le_average loss
  have h3 : Probability.avg (fun h : hRestrict.Hyperplane =>
        (hRestrict.restrictedSurface h).consistency) - loss =
      Probability.avg (fun h : hRestrict.Hyperplane =>
        (hRestrict.restrictedSurface h).consistency - loss) := by rw [avg_sub_const]
  exact h1.trans (h2.trans (h3.trans_le (Probability.avg_le_avg' hper)))

/-! ### Going up via subspace low-degree-test consolidation (paper Lemma 8.2/8.3) -/

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
**Numeric reconciliation (§8.3).**

The Lemma-8.3 consolidation compression radius `√(2kd₀/|F|)` is dominated by the
paper going-up theta loss `2·θ_{k+1}`: `3·√(2kd₀/|F|) ≤ 2·θ_{k+1}` whenever
`2kd₀/|F| ≤ 1` (the paper field-size regime).

Proof: `√x ≤ ⁴√x` for `x ∈ [0,1]` (`sqrt_le_mrFourthRoot_of_le_one`), then
`x = 2kd₀/|F| ≤ 16·((k+1)d₀/|F|) = 16y` (since `2k ≤ 16(k+1)`), and
`⁴√(16y) = 2·⁴√y`, so `√x ≤ 2·⁴√y`, while `2θ_{k+1} = 32·(⁴√y + ⁸√(1/|K|))
≥ 32·⁴√y ≥ 6·⁴√y ≥ 3·√x`.  No quadratic-to-linear inequality is used. -/
theorem goingUpSqrt_le_two_theta
    {k d0 : ℕ}
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (hF_pos : 0 < (Fintype.card F : ℝ)) :
    3 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
  unfold mrLemma9DimensionTheta mrDimensionTheta
  set y : ℝ := ((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hy_nonneg : 0 ≤ y := by rw [hy]; push_cast; positivity
  have hx_nonneg : 0 ≤ x := by rw [hx]; positivity
  have hsqrt_le : Real.sqrt x ≤ mrFourthRoot x :=
    sqrt_le_mrFourthRoot_of_le_one hx_nonneg hle1
  have hx_le : x ≤ 16 * y := by
    rw [hx, hy]; push_cast
    rw [div_le_iff₀ hF_pos]
    have he : 16 * ((k + 1 : ℝ) * (d0 / (Fintype.card F : ℝ))) * (Fintype.card F : ℝ)
        = 16 * ((k + 1 : ℝ) * d0) := by field_simp
    rw [he]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d0]
  have hmono : mrFourthRoot x ≤ mrFourthRoot (16 * y) := mrFourthRoot_le hx_le
  have h16 : mrFourthRoot (16 * y) = 2 * mrFourthRoot y := by
    unfold mrFourthRoot
    have h1 : Real.sqrt (16 * y) = 4 * Real.sqrt y := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [h1, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hfr_y_nonneg : 0 ≤ mrFourthRoot y := mrFourthRoot_nonneg
  have heighth_nonneg : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hchain : Real.sqrt x ≤ 2 * mrFourthRoot y :=
    calc Real.sqrt x ≤ mrFourthRoot x := hsqrt_le
      _ ≤ mrFourthRoot (16 * y) := hmono
      _ = 2 * mrFourthRoot y := h16
  nlinarith [hchain, hfr_y_nonneg, heighth_nonneg]

/-- **Quadratic-side Lemma 6.3 budget at the
conditional-density constants**: with the paper
datum scale `Δ = 16ε₀`, level `η² − 40ε₀` and concentration scale `ε = 8ε₀`,
the Lemma 6.3 budget LHS `(4/Δ)·(1/(c·(8ε₀)²)) = 1/(256·c·ε₀³)` sits below the
transported mass `8ε₀` once the §6.3 cover-mass primitive `2 < c·ε₀⁴` holds
(`2048·c·ε₀⁴ > 4096 > 1`). -/
private lemma goingUpEq5_coverPair_budget
    (ε₀ c : ℝ) (hε_pos : 0 < ε₀) (hcrit : 2 < c * ε₀ ^ 4) :
    (4 / (16 * ε₀)) * (1 / (c * (8 * ε₀) ^ (2 : ℕ))) < 8 * ε₀ := by
  have hc : 0 < c := by nlinarith [pow_pos hε_pos 4]
  have hε3 : 0 < c * ε₀ ^ (3 : ℕ) := by positivity
  have hLHS_eq : (4 / (16 * ε₀)) * (1 / (c * (8 * ε₀) ^ (2 : ℕ)))
      = (1 / 256) * (1 / (c * ε₀ ^ (3 : ℕ))) := by
    field_simp; ring
  rw [hLHS_eq]
  have h1 : 1 / (c * ε₀ ^ (3 : ℕ)) < ε₀ := by
    rw [div_lt_iff₀ hε3]; nlinarith [hcrit, hε_pos]
  have hpos : 0 < 1 / (c * ε₀ ^ (3 : ℕ)) := by positivity
  nlinarith [h1, hε_pos, hpos]

/-- **Linear case B budget**: the Lemma 6.3 budget LHS
`(4/(2ε₀))·(1/(c·(√(51ε₀))²)) = 2/(51·c·ε₀²)` is below `ε₀` under the §6.3
cover-mass primitive `2 < c·ε₀⁴` and the field regime `ε₀ ≤ 1`
(`102·c·ε₀³ ≥ 102·c·ε₀⁴ > 204 > 4`). -/
private lemma goingUpLinear_coverPair_budgetB
    (ε₀ c : ℝ) (hε_pos : 0 < ε₀) (hε_le1 : ε₀ ≤ 1) (hcrit : 2 < c * ε₀ ^ 4) :
    (4 / (2 * ε₀)) * (1 / (c * Real.sqrt (51 * ε₀) ^ (2 : ℕ))) < ε₀ := by
  have hc : 0 < c := by nlinarith [pow_pos hε_pos 4]
  have hsq : Real.sqrt (51 * ε₀) ^ (2 : ℕ) = 51 * ε₀ := Real.sq_sqrt (by positivity)
  rw [hsq]
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  -- `4·1 < ε₀·(2ε₀·(c·51ε₀)) = 102·c·ε₀³`, from `c·ε₀³ ≥ c·ε₀⁴ > 2`.
  have hmono : c * ε₀ ^ 4 ≤ c * ε₀ ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hc.le (pow_nonneg hε_pos.le 3))
      (sub_nonneg.mpr hε_le1)]
  nlinarith [hcrit, hmono, hε_pos]

/-- **Linear case A budget**: the Lemma 6.3 budget LHS
is below `2·√(51ε₀)` (case-A transported mass), via `budgetB` and
`ε₀ ≤ √(51ε₀)` for `ε₀ ≤ 1`. -/
private lemma goingUpLinear_coverPair_budgetA
    (ε₀ c : ℝ) (hε_pos : 0 < ε₀) (hε_le1 : ε₀ ≤ 1) (hcrit : 2 < c * ε₀ ^ 4) :
    (4 / (2 * ε₀)) * (1 / (c * Real.sqrt (51 * ε₀) ^ (2 : ℕ))) <
      2 * Real.sqrt (51 * ε₀) := by
  have hB := goingUpLinear_coverPair_budgetB ε₀ c hε_pos hε_le1 hcrit
  have hε_le_σ : ε₀ ≤ Real.sqrt (51 * ε₀) := by
    have h1 : ε₀ * ε₀ ≤ 51 * ε₀ := by
      nlinarith [mul_nonneg hε_pos.le (sub_nonneg.mpr hε_le1), hε_pos]
    calc ε₀ = Real.sqrt (ε₀ * ε₀) := (Real.sqrt_mul_self hε_pos.le).symm
      _ ≤ Real.sqrt (51 * ε₀) := Real.sqrt_le_sqrt h1
  have hσ_nn : 0 ≤ Real.sqrt (51 * ε₀) := Real.sqrt_nonneg _
  linarith

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- Linear-side τ-reconciliation `ε₀ + 3·√(51ε₀) ≤ 2·θ_{k+1}`, with
`ε₀ = √(2kd₀/|F|)`.  With `x = 2kd₀/|F| ≤ 1` and `y = (k+1)d₀/|F|`, `√x ≤ ⁴√x ≤ 2·⁴√y`
and `√(51√x) ≤ (17/2)·⁴√y` (`sqrt_fiftyOne_mul_eps_le_fourthRoot_succ`), so the left side
is at most `(2 + 3·17/2)·⁴√y ≤ 32·⁴√y ≤ 2θ_{k+1}` (same chain as
`goingUpSqrt_le_two_theta`).  The version at the cover radius `ρ`, used by
`exists_planeOracleGoingUpLinearDatum_of_geometry`, is
`goingUpCoverRadius_tau_le_two_theta`. -/
theorem goingUpLinear_tau_le_two_theta
    {k d0 : ℕ}
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (hF_pos : 0 < (Fintype.card F : ℝ)) :
    Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
        3 * Real.sqrt (51 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) ≤
      2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
  unfold mrLemma9DimensionTheta mrDimensionTheta
  set y : ℝ := ((k + 1 : ℕ) : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ)) with hy
  set x : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hx
  have hx_nonneg : 0 ≤ x := by rw [hx]; positivity
  have hsqrt_le : Real.sqrt x ≤ mrFourthRoot x :=
    sqrt_le_mrFourthRoot_of_le_one hx_nonneg hle1
  have hfrx_nn : 0 ≤ mrFourthRoot x := mrFourthRoot_nonneg
  -- `√(51·√x) = √51·⁴√x ≤ 8·⁴√x`
  have hsplit : Real.sqrt (51 * Real.sqrt x) = Real.sqrt 51 * mrFourthRoot x := by
    unfold mrFourthRoot; rw [Real.sqrt_mul (by norm_num)]
  have h51 : Real.sqrt 51 ≤ 8 := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hterm : Real.sqrt (51 * Real.sqrt x) ≤ (17 / 2) * mrFourthRoot y := by
    rw [hx, hy]; exact PCP.MRLowDegree.sqrt_fiftyOne_mul_eps_le_fourthRoot_succ F
  -- `⁴√x ≤ 2·⁴√y`
  have hx_le : x ≤ 16 * y := by
    rw [hx, hy]; push_cast
    rw [div_le_iff₀ hF_pos]
    have he : 16 * ((k + 1 : ℝ) * (d0 / (Fintype.card F : ℝ))) * (Fintype.card F : ℝ)
        = 16 * ((k + 1 : ℝ) * d0) := by field_simp
    rw [he]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d0]
  have hmono : mrFourthRoot x ≤ mrFourthRoot (16 * y) := mrFourthRoot_le hx_le
  have h16 : mrFourthRoot (16 * y) = 2 * mrFourthRoot y := by
    unfold mrFourthRoot
    have h1 : Real.sqrt (16 * y) = 4 * Real.sqrt y := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    rw [h1, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hfr_y_nonneg : 0 ≤ mrFourthRoot y := mrFourthRoot_nonneg
  have heighth_nonneg : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hchain : mrFourthRoot x ≤ 2 * mrFourthRoot y := hmono.trans (le_of_eq h16)
  linarith [hsqrt_le, hterm, hchain, hfr_y_nonneg, heighth_nonneg, hfrx_nn]

omit [Fintype Fˣ] in
/--
**Going-up via the linear Lemma 8.3 consistency-cover lemma.**

This is the Moshkovitz–Raz Lemma 8.3 going-up reduction, built on
`PCP.MRLowDegree.lemma83_engine_of_consistency_cover`.  From

* the going-up consistency `δ = γ − loss ≤ Pr[consistentPair]` over the
  linear Lemma 6.3 consistency sample space (the test's input consistency:
  pointwise `A(s)(x)=A(x)`, not a threshold and not the Lemma 8.1 quadratic
  pair-intersection event);
* the whole-subspace Lemma 6.1 cover `1 − δcov ≤ Pr[¬consistentPair ∨ explainedPair]`
  obtained by applying Lemma 6.1 to the Lemma 8.2 decoding curve;
* the distributional-oracle transport data `toSample`/`hdom`/`hpairExpl`/`hExplDens`
  used by the Lemma 6.3 consolidation step,

`lemma83_engine_of_consistency_cover` produces a candidate `Q ∈ L` of degree `≤ 2kd₀` whose
global agreement is at least the linear threshold `δ − 3ε₀`, which reconciles to the going-up
target `γ − (loss + 2θ_{k+1})` via `goingUpSqrt_le_two_theta` (`3ε₀ ≤ 2θ_{k+1}`).

The candidates' line-density is supplied by the consistency and cover transport, not by a
union bound over the degenerate self-consistent surface system.

The proof of Lemma 9.1 in this file does not use this theorem. It goes through
`goingUp_of_linearDatum`, which works with a separate Lemma 6.3 sampler and a
conditional-density transport instead of a map `toSample`; a deterministic `toSample` from a
pair space smaller than the line sampler cannot satisfy `hdom`
(`deterministic_hdom_impossible`). -/
theorem goingUp_of_lemma83Engine
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    {γ δcov δ' : ℝ}
    {Pair : Type*} [Fintype Pair] [Nonempty Pair]
    (L : Finset (MvPolynomial (Fin (k + 1)) F))
    (consistentPair explainedPair : Pair → Prop)
    (toSample : Pair → ((Fin (k + 1) → K) × (Fin (k + 1) → F)))
    (expl : MvPolynomial (Fin (k + 1)) F →
      ((Fin (k + 1) → K) × (Fin (k + 1) → F)) → Prop)
    (hGoodDeg : ∀ Q ∈ L, Q.totalDegree ≤ 2 * k * d0)
    (hle1 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1)
    (hsqrt_pos : 0 < Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos : 0 < δ')
    (hCard : (L.card : ℝ) ≤ 4 / δ')
    (hConsist : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤ eventProb consistentPair)
    (hCover : 1 - δcov ≤
      eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair))
    (hdom : ∀ E : ((Fin (k + 1) → K) × (Fin (k + 1) → F)) → Prop,
      eventProb (fun pair : Pair => E (toSample pair)) ≤ eventProb E)
    (hpairExpl : ∀ pair : Pair, consistentPair pair ∧ explainedPair pair →
      ∃ Q : MvPolynomial (Fin (k + 1)) F, Q ∈ L ∧ expl Q (toSample pair))
    (hExplDens : ∀ sample Q, Q ∈ L → expl Q sample →
      (γ - mrLemma9GoingUpPreviousLoss K F k d0)
          - 2 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        agreementHittingRate (K := K) (F := F)
          (fun x : Fin (k + 1) → F => B (s.point x)) Q sample)
    (hBudget : (4 / δ') *
        (1 / ((Fintype.card K : ℝ) *
          Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ))) <
        (γ - mrLemma9GoingUpPreviousLoss K F k d0) - δcov) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ 2 * k * d0 ∧
      γ - (mrLemma9GoingUpPreviousLoss K F k d0 +
            2 * mrLemma9DimensionTheta K F (k + 1) d0) ≤
        (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A).pointAgreement P := by
  classical
  have hF_pos : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  set ε₀ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε₀
  set δ : ℝ := γ - mrLemma9GoingUpPreviousLoss K F k d0 with hδ
  obtain ⟨Q, hQmem, hQheavy⟩ :=
    PCP.MRLowDegree.lemma83_engine_of_consistency_cover
      (K := K) (F := F) (k := k + 1) (ι := MvPolynomial (Fin (k + 1)) F)
      (fun x : Fin (k + 1) → F => B (s.point x)) id L
      consistentPair explainedPair
      (γ := δ) (δcov := δcov) (δ' := δ')
      (level := δ - 2 * ε₀) (τ := δ - 3 * ε₀) (ε := ε₀)
      hConsist hCover hδ'_pos hCard hsqrt_pos (by linarith)
      toSample hdom expl hpairExpl hExplDens hBudget
  refine ⟨Q, hGoodDeg Q hQmem, ?_⟩
  -- `lowDegreeAgreementProb = pointAgreementOracle = (…).pointAgreement` (all defeq).
  have heq : (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A).pointAgreement Q =
      lowDegreeAgreementProb (K := F) (n := k + 1)
        (fun x : Fin (k + 1) → F => B (s.point x)) Q := rfl
  have hreconcile :=
    goingUpSqrt_le_two_theta (K := K) (F := F) (k := k) (d0 := d0) hle1 hF_pos
  -- `γ − (loss + 2θ) = δ − 2θ ≤ δ − 3ε₀ ≤ lowDegreeAgreementProb = pointAgreement`.
  rw [heq]
  simp only [id_eq] at hQheavy
  rw [← hε₀] at hreconcile
  linarith [hQheavy, hreconcile]

/--
**Linear Section 8 going-up datum.**

This is the §8.3 datum used by `goingUp_of_linearDatum`.  It is
kept separate from `Lemma82OracleInput`: the latter is the quadratic Lemma 8.2
eq.(5) decoder datum, while this record carries the linear Lemma 6.3 consistency
mass and cover event.
-/
structure PlaneOracleGoingUpLinearDatum
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    (γ : ℝ) where
  /-- The Lemma 6.1 cover loss in the linear consistency sample space. -/
  δcov : ℝ
  /-- The list-size parameter used by Lemma 6.3. -/
  δ' : ℝ
  /-- The linear consistency/cover sample space, not the Lemma 8.1 quadratic pair event. -/
  Pair : Type*
  [pairFintype : Fintype Pair]
  [pairNonempty : Nonempty Pair]
  /-- The candidate list supplied by the Section 8 list construction. -/
  L : Finset (MvPolynomial (Fin (k + 1)) F)
  /-- The pointwise/subspace consistency event, with linear mass. -/
  consistentPair : Pair → Prop
  /-- The whole-subspace explanation event. -/
  explainedPair : Pair → Prop
  /-- Degree bound for candidates in `L`. -/
  hGoodDeg : ∀ Q ∈ L, Q.totalDegree ≤ 2 * k * d0
  /-- Positivity of the list-size parameter. -/
  hδ'_pos : 0 < δ'
  /-- List-size bound for Lemma 6.3. -/
  hCard : (L.card : ℝ) ≤ 4 / δ'
  /-- Linear consistency mass: this is the `δ`-mass, not the Lemma 8.1 `δ²` mass. -/
  hConsist :
    γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤ eventProb consistentPair
  /-- Lemma 6.1 whole-subspace cover for the same consistency event. -/
  hCover :
    1 - δcov ≤ eventProb (fun pair : Pair => ¬ consistentPair pair ∨ explainedPair pair)
  /-- The §6.2 Lemma 6.3 sampler (paper: the represented-hyperplane ensemble
  `S^k_{k-1}`). -/
  Samp : Type
  [sampFintype : Fintype Samp]
  /-- Per-candidate per-sample agreement density with the fixed oracle `B∘s.point`. -/
  density : MvPolynomial (Fin (k + 1)) F → Samp → ℝ
  /-- The Cor 5.6 / Lemma 6.3 level threshold. -/
  level : ℝ
  /-- The Cor 5.6 / Lemma 6.3 concentration scale. -/
  ε : ℝ
  /-- The concentration scale is positive. -/
  hε_pos : 0 < ε
  /-- §6.2 conditional-density transport: the
  consistent-and-explained pair mass is covered by the threshold event plus the
  level (the paper's `Pr[C∧E] ≤ Pr[B] + Pr[C|E∧¬B]` step). -/
  hcoverPair :
    eventProb (fun pair : Pair => consistentPair pair ∧ explainedPair pair) ≤
      eventProb (fun smp : Samp => ∃ Q ∈ L, level ≤ density Q smp) + level
  /-- Cor 5.6 per-candidate sampler variance. -/
  hvar : ∀ Q ∈ L,
    Probability.avg (fun smp : Samp =>
      (density Q smp - lowDegreeAgreementProb (K := F) (n := k + 1)
        (fun x : Fin (k + 1) → F => B (s.point x)) Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ)
  /-- Reconcile: the consolidation threshold `level − ε` clears the going-up target. -/
  hτ_le : γ - (mrLemma9GoingUpPreviousLoss K F k d0 +
      2 * mrLemma9DimensionTheta K F (k + 1) d0) ≤ level - ε
  /-- The Lemma 6.3 budget at the transported linear mass `δ − δcov − level`. -/
  hBudget :
    (4 / δ') * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
      (γ - mrLemma9GoingUpPreviousLoss K F k d0) - δcov - level

attribute [instance] PlaneOracleGoingUpLinearDatum.pairFintype
  PlaneOracleGoingUpLinearDatum.pairNonempty
  PlaneOracleGoingUpLinearDatum.sampFintype

omit [Fintype Fˣ] in
/--
Runs the linear Section 8 datum through the Lemma 6.3
consolidation (`exists_heavy_candidate_of_mr_sampler_budget`), via the §6.2
conditional-density transport fields: `hConsist` + `hCover` give the
consistent-and-explained pair mass `δ − δcov`
(`consistentExplained_mass_ge`), `hcoverPair` transports it to the sampler
threshold event at the loss `level`, and the Cor 5.6 variance `hvar` + budget
`hBudget` consolidate to a globally heavy candidate at threshold
`level − ε ≥ γ − (loss + 2θ_{k+1})` (`hτ_le`).
-/
theorem goingUp_of_linearDatum
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    {γ : ℝ}
    (dat : PlaneOracleGoingUpLinearDatum (K := K) (F := F) s B A γ) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ 2 * k * d0 ∧
      γ - (mrLemma9GoingUpPreviousLoss K F k d0 +
            2 * mrLemma9DimensionTheta K F (k + 1) d0) ≤
        (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A).pointAgreement P := by
  classical
  -- Step 1 (pair space): consistency + whole-subspace cover ⇒ C∧E mass.
  have hpairMass :
      (γ - mrLemma9GoingUpPreviousLoss K F k d0) - dat.δcov ≤
        eventProb (fun pair : dat.Pair =>
          dat.consistentPair pair ∧ dat.explainedPair pair) := by
    have h := consistentExplained_mass_ge dat.consistentPair dat.explainedPair dat.hCover
    linarith [h, dat.hConsist]
  -- Step 2 (§6.2 conditional-density transport): C∧E mass ⇒ sampler cover mass.
  have hcoverMass :
      (γ - mrLemma9GoingUpPreviousLoss K F k d0) - dat.δcov - dat.level ≤
        eventProb (fun smp : dat.Samp =>
          ListSoundness.goodIndexedEvent dat.L
            (fun Q smp => dat.level ≤ dat.density Q smp) smp) := by
    show (γ - mrLemma9GoingUpPreviousLoss K F k d0) - dat.δcov - dat.level ≤
      eventProb (fun smp : dat.Samp => ∃ Q ∈ dat.L, dat.level ≤ dat.density Q smp)
    linarith [hpairMass, dat.hcoverPair]
  -- Step 3: the sharp Lemma 6.3 consolidation (variance from Cor 5.6).
  obtain ⟨Q, hQL, hQheavy⟩ :=
    PCP.MRLowDegree.exists_heavy_candidate_of_mr_sampler_budget
      (Ω := dat.Samp) (ι := MvPolynomial (Fin (k + 1)) F)
      dat.L dat.density
      (fun Q => lowDegreeAgreementProb (K := F) (n := k + 1)
        (fun x : Fin (k + 1) → F => B (s.point x)) Q)
      (level := dat.level) (τ := dat.level - dat.ε) (ε := dat.ε)
      (γ := (γ - mrLemma9GoingUpPreviousLoss K F k d0) - dat.δcov - dat.level)
      (δ := dat.δ') (H := Fintype.card K)
      dat.hε_pos dat.hδ'_pos
      (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))
      (le_of_eq (by ring)) dat.hCard hcoverMass dat.hBudget dat.hvar
  refine ⟨Q, dat.hGoodDeg Q hQL, ?_⟩
  have heq : (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A).pointAgreement Q =
      lowDegreeAgreementProb (K := F) (n := k + 1)
        (fun x : Fin (k + 1) → F => B (s.point x)) Q := rfl
  rw [heq]
  linarith [hQheavy, dat.hτ_le]

omit [Fintype Fˣ] in
/--
**Lemma 8.3 source-datum assembly from a Lemma 8.2 decoder provider.**

This produces the linear `PlaneOracleGoingUpLinearDatum` of the §8.3 source theorem from:

* a `PCP.SubspaceLDTSystem F (k+1)` for the hyperplane-vs-point experiment,
  whose `consistency` of the fixed point oracle `a₀ x = B (s.point x)` is at
  least the going-up consistency mass `δ = γ − previousLoss` (`hcons`);
* a *per-oracle* Lemma 8.2 decoder provider (`prov`), the §7.4 large-clique
  geometry input, supplied as a hypothesis;
* the system subspace Schwartz–Zippel input (`hSZ`); and
* the §6.2 conditional-density transport + Cor 5.6 variance fields
  (`Samp`, `density`, `hcoverPairGen`, `hvarGen`), phrased generically in the
  list `L` that Lemma 6.1 produces internally, together with the consolidation
  constants (`level`, `ε`, `hτ_le`, `hBudget`).

Proof: pass `prov` through `Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs`
(Lemma 8.2 ⇒ `IsSubspaceDecoder` with the quadratic decoder `f g = g² − 3ε₀`),
then `subspaceLDT_listDecoding_of_decoding` (Lemma 6.1) at the chosen cover loss
`δcov` to obtain the list `L`, its degree/size bounds, and the linear cover
`1 − δcov`; finally assemble all 15 datum fields. -/
theorem exists_planeOracleGoingUpLinearDatum_of_listProvider
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    {γ : ℝ}
    (𝒮 : PCP.SubspaceLDTSystem.{_, u} F (k + 1))
    (hcons : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
      𝒮.consistency (fun x : Fin (k + 1) → F => B (s.point x)))
    (hd' : 2 * k * d0 + 3 ≤ Fintype.card F) (hd1 : 1 ≤ 2 * k * d0)
    (prov : ∀ (a : (Fin (k + 1) → F) → F) {η : ℝ}, 0 < η → η ≤ 𝒮.consistency a →
      0 < η ^ 2 - 3 * (16 * goingUpCoverRadius K F k d0) →
      Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k) (2 * k * d0)
        (16 * goingUpCoverRadius K F k d0) a η)
    (hSZ : ∀ Q : MvPolynomial (Fin (k + 1)) F, Q.totalDegree ≤ 2 * k * d0 →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧
          MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    {δcov : ℝ}
    -- The outer Schwartz–Zippel list-decoding radius below is the degree-only radius
    -- `εSZ := √(2kd₀/|F|)` of `PCP.subspaceLDT_listDecoding_of_decoding` (a fact about `F` and the
    -- decoding degree `2kd₀` alone, independent of `K`).  It is at most the `|F|`-independent cover
    -- radius `ρ := goingUpCoverRadius K F k d0`, which sets the Lemma 8.2 datum scale `Δ = 16ρ`.
    -- Only the `Δ`-position (`3 * (16 * ·)`) uses `ρ`; every other position (the `g` argument,
    -- the standalone subtraction, `hδcov_lo`, the denominator of `hBudget`) uses `εSZ`.
    (hδcov_lo :
      Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) < δcov)
    (hδcov_hi : δcov < 1)
    (hδ'_feas :
      2 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        (fun g => g ^ 2 -
            3 * (16 * goingUpCoverRadius K F k d0))
            (δcov - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (hδ'_pos :
      0 < (fun g => g ^ 2 -
            3 * (16 * goingUpCoverRadius K F k d0))
            (δcov - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))
    (Samp : Type) [Fintype Samp]
    (density : MvPolynomial (Fin (k + 1)) F → Samp → ℝ)
    (hcoverPairGen : ∀ (L : Finset (MvPolynomial (Fin (k + 1)) F)) {lv : ℝ}, 0 ≤ lv →
      eventProb (fun ω : 𝒮.Ω =>
          𝒮.localVal ω = B (s.point (𝒮.pt ω)) ∧ ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
        eventProb (fun smp : Samp => ∃ Q ∈ L, lv ≤ density Q smp) + lv)
    (hvarGen : ∀ Q : MvPolynomial (Fin (k + 1)) F,
      Probability.avg (fun smp : Samp =>
        (density Q smp - lowDegreeAgreementProb (K := F) (n := k + 1)
          (fun x : Fin (k + 1) → F => B (s.point x)) Q) ^ (2 : ℕ)) ≤
        1 / (Fintype.card K : ℝ))
    (level ε : ℝ) (hlevel_nonneg : 0 ≤ level) (hε_pos : 0 < ε)
    (hτ_le : γ - (mrLemma9GoingUpPreviousLoss K F k d0 +
        2 * mrLemma9DimensionTheta K F (k + 1) d0) ≤ level - ε)
    (hBudget :
      (4 / ((fun g => g ^ 2 -
            3 * (16 * goingUpCoverRadius K F k d0))
            (δcov - Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))) -
          Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        (γ - mrLemma9GoingUpPreviousLoss K F k d0) - δcov - level) :
    ∃ _ : PlaneOracleGoingUpLinearDatum.{_, _, u} (K := K) (F := F) s B A γ, True := by
  classical
  set ε₀ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hε₀def
  set ρ : ℝ := goingUpCoverRadius K F k d0 with hρdef
  set a₀ : (Fin (k + 1) → F) → F := fun x => B (s.point x) with ha₀def
  set δ' : ℝ := (fun g => g ^ 2 - 3 * (16 * ρ)) (δcov - ε₀) - ε₀ with hδ'def
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀def]
    apply Real.sqrt_pos.mpr
    apply div_pos
    · have : (1 : ℝ) ≤ ((2 * k * d0 : ℕ) : ℝ) := by exact_mod_cast hd1
      linarith
    · have : (0 : ℕ) < Fintype.card F := by omega
      exact_mod_cast this
  have hρ_pos : 0 < ρ := by rw [hρdef]; exact goingUpCoverRadius_pos K F k d0
  have h16ρ_pos : 0 < 16 * ρ := by linarith
  have hDecode : PCP.IsSubspaceDecoder 𝒮 (2 * k * d0)
      (fun g => g ^ 2 - 3 * (16 * ρ)) :=
    Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs
      (K := K) (F := F) (k := k) 𝒮 h16ρ_pos prov
  obtain ⟨L, hLcard, hLdeg, _hLheavy, hLcover⟩ :=
    PCP.subspaceLDT_listDecoding_of_decoding (F := F) (m := k + 1) 𝒮
      (d' := 2 * k * d0) hd' hd1 (by omega)
      (f := fun g => g ^ 2 - 3 * (16 * ρ)) hDecode hSZ a₀
      (δ := δcov) hδcov_lo hδcov_hi hδ'_feas hδ'_pos
  have hδ'pos : 0 < δ' := by rw [hδ'def]; exact hδ'_pos
  refine ⟨{
    δcov := δcov
    δ' := δ'
    Pair := 𝒮.Ω
    pairFintype := 𝒮.ωFintype
    pairNonempty := 𝒮.ωNonempty
    L := L
    consistentPair := fun ω => 𝒮.localVal ω = a₀ (𝒮.pt ω)
    explainedPair := fun ω => ∃ Q ∈ L, 𝒮.subExplains Q ω
    Samp := Samp
    sampFintype := inferInstance
    density := density
    level := level
    ε := ε
    hε_pos := hε_pos
    hGoodDeg := ?_
    hδ'_pos := hδ'pos
    hCard := ?_
    hConsist := ?_
    hCover := ?_
    hcoverPair := ?_
    hvar := ?_
    hτ_le := hτ_le
    hBudget := ?_ }, trivial⟩
  · intro Q hQ; exact hLdeg Q hQ
  · have h2 : (L.card : ℝ) ≤ 2 / δ' := by
      have := hLcard
      rwa [← hδ'def] at this
    have hle : (2 : ℝ) / δ' ≤ 4 / δ' := by
      gcongr
      norm_num
    linarith [h2, hle]
  · show γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
      eventProb (fun ω : 𝒮.Ω => 𝒮.localVal ω = a₀ (𝒮.pt ω))
    exact hcons
  · exact hLcover
  · show eventProb (fun ω : 𝒮.Ω =>
        𝒮.localVal ω = a₀ (𝒮.pt ω) ∧ ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
      eventProb (fun smp : Samp => ∃ Q ∈ L, level ≤ density Q smp) + level
    exact hcoverPairGen L hlevel_nonneg
  · intro Q _hQ
    exact hvarGen Q
  · exact hBudget

/-- Budget arithmetic for the canonical cover loss
`δcov = ε₀ + √(51ε₀)`, which gives `δ' = 2ε₀`: the Lemma 6.3 list-decoding
budget LHS is `< ε₀` once the §6.3 Chebyshev cover-mass primitive `2 < c·ε₀⁴`
holds. -/
private lemma goingUpGeometry_budget_lt_eps
    (ε₀ c : ℝ) (hε_pos : 0 < ε₀) (hcrit : 2 < c * ε₀ ^ 4) :
    (4 / (2 * ε₀)) * (1 / (c * ε₀ ^ (2 : ℕ))) < ε₀ := by
  have hε4_pos : 0 < ε₀ ^ 4 := by positivity
  have hc_pos : 0 < c := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hε4_pos)]
  have hden_pos : 0 < c * ε₀ ^ (2 : ℕ) := by positivity
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  nlinarith [hcrit, hε_pos, hc_pos]

omit [Fintype Fˣ] in
/--
**Numeric discharge of the going-up linear datum.**

Same geometry inputs as `exists_planeOracleGoingUpLinearDatum_of_listProvider`, with the
numeric obligations discharged from the standing margin
`hmargin : 2ρ + √(51ρ) ≤ δ`, the locality cap `hδ_hi : δ < 1`, and the field-size bounds
`hK : 2^48 ≤ |K|` and `hFq : 2^20·(k+1)·d₀ ≤ |F|`, where `ρ = goingUpCoverRadius K F k d0`
is the `|F|`-independent cover radius.  The field-size bounds give the cover-mass bound
`2 < |K|·ρ⁴` and `ρ ≤ 1`.  At the datum scale `Δ = 16ρ` the canonical cover loss
`δcov := ρ + √(51ρ)` gives `δ' = (√(51ρ))² − 3·(16ρ) − ρ = 2ρ`.

The consolidation constants are chosen by a case split, with `σ := √(51ρ)` and `ε := σ`:

* **Case A** (`ρ + 2σ ≤ δ`): `level := δ − δcov − σ ≥ 0`, transported mass `σ`;
* **Case B** (`δ < ρ + 2σ`): `level := 0`, transported mass `δ − δcov ≥ ρ`
  (from `hmargin`).

In both cases the threshold clears the going-up target by the reconciliation
`ρ + 3σ ≤ 2θ_{k+1}`, and the budget follows from `goingUpLinear_coverPair_budgetB`
together with `ρ ≤ σ`. -/
theorem exists_planeOracleGoingUpLinearDatum_of_geometry
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    {γ : ℝ}
    (𝒮 : PCP.SubspaceLDTSystem.{_, u} F (k + 1))
    (hcons : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
      𝒮.consistency (fun x : Fin (k + 1) → F => B (s.point x)))
    (hd' : 2 * k * d0 + 3 ≤ Fintype.card F) (hd1 : 1 ≤ 2 * k * d0)
    (prov : ∀ (a : (Fin (k + 1) → F) → F) {η : ℝ}, 0 < η → η ≤ 𝒮.consistency a →
      0 < η ^ 2 - 3 * (16 * goingUpCoverRadius K F k d0) →
      Lemma82Decoder.Lemma82OracleInput (K := K) (F := F) (k := k) (2 * k * d0)
        (16 * goingUpCoverRadius K F k d0) a η)
    (hSZ : ∀ Q : MvPolynomial (Fin (k + 1)) F, Q.totalDegree ≤ 2 * k * d0 →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧
          MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (hδ_hi : γ - mrLemma9GoingUpPreviousLoss K F k d0 < 1)
    (hmargin :
      2 * goingUpCoverRadius K F k d0 +
        Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤
        γ - mrLemma9GoingUpPreviousLoss K F k d0)
    -- **`|F|`-independent cover budget.**  A budget of the form
    -- `2 < |K|·(2kd₀/|F|)²` would force an upper bound on `|F|`
    -- relative to `|K|`.  The subfield floor `hK` together with the field
    -- regime `hFq` gives the unconditional `2 < |K|·ρ⁴`
    -- (`goingUpCoverBudget_of_cardK`) and `ρ ≤ 1` (`goingUpCoverRadius_le_one`).
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (Samp : Type) [Fintype Samp]
    (density : MvPolynomial (Fin (k + 1)) F → Samp → ℝ)
    (hcoverPairGen : ∀ (L : Finset (MvPolynomial (Fin (k + 1)) F)) {lv : ℝ}, 0 ≤ lv →
      eventProb (fun ω : 𝒮.Ω =>
          𝒮.localVal ω = B (s.point (𝒮.pt ω)) ∧ ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
        eventProb (fun smp : Samp => ∃ Q ∈ L, lv ≤ density Q smp) + lv)
    (hvarGen : ∀ Q : MvPolynomial (Fin (k + 1)) F,
      Probability.avg (fun smp : Samp =>
        (density Q smp - lowDegreeAgreementProb (K := F) (n := k + 1)
          (fun x : Fin (k + 1) → F => B (s.point x)) Q) ^ (2 : ℕ)) ≤
        1 / (Fintype.card K : ℝ)) :
    ∃ _ : PlaneOracleGoingUpLinearDatum.{_, _, u} (K := K) (F := F) s B A γ, True := by
  classical
  -- `ε₀` is bound to the `|F|`-independent cover radius `ρ`,
  -- not the Schwartz–Zippel radius `√(2kd₀/|F|)`; every downstream
  -- occurrence of the local names `ε₀`/`s51` refers to `ρ`.
  set ε₀ : ℝ := goingUpCoverRadius K F k d0 with hε
  have hε_pos : 0 < ε₀ := goingUpCoverRadius_pos K F k d0
  have hε_nn : 0 ≤ ε₀ := le_of_lt hε_pos
  have hε_le1 : ε₀ ≤ 1 := goingUpCoverRadius_le_one K F hK hFq
  set s51 : ℝ := Real.sqrt (51 * ε₀) with hs51
  have hs51_nn : 0 ≤ s51 := by rw [hs51]; exact Real.sqrt_nonneg _
  have hs51_pos : 0 < s51 := by
    rw [hs51]; exact Real.sqrt_pos.mpr (by positivity)
  have hs51_sq : s51 ^ 2 = 51 * ε₀ := by
    rw [hs51]; exact Real.sq_sqrt (by positivity)
  set δcov : ℝ := ε₀ + s51 with hδcov
  set δ : ℝ := γ - mrLemma9GoingUpPreviousLoss K F k d0 with hδ
  have hmargin' : 2 * ε₀ + s51 ≤ δ := by rw [hε, hs51, hδ]; exact hmargin
  have hδcov_lo : ε₀ < δcov := by rw [hδcov]; linarith
  have hδcov_hi : δcov < 1 := by
    rw [hδcov]; rw [hδ] at hδ_hi; linarith
  -- the list scale `δ' = (δcov − ε₀)² − 3·(16ε₀) − ε₀ = 51ε₀ − 49ε₀ = 2ε₀`
  have hδ'_eq :
      (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - ε₀) - ε₀ = 2 * ε₀ := by
    simp only [hδcov]
    have : (ε₀ + s51 - ε₀) = s51 := by ring
    rw [this]; rw [hs51_sq]; ring
  have hδ'_feas :
      2 * ε₀ ≤ (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - ε₀) - ε₀ := by
    rw [hδ'_eq]
  have hδ'_pos :
      0 < (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - ε₀) - ε₀ := by
    rw [hδ'_eq]; linarith
  -- §6.3 cover-mass primitive: `2 < |K|·ρ⁴`, from `hK` and `hFq`.
  have hcrit : 2 < (Fintype.card K : ℝ) * ε₀ ^ 4 := goingUpCoverBudget_of_cardK K F k d0
  -- τ-reconciliation `ρ + 3·s51 ≤ 2θ_{k+1}` (`goingUpCoverRadius_tau_le_two_theta`); the
  -- factor `3` is the multiplicity of the case split below.
  have htau : ε₀ + 3 * s51 ≤ 2 * mrLemma9DimensionTheta K F (k + 1) d0 := by
    have h3 := goingUpCoverRadius_tau_le_two_theta K F (k := k) (d0 := d0) hFq
    rw [← hε, ← hs51] at h3
    exact h3
  -- Passing to the Schwartz–Zippel radius `εSZ := √(2kd₀/|F|)`: the list-decoding step
  -- (`PCP.subspaceLDT_listDecoding_of_decoding`) uses the degree-only radius, independent of
  -- `K` and `ρ`.  Since `εSZ ≤ ρ = ε₀`, every `ε₀`-shaped fact above transports to the weaker
  -- `εSZ`-shaped obligation.
  set εSZ : ℝ := Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) with hεSZ
  have hεSZ_nn : 0 ≤ εSZ := by rw [hεSZ]; exact Real.sqrt_nonneg _
  have hεSZ_le_ε₀ : εSZ ≤ ε₀ := by rw [hεSZ]; exact goingUpCoverRadius_ge_eps0 K F k d0
  have hδcovMεSZ_ge_s51 : s51 ≤ δcov - εSZ := by rw [hδcov]; linarith
  have hδcovMεSZ_nn : 0 ≤ δcov - εSZ := le_trans hs51_nn hδcovMεSZ_ge_s51
  have hsq_ge : s51 ^ 2 ≤ (δcov - εSZ) ^ 2 := pow_le_pow_left₀ hs51_nn hδcovMεSZ_ge_s51 2
  -- `δ'_SZ := (δcov−εSZ)² − 48ε₀ − εSZ ≥ 51ε₀ − 48ε₀ − εSZ = 3ε₀ − εSZ ≥ 2ε₀`.
  have hδ'SZ_ge :
      (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ ≥ 2 * ε₀ := by
    show (δcov - εSZ) ^ 2 - 3 * (16 * ε₀) - εSZ ≥ 2 * ε₀
    nlinarith [hsq_ge, hs51_sq, hεSZ_le_ε₀]
  have hδcov_lo_SZ : εSZ < δcov := lt_of_le_of_lt hεSZ_le_ε₀ hδcov_lo
  have hδ'_feas_SZ :
      2 * εSZ ≤ (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ := by
    linarith [hδ'SZ_ge, hεSZ_le_ε₀]
  have hδ'_pos_SZ :
      0 < (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ := by
    linarith [hδ'SZ_ge, hε_pos]
  have hδ'SZ_pos : 0 < (fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ := hδ'_pos_SZ
  -- `4/δ'_SZ ≤ 4/(2ε₀)` (bigger denominator, same positive numerator).
  have hfrac_le : 4 / ((fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ) ≤ 4 / (2 * ε₀) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith [hε_pos]) hδ'SZ_ge
  -- `ε₀ ≤ s51` (from `s51² = 51ε₀ ≥ ε₀²` for `ε₀ ≤ 1`), used by both case budgets.
  have hε_le_s51 : ε₀ ≤ s51 := by
    have h1 : ε₀ * ε₀ ≤ 51 * ε₀ := by
      nlinarith [mul_nonneg hε_nn (sub_nonneg.mpr hε_le1), hε_pos]
    calc ε₀ = Real.sqrt (ε₀ * ε₀) := (Real.sqrt_mul_self hε_nn).symm
      _ ≤ Real.sqrt (51 * ε₀) := Real.sqrt_le_sqrt h1
      _ = s51 := hs51.symm
  -- **Case split** at `σ := s51`, `ε := s51`, multiplicity 3: the split is at
  -- `ε₀ + 2·s51 ≤ δ`, so case A transports one `s51` and the whole split
  -- costs `ε₀ + 3·s51`.  Both cases' budgets run off
  -- `goingUpLinear_coverPair_budgetB` (`< ε₀`) together with `ε₀ ≤ s51`.
  by_cases hbr : ε₀ + 2 * s51 ≤ δ
  · -- Case A: `level := δ − δcov − s51 ≥ 0`, transported mass `s51`.
    have hlevel_nonneg : 0 ≤ δ - δcov - s51 := by rw [hδcov]; linarith
    have hτ_le : γ - (mrLemma9GoingUpPreviousLoss K F k d0 +
        2 * mrLemma9DimensionTheta K F (k + 1) d0) ≤ (δ - δcov - s51) - s51 := by
      rw [hδcov]
      have hδγ : γ - mrLemma9GoingUpPreviousLoss K F k d0 = δ := hδ.symm
      linarith [htau, hδγ.le, hδγ.ge]
    have hBudget :
        (4 / ((fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ)) *
            (1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ))) <
          δ - δcov - (δ - δcov - s51) := by
      have hB := goingUpLinear_coverPair_budgetB ε₀ (Fintype.card K : ℝ)
        hε_pos hε_le1 hcrit
      rw [← hs51] at hB
      have hrhs : δ - δcov - (δ - δcov - s51) = s51 := by ring
      rw [hrhs]
      have hpos2 : (0:ℝ) ≤ 1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ)) := by positivity
      calc (4 / ((fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ)) *
              (1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ)))
          ≤ (4 / (2 * ε₀)) * (1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ))) :=
            mul_le_mul_of_nonneg_right hfrac_le hpos2
        _ < ε₀ := hB
        _ ≤ s51 := hε_le_s51
    exact exists_planeOracleGoingUpLinearDatum_of_listProvider
      (K := K) (F := F) (k := k) (m := m) (d0 := d0) s B A 𝒮 hcons hd' hd1 prov hSZ
      (δcov := δcov) hδcov_lo_SZ hδcov_hi hδ'_feas_SZ hδ'_pos_SZ
      Samp density hcoverPairGen hvarGen
      (δ - δcov - s51) s51 hlevel_nonneg hs51_pos hτ_le hBudget
  · -- Case B: `level := 0`, transported mass `δ − δcov ≥ ε₀` (from `hmargin`).
    have hbr' : δ < ε₀ + 2 * s51 := lt_of_not_ge hbr
    have hτ_le : γ - (mrLemma9GoingUpPreviousLoss K F k d0 +
        2 * mrLemma9DimensionTheta K F (k + 1) d0) ≤ (0 : ℝ) - s51 := by
      have hδγ : γ - mrLemma9GoingUpPreviousLoss K F k d0 = δ := hδ.symm
      linarith [htau, hbr', hδγ.le, hδγ.ge]
    have hBudget :
        (4 / ((fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ)) *
            (1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ))) <
          δ - δcov - 0 := by
      have hB := goingUpLinear_coverPair_budgetB ε₀ (Fintype.card K : ℝ)
        hε_pos hε_le1 hcrit
      rw [← hs51] at hB
      have hδδcov : ε₀ ≤ δ - δcov := by rw [hδcov]; linarith
      have hpos2 : (0:ℝ) ≤ 1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ)) := by positivity
      have hstep :
          (4 / ((fun g => g ^ 2 - 3 * (16 * ε₀)) (δcov - εSZ) - εSZ)) *
              (1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ)))
            ≤ (4 / (2 * ε₀)) * (1 / ((Fintype.card K : ℝ) * s51 ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_right hfrac_le hpos2
      linarith [hstep, hB, hδδcov]
    exact exists_planeOracleGoingUpLinearDatum_of_listProvider
      (K := K) (F := F) (k := k) (m := m) (d0 := d0) s B A 𝒮 hcons hd' hd1 prov hSZ
      (δcov := δcov) hδcov_lo_SZ hδcov_hi hδ'_feas_SZ hδ'_pos_SZ
      Samp density hcoverPairGen hvarGen
      0 s51 (le_refl 0) hs51_pos hτ_le hBudget

/-! ### §8.3 geometry — the going-up hyperplane-vs-point system

Via `exists_planeOracleGoingUpLinearDatum_of_geometry`, the §8.3 step reduces to geometric
data: a going-up `SubspaceLDTSystem F (k+1)`, its fixed-oracle consistency identity, its
Schwartz–Zippel bound, a per-oracle Lemma 8.2 provider, and the §6.2 transport.  The first
three are constructed below; the Lemma 8.2 provider and the transport follow. -/

omit [Fintype Fˣ] in
/--
**The going-up hyperplane-vs-point subspace-LDT system**.

Sample space: `Σ h, (Fin k → F)` — a represented hyperplane `h` of `F^(k+1)`
together with an intrinsic point `x` of `h`.  The sampled ambient point is
`pt ⟨h,x⟩ = h.point x ∈ Fin (k+1) → F`; the local value is the hyperplane
oracle's answer `eval x (localPolynomial h)`; and `subExplains Q ⟨h,x⟩` is "the
affine restriction `Q|_h` of the ambient candidate `Q` equals the local
polynomial of `h`".  The soundness field is the restriction identity
`eval (h.point x) Q = eval x (Q|_h)` (`eval_aeval_flatParamPoly`). -/
noncomputable def goingUpHyperplaneSystem
    {k : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    PCP.SubspaceLDTSystem F (k + 1) where
  Ω := Σ _i : PlowDimRepresentedHyperplaneIndex K F k, (Fin k → F)
  ωNonempty := ⟨⟨Classical.arbitrary _, fun _ => 0⟩⟩
  pt := fun ω =>
    (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1).point ω.2
  localVal := fun ω => MvPolynomial.eval ω.2 (localPolynomial ω.1)
  subExplains := fun Q ω =>
    MvPolynomial.aeval
      (flatParamPoly (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1)) Q
      = localPolynomial ω.1
  subExplains_pt := by
    intro Q ω hexpl
    show MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1).point ω.2) Q
      = MvPolynomial.eval ω.2 (localPolynomial ω.1)
    rw [← eval_aeval_flatParamPoly, hexpl]

omit [Fintype Fˣ] in
/--
**§8.1 consistency identity.**  The going-up system's
fixed-oracle consistency for the ambient point word `B ∘ s.point` equals the
§8 restricted-hyperplane local-agreement average
`mrLemma9Section8LocalAgreementAvg`.  Proof: the constant-fiber Fubini step
(`avg_sigma_eq_avg_fiber_avg_of_fiber_card_const`, each hyperplane's intrinsic
point space `Fin k → F` has the same cardinality), the relative-point identity
`s.point (h.point x) = (s.relative h).point x` (`relative_point`), and the
definitional unfolding of `pointAgreement = lowDegreeAgreementProb`. -/
theorem goingUpHyperplaneSystem_consistency_eq
    {k m d0 : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).consistency
        (fun x : Fin (k + 1) → F => B (s.point x)) =
      mrLemma9Section8LocalAgreementAvg
        (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
          (K := K) (F := F) (d0 := d0) hk s B A) localPolynomial := by
  classical
  rw [SubspaceLDTSystem.consistency]
  show eventProb (fun ω : Σ _i : PlowDimRepresentedHyperplaneIndex K F k, (Fin k → F) =>
      MvPolynomial.eval ω.2 (localPolynomial ω.1)
        = B (s.point
            ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1).point ω.2))) = _
  rw [eventProb, avg_sigma_eq_avg_fiber_avg_of_fiber_card_const (Fintype.card (Fin k → F))
    (fun _ => rfl)]
  unfold mrLemma9Section8LocalAgreementAvg
  let := (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
    (K := K) (F := F) (d0 := d0) hk s B A).hyperplaneFintype
  apply congrArg Probability.avg
  funext i
  show eventProb (fun x : Fin k → F =>
      MvPolynomial.eval x (localPolynomial i)
        = B (s.point
            ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x))) = _
  show _ = lowDegreeAgreementProb
      (fun x : Fin k → F => B ((s.relative (plowDimRepresentedHyperplaneOfIndex i)).point x))
      (localPolynomial i)
  unfold lowDegreeAgreementProb
  apply congrArg eventProb
  funext x
  simp only [SubfieldAffineFlat.relative_point]
  exact propext eq_comm

omit [Fintype Fˣ] in
/--
**Per-hyperplane Schwartz–Zippel.**  For one hyperplane `h`,
a degree-`≤ 2kd₀` ambient candidate `Q` whose restriction `Q|_h` differs from the
local polynomial of `h` agrees with it at a uniform point of `h` with probability
`≤ 2kd₀/|F|`.  Proof: the bad event equals the root event of the nonzero
degree-`≤ 2kd₀` difference of `Q|_h` and `localPolynomial h`, bounded by the
difference Schwartz–Zippel `agreement_eventProb_le_of_ne`; the restriction degree
bound is `aeval_totalDegree_le` with `flatParamPoly_totalDegree_le`. -/
theorem goingUpHyperplaneSystem_fiber_hSZ
    {k d0 : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (Q : MvPolynomial (Fin (k + 1)) F) (hQ : Q.totalDegree ≤ 2 * k * d0)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    eventProb (fun x : Fin k → F =>
        ¬ (MvPolynomial.aeval
            (flatParamPoly (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)) Q
            = localPolynomial i) ∧
          MvPolynomial.eval
            ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x) Q
            = MvPolynomial.eval x (localPolynomial i)) ≤
      ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set g := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i with hg
  set R := MvPolynomial.aeval (flatParamPoly g) Q with hR
  by_cases hexpl : R = localPolynomial i
  · have hempty :
        (fun x : Fin k → F =>
          ¬ (R = localPolynomial i) ∧
            MvPolynomial.eval (g.point x) Q = MvPolynomial.eval x (localPolynomial i)) =
        fun _ : Fin k → F => False := by
      funext x; simp [hexpl]
    rw [hempty]
    have : eventProb (fun _ : Fin k → F => False) = 0 := by simp [eventProb, Probability.avg]
    rw [this]; positivity
  · have hev :
        (fun x : Fin k → F =>
          ¬ (R = localPolynomial i) ∧
            MvPolynomial.eval (g.point x) Q = MvPolynomial.eval x (localPolynomial i)) =
        fun x : Fin k → F =>
          MvPolynomial.eval x R = MvPolynomial.eval x (localPolynomial i) := by
      funext x
      apply propext
      constructor
      · rintro ⟨_, h2⟩; rw [hR, eval_aeval_flatParamPoly] at *; exact h2
      · intro h2; refine ⟨hexpl, ?_⟩; rw [eval_aeval_flatParamPoly] at h2; exact h2
    rw [hev]
    have hRdeg : R.totalDegree ≤ 2 * k * d0 := by
      rw [hR]; exact (aeval_totalDegree_le _ (flatParamPoly_totalDegree_le g) Q).trans hQ
    have hLdeg : (localPolynomial i).totalDegree ≤ 2 * k * d0 := by
      calc (localPolynomial i).totalDegree ≤ k * d0 := hdeg i
        _ ≤ 2 * k * d0 := by nlinarith [Nat.zero_le (k * d0)]
    exact agreement_eventProb_le_of_ne (localPolynomial i) R hLdeg hRdeg hexpl

omit [Fintype Fˣ] in
/--
**System Schwartz–Zippel bound.**  Lifts the per-hyperplane
bound `goingUpHyperplaneSystem_fiber_hSZ` to the full sigma sample space via the
constant-fiber Fubini split and `avg_le_of_forall_le`.  This is the `hSZ`
hypothesis of `exists_planeOracleGoingUpLinearDatum_of_geometry`. -/
theorem goingUpHyperplaneSystem_hSZ
    {k d0 : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (Q : MvPolynomial (Fin (k + 1)) F) (hQ : Q.totalDegree ≤ 2 * k * d0) :
    eventProb (fun ω : (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).Ω =>
      ¬ (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).subExplains Q ω ∧
        MvPolynomial.eval
          ((goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).pt ω) Q =
          (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).localVal ω) ≤
      ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  show eventProb (fun ω : Σ _i : PlowDimRepresentedHyperplaneIndex K F k, (Fin k → F) =>
      ¬ (MvPolynomial.aeval (flatParamPoly
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1)) Q
          = localPolynomial ω.1) ∧
        MvPolynomial.eval
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1).point ω.2) Q
          = MvPolynomial.eval ω.2 (localPolynomial ω.1)) ≤ _
  rw [eventProb, avg_sigma_eq_avg_fiber_avg_of_fiber_card_const (Fintype.card (Fin k → F))
    (fun _ => rfl)]
  apply avg_le_of_forall_le
  intro i
  exact goingUpHyperplaneSystem_fiber_hSZ localPolynomial hdeg Q hQ i

/-- **Represented-hyperplane agreement density** (the linear-side Lemma 6.3
sampler density): the fraction of intrinsic points
of the represented hyperplane `h` at which the ambient candidate `Q` agrees
with the point oracle `B`.  This is the per-sample density of the paper's
`S^k_{k-1}` ensemble, whose Cor 5.6 variance bound is
`cor56_representedHyperplane_agreement_variance`. -/
def representedHyperplaneAgreementDensity {k : ℕ}
    (B : (Fin (k + 1) → F) → F) (Q : MvPolynomial (Fin (k + 1)) F)
    (h : PlowDimRepresentedHyperplaneIndex K F k) : ℝ :=
  eventProb (fun x : Fin k → F =>
    MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x) Q
      = B ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x))

open Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller
omit [Fintype Fˣ] in
open scoped Classical in
/-- **§4 nonzero flag-marginalization for lines within represented hyperplanes.**
Sampling a uniform represented hyperplane `h`, a uniform nonzero internal subfield direction
`y : Fin k → K` (`y ≠ 0`) and a uniform chart base `x : Fin k → F`, the projected ambient line
`(flatInternalLineDir (RepHyp h) y, (RepHyp h).point x)` marginalizes to the uniform
sampler over the *nonzero* ambient subfield lines
`{u : Fin (k+1) → K // u ≠ 0} × (Fin (k+1) → F)`: for every real test function `g`,

  `Probability.avg_{((y≠0, h), x)} g (flatInternalLineDir (RepHyp h) y, (RepHyp h).point x)
     = Probability.avg_{(u≠0, p)} g (u, p)`.

This is the input of the §5.4/5.5 variance assembler
`flatAgreementDensity_variance_le_of_nonzeroMarginalization`
(`PCP.MRLowDegree.Sampling.InternalLineDecomposition`).  It restricts to `y ≠ 0`,
so the lifted direction `flatInternalLineDir (RepHyp h) y` is a nonzero
ambient `K`-direction (the hyperplane's directions are a frame, so the lift is
injective in `y`).  Including `y = 0` would be false: it maps `y = 0 ↦ u = 0` for every
flat, so the pushforward could not be the uniform ambient measure.

Geometrically this is the §4 "counting in several manners" flag count restricted to
the nonzero direction stratum: every nonzero ambient `(K-direction, point)` pair lies
on a *constant* number of `(represented hyperplane, nonzero internal-coords, chart-base)`
flags.  The count factors as
  (#hyperplanes `h` whose carrier contains `p` and whose direction span contains `u`)
    × (#nonzero internal `y` with `flatInternalLineDir (RepHyp h) y = u`)
    × (#bases `x` with `(RepHyp h).point x = p`),
each a constant by the Prop 4.4 super-flat count
(`SubfieldAffineFlat.exists_superflatCount_const`) plus chart injectivity; the
constant-fiber Fubini recount itself is `avg_preimage_eq_avg_of_fiber_card_const`.

The general constant-fiber recount
`PCP.MRLowDegree.flatInternalLine_nonzeroMarginalizes` (instantiated at the
represented-hyperplane ensemble) assembles the count.  The only ensemble-specific
input is the §4 super-flat count restricted to `1`-flats
(`SubfieldAffineFlat.exists_superflatCount_const` at `k := 1`, reindexed along
`plowDimRepresentedHyperplaneEquivIndex`), which is constant in `(u, p)`. -/
theorem representedHyperplane_internalLine_nonzeroMarginalizes {k : ℕ} (hk : 1 ≤ k)
    (g : ((Fin (k + 1) → K) × (Fin (k + 1) → F)) → ℝ) :
    Probability.avg (fun s : ({y : Fin k → K // y ≠ 0} ×
        PlowDimRepresentedHyperplaneIndex K F k) × (Fin k → F) =>
      g (flatInternalLineDir (K := K) (F := F)
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s.1.2) s.1.1.1,
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s.1.2).point s.2)) =
      Probability.avg (fun up : {u : Fin (k + 1) → K // u ≠ 0} × (Fin (k + 1) → F) =>
        g (up.1.1, up.2)) := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  have hKcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hyne : Nonempty {y : Fin k → K // y ≠ 0} := by
    rw [← Fintype.card_pos_iff, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h1 : 2 ≤ Fintype.card (Fin k → K) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      calc 2 ≤ Fintype.card K ^ 1 := by simpa using hKcard
        _ ≤ Fintype.card K ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  obtain ⟨T, hT⟩ :=
    SubfieldAffineFlat.exists_superflatCount_const (K := K) (F := F) 1 k (k + 1)
      (by omega) (by omega)
  -- the §4 super-flat count restricted to `1`-flats is constant in `(u, p)`.
  have hcover : ∀ (u : Fin (k + 1) → K) (hu : u ≠ 0) (p : Fin (k + 1) → F),
      Fintype.card {c : PlowDimRepresentedHyperplaneIndex K F k //
        (lineFlat (K := K) (F := F) u hu p).carrier ⊆
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) c).carrier} = T := by
    intro u hu p
    let := SubfieldAffineFlat.superflatsFintype (K := K) (F := F) (k := 1) (k' := k)
      (m := k + 1) (lineFlat (K := K) (F := F) u hu p)
    rw [← hT (lineFlat (K := K) (F := F) u hu p)]
    refine Fintype.card_congr ?_
    exact (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k)).symm.subtypeEquiv
      (fun i => by rfl)
  exact flatInternalLine_nonzeroMarginalizes (K := K) (F := F) (k' := k) (n := k + 1)
    (Flat := PlowDimRepresentedHyperplaneIndex K F k)
    (flatOf := fun i => plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
    T hcover g

omit [Fintype Fˣ] in
/-- **Corollary 5.6 at `S^k_{k-1}`.**  The represented-hyperplane ensemble
samples the agreement set of `Q` and `B` well: the per-hyperplane agreement
density deviates from the global agreement `lowDegreeAgreementProb B Q` with
variance at most `1/|K|` (paper `1/|H|`).  Degree-free, list-independent —
exactly the paper's Corollary 5.6 invoked for the `s ∈ S^k_{k-1}` distribution.

Proof: the §5.4/5.5 variance assembler
`flatAgreementDensity_variance_le_of_nonzeroMarginalization`
(`PCP.MRLowDegree.Sampling.InternalLineDecomposition`), instantiated at
`Flat := PlowDimRepresentedHyperplaneIndex K F k`,
`flatOf := plowDimRepresentedHyperplaneOfIndex` (a `SubfieldAffineFlat K F k (k+1)`).
Its ingredients are the Jensen reduction
(`subspace_density_variance_le_line_density_variance`), the `y = 0` self-reference
mixture and the `1/|K|` nonzero-line variance
(`agreementHittingRate_nonzero_global_variance_le`); the only ensemble-specific
input is the §4 nonzero flag-marginalization
`representedHyperplane_internalLine_nonzeroMarginalizes`.  The assembler's
per-flat `eventProb` density is definitionally
`representedHyperplaneAgreementDensity`. -/
theorem cor56_representedHyperplane_agreement_variance {k : ℕ} (hk : 2 ≤ k)
    (B : (Fin (k + 1) → F) → F) (Q : MvPolynomial (Fin (k + 1)) F) :
    Probability.avg (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
      (representedHyperplaneAgreementDensity (K := K) (F := F) B Q h
        - lowDegreeAgreementProb (K := F) (n := k + 1) B Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  have hKcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcardgt : 1 < Fintype.card (Fin k → K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : 2 ≤ Fintype.card K ^ k :=
      le_trans (by norm_num) (le_trans (Nat.pow_le_pow_left hKcard 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  have hcardgtn : 1 < Fintype.card (Fin (k + 1) → K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : 2 ≤ Fintype.card K ^ (k + 1) :=
      le_trans (by norm_num) (le_trans (Nat.pow_le_pow_left hKcard 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  exact flatAgreementDensity_variance_le_of_nonzeroMarginalization
    (K := K) (F := F) (k' := k) (n := k + 1)
    (Flat := PlowDimRepresentedHyperplaneIndex K F k)
    (flatOf := fun h => plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h)
    B Q hcardgt hcardgtn
    (representedHyperplane_internalLine_nonzeroMarginalizes (K := K) (F := F) (k := k) (by omega))

omit [Fintype Fˣ] in
/-- **§6.2 conditional-density transport for the going-up hyperplane-vs-point
system.**  The consistent-and-explained mass of the going-up system is covered by the
represented-hyperplane threshold event plus the level: apply the generic
product transport `coverPair_transport_of_product` along
`Σ h, (Fin k → F) ≃ HypIdx × (Fin k → F)`; the witness candidate comes from the
base-only explanation event via the system's own restriction identity
(`subExplains_pt`).  No marginal map, no heaviness input. -/
theorem goingUpSystem_coverPair_transport {k : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F)
    (L : Finset (MvPolynomial (Fin (k + 1)) F)) {level : ℝ} (hlevel : 0 ≤ level) :
    eventProb (fun ω : (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).Ω =>
        (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).localVal ω =
            a0 ((goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).pt ω) ∧
          ∃ Q ∈ L,
            (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).subExplains Q ω) ≤
      eventProb (fun h : PlowDimRepresentedHyperplaneIndex K F k =>
        ∃ Q ∈ L, level ≤
          representedHyperplaneAgreementDensity (K := K) (F := F) a0 Q h) + level := by
  classical
  -- the system event over `Σ h, (Fin k → F)`, transported to the product.
  have hswap :
      eventProb (fun ω : (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).Ω =>
          (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).localVal ω =
              a0 ((goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).pt ω) ∧
            ∃ Q ∈ L,
              (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).subExplains Q ω) =
      eventProb (fun p : PlowDimRepresentedHyperplaneIndex K F k × (Fin k → F) =>
          (MvPolynomial.eval p.2 (localPolynomial p.1) =
              a0 ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) p.1).point p.2)) ∧
            ∃ Q ∈ L, MvPolynomial.aeval
                (flatParamPoly (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) p.1)) Q
              = localPolynomial p.1) :=
    eventProb_equiv (Equiv.sigmaEquivProd _ _) _ _ (fun _ => Iff.rfl)
  rw [hswap]
  exact coverPair_transport_of_product
    (Base := PlowDimRepresentedHyperplaneIndex K F k) (Fib := Fin k → F)
    (Good := L)
    (agree := fun Q h x =>
      MvPolynomial.eval
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x) Q
        = a0 ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x))
    (E := fun h => ∃ Q ∈ L, MvPolynomial.aeval
        (flatParamPoly (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h)) Q
      = localPolynomial h)
    (X := fun h x => MvPolynomial.eval x (localPolynomial h) =
      a0 ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x))
    hlevel
    (by
      intro h hE
      obtain ⟨Q, hQL, hQexp⟩ := hE
      refine ⟨Q, hQL, fun x hX => ?_⟩
      have hpt : MvPolynomial.eval
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) h).point x) Q
          = MvPolynomial.eval x (localPolynomial h) := by
        rw [← eval_aeval_flatParamPoly, hQexp]
      exact hpt.trans hX)

omit [DecidableEq F] [Fintype Fˣ] in
/--
**Concrete eq.(5) pair sample space is inhabited.**

The §8.1 pair-incidence type `PlowDimLemma81PairIncidence K F k` (the `S_a`
pairs-of-hyperplanes-intersecting-on-a-codim-2-carrier fibration, the
eq.(5) sample space of the paper) is `Nonempty` for `2 ≤ k`.

This re-derives the positivity half of `PlowDimLemma81SaConstantCount` *inline*
from its `1 ≤ k` constituents (`plowDimFixedCoreSection8CodimTwoCarrier_nonempty`,
`plowDimLemma81SuperHyperplaneCarrier_two_le`, `plowDimLemma81Sa_card_eq`). -/
theorem plowDimLemma81PairIncidence_nonempty {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (PlowDimLemma81PairIncidence K F k) := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨a0⟩ :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  have hcard_pos :
      0 < Fintype.card (plowDimLemma81Sa (K := K) (F := F) (k := k) a0) := by
    rw [plowDimLemma81Sa_card_eq (K := K) (F := F) (k := k) hk1 a0]
    have hN_two :
        2 ≤ Fintype.card
          (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a0) :=
      plowDimLemma81SuperHyperplaneCarrier_two_le (K := K) (F := F) (k := k) hk1 a0
    have hN_pos :
        0 < Fintype.card
          (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a0) := by omega
    have hN_sub_pos :
        0 < Fintype.card
          (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a0) - 1 := by omega
    exact Nat.mul_pos hN_pos hN_sub_pos
  obtain ⟨pair⟩ :=
    (Fintype.card_pos_iff.mp hcard_pos :
      Nonempty (plowDimLemma81Sa (K := K) (F := F) (k := k) a0))
  exact ⟨⟨a0, pair⟩⟩

/-- **Point-carrying eq.(5) pair sample space**.

Augments `PlowDimLemma81PairIncidence K F k` (the `S_a` pairs-of-hyperplanes-
intersecting-on-a-codim-2-carrier fibration, which carries the pair `(s₁,s₂)`
but no point) with the intrinsic point coordinate `Fin (k-1) → F` of the
codim-2 carrier `a`, so the eq.(5) events `X`/`C`/`E` (which involve `x ∈ a`)
can be stated.  `x ∈ a` is parameterized by the carrier representative's
`(k-1)`-dim chart.  `Fintype` (instance) and `Nonempty` for `2 ≤ k`
(`goingUpEq5Pair_nonempty`). -/
abbrev GoingUpEq5Pair (K F : Type*) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] (k : ℕ) : Type _ :=
  Σ _pair : PlowDimLemma81PairIncidence K F k, (Fin (k - 1) → F)

/-- The intrinsic ambient point `x ∈ a` of an eq.(5) pair:
the carrier representative's `(k-1)`-chart parameterization at the pair's local
point coordinate `p.2`.  Lands in `Fin (k+1) → F`, the ambient point space the
point oracle `a` and the hyperplane oracles are evaluated on. -/
def pairAmbientPoint {k : ℕ} (p : GoingUpEq5Pair K F k) : (Fin (k + 1) → F) :=
  (PlowDimFixedCoreSection8CodimTwoCarrier.representative
    (K := K) (F := F) (k := k) p.1.1).point p.2

/-- The first hyperplane carrier `s₁` of an eq.(5) pair. -/
def pairLeftVertex {k : ℕ} (p : GoingUpEq5Pair K F k) :
    PlowDimFixedCoreSection8CarrierVertex K F k := p.1.2.1.1

/-- The second hyperplane carrier `s₂` of an eq.(5) pair. -/
def pairRightVertex {k : ℕ} (p : GoingUpEq5Pair K F k) :
    PlowDimFixedCoreSection8CarrierVertex K F k := p.1.2.1.2

omit [DecidableEq F] [Fintype Fˣ] in
/-- `GoingUpEq5Pair` is nonempty for `2 ≤ k`: the codim-2 incidence space is
nonempty (`plowDimLemma81PairIncidence_nonempty`) and the point chart
`Fin (k-1) → F` is a nonempty function space. -/
theorem goingUpEq5Pair_nonempty {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (GoingUpEq5Pair K F k) := by
  have := plowDimLemma81PairIncidence_nonempty (K := K) (F := F) hk
  exact ⟨⟨Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

-- ============================================================================
-- §8.1/§8.2 eq.(5) events X / C / E  +  Lemma 8.1 second-moment convexity core
-- Part (A): the oracle value at a point, then the events X/C/E.  Part (B): the
-- carrier-independent Lemma 8.1 second-moment / convexity core.
-- ============================================================================

omit [DecidableEq F] [Fintype Fˣ] in
/-- The intrinsic ambient point `x` of an eq.(5) pair lies in the codim-2
carrier `a`.  `pairAmbientPoint p = a.representative.point p.2`,
and `a.representative.carrier = a.1`. -/
theorem pairAmbientPoint_mem_flat {k : ℕ} (p : GoingUpEq5Pair K F k) :
    pairAmbientPoint (K := K) (F := F) p ∈ (p.1.1).1 := by
  classical
  rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
    (K := K) (F := F) (k := k) p.1.1]
  exact (p.1.1).representative.point_mem_carrier p.2

omit [DecidableEq F] [Fintype Fˣ] in
/-- `x = pairAmbientPoint p` lies on the left hyperplane carrier `s₁`: it lies in
`a = s₁ ∩ s₂` (the `plowDimLemma81Sa` incidence datum `p.1.2.2.2`). -/
theorem pairAmbientPoint_mem_left {k : ℕ} (p : GoingUpEq5Pair K F k) :
    pairAmbientPoint (K := K) (F := F) p ∈ (pairLeftVertex (K := K) (F := F) p).1 := by
  have hx := pairAmbientPoint_mem_flat (K := K) (F := F) p
  have hinter : (p.1.2.1.1).1 ∩ (p.1.2.1.2).1 = (p.1.1).1 := p.1.2.2.2
  rw [← hinter] at hx; exact hx.1

omit [DecidableEq F] [Fintype Fˣ] in
/-- `x = pairAmbientPoint p` lies on the right hyperplane carrier `s₂`. -/
theorem pairAmbientPoint_mem_right {k : ℕ} (p : GoingUpEq5Pair K F k) :
    pairAmbientPoint (K := K) (F := F) p ∈ (pairRightVertex (K := K) (F := F) p).1 := by
  have hx := pairAmbientPoint_mem_flat (K := K) (F := F) p
  have hinter : (p.1.2.1.1).1 ∩ (p.1.2.1.2).1 = (p.1.1).1 := p.1.2.2.2
  rw [← hinter] at hx; exact hx.2

/-- **Hyperplane oracle value `A(s)(x)` at an ambient point**.
For a carrier vertex `V` and `x ∈ V.1`, invert the section-relative chart of `V`'s
represented hyperplane (`coordinateEquivCarrier.symm`, built into
`plowDimFixedCoreSection8LocalValue`) and evaluate that hyperplane's local
polynomial.  This is the paper's `A(s)(x)`. -/
def vertexOracleValue {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (x : ManifoldAmbient F (k + 1)) (hx : x ∈ V.1) : F :=
  plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) x
    (by rw [PlowDimFixedCoreSection8CarrierVertex.carrier_representative
        (K := K) (F := F) (k := k) V]; exact hx)

/-- `(Q ≡ A)(V)`: ambient candidate `Q` explains carrier vertex `V`, i.e. the affine
restriction `Q|_V` (`aeval (flatParamPoly …) Q`) equals the local polynomial of `V` —
matching the going-up system's `subExplains`. -/
def vertexExplains {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k) : Prop :=
  MvPolynomial.aeval
      (flatParamPoly (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))) Q
    = localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)

omit [DecidableEq F] [Fintype Fˣ] in
/-- **An explaining candidate evaluates to the oracle value at every
carrier point** ("if `Ã(a)` is not null then `Qᵢ`
agrees with `A(s_j)` on `a`").  If `vertexExplains localPolynomial Q V` then
for every ambient point `x ∈ V.1`, `eval x Q = vertexOracleValue … V x hx`:
write `x = hyp.point w` in the representative chart, push `Q` through the
affine restriction (`eval_aeval_flatParamPoly`), use the polynomial identity
`hexp`, and invert the chart (`plowDimFixedCoreSection8LocalValue_point`). -/
theorem vertexExplains_eval_eq {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (x : ManifoldAmbient F (k + 1)) (hx : x ∈ V.1)
    (hexp : vertexExplains (K := K) (F := F) localPolynomial Q V) :
    MvPolynomial.eval x Q =
      vertexOracleValue (K := K) (F := F) localPolynomial V x hx := by
  classical
  set i := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V
    with hi
  have hx' : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier := by
    rw [hi, PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) V]
    exact hx
  obtain ⟨w, hw⟩ :=
    ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).mem_carrier_iff x).mp hx'
  -- evaluate both sides at the chart point `x = hyp.point w`.
  have hQside : MvPolynomial.eval x Q = MvPolynomial.eval w (localPolynomial i) := by
    rw [← hw, ← eval_aeval_flatParamPoly]
    have hexp' : MvPolynomial.aeval
        (flatParamPoly (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i)) Q
        = localPolynomial i := hexp
    rw [hexp']
  have hOside : vertexOracleValue (K := K) (F := F) localPolynomial V x hx =
      MvPolynomial.eval w (localPolynomial i) := by
    show plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial i x _
      = MvPolynomial.eval w (localPolynomial i)
    subst hw
    exact plowDimFixedCoreSection8LocalValue_point (K := K) (F := F) (k := k)
      localPolynomial i w
  rw [hQside, hOside]

/-- **Codim-2 carrier agreement density** (the quadratic-side Lemma 6.3 sampler
density): the fraction of intrinsic points of the
codimension-two carrier `c` (in its representative `(k−1)`-chart) at which the
ambient candidate `Q` agrees with the point oracle `B`.  This is the
per-sample density of the paper's `a ∈ S^k_{k-2}` ensemble, whose Cor 5.6
variance bound is `cor56_codimTwoCarrier_agreement_variance`. -/
def codimTwoCarrierAgreementDensity {k : ℕ}
    (B : (Fin (k + 1) → F) → F) (Q : MvPolynomial (Fin (k + 1)) F)
    (c : PlowDimFixedCoreSection8CodimTwoCarrier K F k) : ℝ :=
  eventProb (fun w : Fin (k - 1) → F =>
    MvPolynomial.eval ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) c).point w) Q
      = B ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
        (K := K) (F := F) (k := k) c).point w))

open Codes.ReedMuller
omit [Fintype Fˣ] in
open scoped Classical in
/-- **§4 nonzero flag-marginalization for lines within codim-2 carriers.**  Sampling a
uniform codim-2 carrier `c`, a uniform nonzero internal subfield direction
`y : Fin (k-1) → K` (`y ≠ 0`) and a uniform chart base `x : Fin (k-1) → F`, the projected
ambient line `(flatInternalLineDir (rep c) y, (rep c).point x)` marginalizes to the uniform
sampler over the *nonzero* ambient subfield lines
`{u : Fin (k+1) → K // u ≠ 0} × (Fin (k+1) → F)`: for every real test function `g`,

  `Probability.avg_{((y≠0, c), x)} g (flatInternalLineDir (rep c) y, (rep c).point x)
     = Probability.avg_{(u≠0, p)} g (u, p)`.

This is the input of the §5.4/5.5 variance assembler
`flatAgreementDensity_variance_le_of_nonzeroMarginalization`
(`PCP.MRLowDegree.Sampling.InternalLineDecomposition`).  Same §4 "counting in
several manners" flag count as the represented-hyperplane case, one codimension
lower (the carrier representative is a `(k-1)`-flat in `F^{k+1}`), restricted to the
nonzero direction stratum: for `y ≠ 0` the lift `flatInternalLineDir (rep c) y` is a
nonzero ambient `K`-direction (the carrier's directions are a frame), so there is no
`u = 0` over-weighting; the analogous statement including `y = 0` is false, since it maps
`y = 0 ↦ u = 0` for every flat.

The count factors as
  (#carriers `c` through `p` whose direction `K`-submodule realizes `u`)
    × (#nonzero internal `y` with `flatInternalLineDir (rep c) y = u`)
    × (#bases `x` with `(rep c).point x = p`),
each constant by the Prop 4.4 super-flat count
(`SubfieldAffineFlat.exists_superflatCount_const`), the constant frame multiplicity
(`exists_frameMultiplicity_const`) and chart injectivity; the constant-fiber Fubini
recount is `avg_preimage_eq_avg_of_fiber_card_const`.

The general constant-fiber recount
`PCP.MRLowDegree.flatInternalLine_nonzeroMarginalizes` (instantiated at the codim-2 carrier
ensemble, `flatOf := representative`) assembles the count.  The ensemble-specific
input is the *carrier-level* Prop 4.4 count: the number of codim-2 carriers through the
line is constant, supplied by
`SubfieldAffineFlat.carrierSuperflats_card_uniform_of_direction_finrank_eq`
(all lines have `K`-direction dimension `1`).  No frame-multiplicity count is needed, since
`carrierSuperflats` already counts carriers, not frames. -/
theorem codimTwoCarrier_internalLine_nonzeroMarginalizes {k : ℕ} (hk : 2 ≤ k)
    (g : ((Fin (k + 1) → K) × (Fin (k + 1) → F)) → ℝ) :
    Probability.avg (fun s : ({y : Fin (k - 1) → K // y ≠ 0} ×
        PlowDimFixedCoreSection8CodimTwoCarrier K F k) × (Fin (k - 1) → F) =>
      g (flatInternalLineDir (K := K) (F := F)
            (PlowDimFixedCoreSection8CodimTwoCarrier.representative
              (K := K) (F := F) (k := k) s.1.2) s.1.1.1,
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
              (K := K) (F := F) (k := k) s.1.2).point s.2)) =
      Probability.avg (fun up : {u : Fin (k + 1) → K // u ≠ 0} × (Fin (k + 1) → F) =>
        g (up.1.1, up.2)) := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  have hKcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hyne : Nonempty {y : Fin (k - 1) → K // y ≠ 0} := by
    rw [← Fintype.card_pos_iff, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h1 : 2 ≤ Fintype.card (Fin (k - 1) → K) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      calc 2 ≤ Fintype.card K ^ 1 := by simpa using hKcard
        _ ≤ Fintype.card K ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- carrier-level Prop 4.4: the count of codim-2 carriers through the line is constant.
  -- equivalence: `{a // line ⊆ (rep a).carrier}` ≃ carrier-superflats of the line at dim `k-1`.
  have hbridge : ∀ (u : Fin (k + 1) → K) (hu : u ≠ 0) (p : Fin (k + 1) → F),
      Fintype.card {a : PlowDimFixedCoreSection8CodimTwoCarrier K F k //
        (lineFlat (K := K) (F := F) u hu p).carrier ⊆
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).carrier} =
      Fintype.card (SubfieldAffineFlat.carrierSuperflats (K := K) (F := F)
        (lineFlat (K := K) (F := F) u hu p) (k - 1)) := by
    intro u hu p
    refine Fintype.card_congr ?_
    refine Equiv.ofBijective (fun a => ⟨a.1.1, ?_⟩) ?_
    · obtain ⟨b, hb⟩ := a.1.2
      have hline : (lineFlat (K := K) (F := F) u hu p).carrier ⊆ a.1.1 := by
        have h2 := a.2
        rwa [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative] at h2
      exact ⟨b, hb, hline⟩
    · constructor
      · rintro ⟨⟨S1, hS1⟩, hsub1⟩ ⟨⟨S2, hS2⟩, hsub2⟩ heq
        simp only [Subtype.mk.injEq] at heq ⊢
        exact heq
      · rintro ⟨S, t, htc, hline⟩
        refine ⟨⟨⟨S, ⟨t, htc⟩⟩, ?_⟩, rfl⟩
        rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative]
        exact hline
  -- the carrier-superflat count is constant in `(u, p)` (all lines have `K`-direction
  -- dimension `1`), so set `N` to the value at a reference nonzero direction.
  have href : ((Pi.single (0 : Fin (k + 1)) (1 : K) : Fin (k + 1) → K)) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  set N := Fintype.card (SubfieldAffineFlat.carrierSuperflats (K := K) (F := F)
    (lineFlat (K := K) (F := F) ((Pi.single (0 : Fin (k + 1)) (1 : K) : Fin (k + 1) → K)) href 0) (k - 1)) with hN
  have hcover : ∀ (u : Fin (k + 1) → K) (hu : u ≠ 0) (p : Fin (k + 1) → F),
      Fintype.card {a : PlowDimFixedCoreSection8CodimTwoCarrier K F k //
        (lineFlat (K := K) (F := F) u hu p).carrier ⊆
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a).carrier} = N := by
    intro u hu p
    rw [hbridge u hu p, hN]
    exact SubfieldAffineFlat.carrierSuperflats_card_uniform_of_direction_finrank_eq
      (K := K) (F := F) (k' := k - 1)
      (lineFlat (K := K) (F := F) u hu p)
      (lineFlat (K := K) (F := F) ((Pi.single (0 : Fin (k + 1)) (1 : K) : Fin (k + 1) → K)) href 0)
      (by rw [(lineFlat (K := K) (F := F) u hu p).directionSubmodule_finrank,
        (lineFlat (K := K) (F := F) ((Pi.single (0 : Fin (k + 1)) (1 : K) : Fin (k + 1) → K)) href
          0).directionSubmodule_finrank])
  exact flatInternalLine_nonzeroMarginalizes (K := K) (F := F) (k' := k - 1) (n := k + 1)
    (Flat := PlowDimFixedCoreSection8CodimTwoCarrier K F k)
    (flatOf := fun a => PlowDimFixedCoreSection8CodimTwoCarrier.representative
      (K := K) (F := F) (k := k) a)
    N hcover g

omit [Fintype Fˣ] in
/-- **Corollary 5.6 at `S^k_{k-2}`.**  The codimension-two carrier ensemble
samples the agreement set of `Q` and `B` well: the per-carrier agreement
density deviates from the global agreement `lowDegreeAgreementProb B Q` with
variance at most `1/|K|` (paper `1/|H|`).  Degree-free, list-independent —
exactly the paper's Corollary 5.6 invoked for the `a ∈ S^k_{k-2}` distribution.

Proof: the §5.4/5.5 variance assembler
`flatAgreementDensity_variance_le_of_nonzeroMarginalization` (Jensen reduction +
flat-internal-line decomposition + the `y = 0` self-reference mixture + the
`1/|K|` nonzero-line variance `agreementHittingRate_nonzero_global_variance_le`)
instantiated at the codim-2 ensemble, with the nonzero marginalization
`codimTwoCarrier_internalLine_nonzeroMarginalizes`.  It supplies the variance field used
by the going-up provider. -/
theorem cor56_codimTwoCarrier_agreement_variance {k : ℕ} (hk : 2 ≤ k)
    (B : (Fin (k + 1) → F) → F) (Q : MvPolynomial (Fin (k + 1)) F) :
    Probability.avg (fun c : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
      (codimTwoCarrierAgreementDensity (K := K) (F := F) B Q c
        - lowDegreeAgreementProb (K := F) (n := k + 1) B Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  have hKcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcardgt : 1 < Fintype.card (Fin (k - 1) → K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : 2 ≤ Fintype.card K ^ (k - 1) :=
      le_trans (by norm_num) (le_trans (Nat.pow_le_pow_left hKcard 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  have hcardgtn : 1 < Fintype.card (Fin (k + 1) → K) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h1 : 2 ≤ Fintype.card K ^ (k + 1) :=
      le_trans (by norm_num) (le_trans (Nat.pow_le_pow_left hKcard 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  exact flatAgreementDensity_variance_le_of_nonzeroMarginalization
    (K := K) (F := F) (k' := k - 1) (n := k + 1)
    (Flat := PlowDimFixedCoreSection8CodimTwoCarrier K F k)
    (fun c : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
      PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) c)
    B Q hcardgt hcardgtn
    (codimTwoCarrier_internalLine_nonzeroMarginalizes (K := K) (F := F) (k := k) hk)

/-- **Event X**: `A(s₁)(x) = A(x) = A(s₂)(x)`.  Both
hyperplane oracles (`vertexOracleValue` at `pairLeftVertex`/`pairRightVertex`)
agree with the going-up point oracle `a` at the intrinsic point
`x = pairAmbientPoint p`. -/
def eq5PointAgree {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : (Fin (k + 1) → F) → F) (p : GoingUpEq5Pair K F k) : Prop :=
  vertexOracleValue (K := K) (F := F) localPolynomial (pairLeftVertex (K := K) (F := F) p)
      (pairAmbientPoint (K := K) (F := F) p) (pairAmbientPoint_mem_left (K := K) (F := F) p)
    = a (pairAmbientPoint (K := K) (F := F) p) ∧
  a (pairAmbientPoint (K := K) (F := F) p)
    = vertexOracleValue (K := K) (F := F) localPolynomial (pairRightVertex (K := K) (F := F) p)
      (pairAmbientPoint (K := K) (F := F) p) (pairAmbientPoint_mem_right (K := K) (F := F) p)

/-- **Event C**: `(s₁,s₂) ∈ E_A`.  The two hyperplane
vertices form an off-diagonal edge of the §7.4 consistency graph
`plowDimFixedCoreSection8OffDiagonalRelation` (the `E_A`, via the
represented-index representatives). -/
def eq5ConsistentPair {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (p : GoingUpEq5Pair K F k) : Prop :=
  plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
      (pairLeftVertex (K := K) (F := F) p))
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
      (pairRightVertex (K := K) (F := F) p))

/-- **Event E**: `∃ i, (Qᵢ ≡ A)(s₁) ∧ (Qᵢ ≡ A)(s₂)`.
Some good candidate `Qlist i` (`i ∈ Good`) explains both hyperplane vertices via
`vertexExplains`. -/
def eq5ExplainedPair {k : ℕ} {ιList : Type}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Qlist : ιList → MvPolynomial (Fin (k + 1)) F) (Good : Finset ιList)
    (p : GoingUpEq5Pair K F k) : Prop :=
  ∃ i ∈ Good,
    vertexExplains (K := K) (F := F) localPolynomial (Qlist i) (pairLeftVertex (K := K) (F := F) p) ∧
    vertexExplains (K := K) (F := F) localPolynomial (Qlist i) (pairRightVertex (K := K) (F := F) p)

/-- **Lemma 8.1 product identity**:
`(E_s f)² = E_{s₁,s₂} f s₁·f s₂` (square of an average = average of the product
over an independent pair). -/
theorem avg_sq_eq_avg_prod {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) :
    (Probability.avg f) ^ 2 = Probability.avg (fun p : S × S => f p.1 * f p.2) := by
  classical
  rw [Probability.avg, Probability.avg, Fintype.sum_prod_type]
  have hcard : (Fintype.card (S × S) : ℝ) = (Fintype.card S : ℝ) * (Fintype.card S : ℝ) := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [hcard]
  have hsum : (∑ x : S, ∑ y : S, f x * f y) = (∑ x : S, f x) * (∑ y : S, f y) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  rw [hsum]
  have hcS : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  field_simp

/-- Pairs with distinct coordinates: `∑` over the off-diagonal subtype
equals `∑` over the off-diagonal filter. -/
theorem sum_subtype_ne_eq_sum_filter {S : Type*} [Fintype S] [DecidableEq S] (g : S × S → ℝ) :
    (∑ p : {q : S × S // q.1 ≠ q.2}, g p.1)
      = ∑ q ∈ Finset.univ.filter (fun q : S × S => q.1 ≠ q.2), g q := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun q : S × S => q.1 ≠ q.2)) g]
  apply Finset.sum_nbij' (fun p => ⟨p.1, by have := p.2; simpa using this⟩)
    (fun p => ⟨p.1, by have := p.2; simpa using (Finset.mem_filter.mp this).2⟩)
  · intro x _; simp
  · intro x _; simp
  · intro x _; rfl
  · intro x _; rfl
  · intro x _; rfl

/-- Arithmetic core of the diagonal correction: with
`0 ≤ T`, `Dg ≤ n`, `1 ≤ n`, either `(T+Dg)/n² − 1/n ≤ T/(n²−n)` or the degenerate
`n²−n=0` (`n=1`). -/
theorem lemma81_diag_arith {n T Dg : ℝ} (hn1 : 1 ≤ n) (hT : 0 ≤ T) (hDg : Dg ≤ n) :
    (T + Dg) / (n * n) - 1 / n ≤ T / (n * n - n) ∨ n * n - n = 0 := by
  have hn : 0 < n := by linarith
  have hnn : 0 ≤ n * n - n := by nlinarith
  rcases eq_or_lt_of_le hnn with hz | hpos
  · right; linarith
  · left
    rw [div_sub_div _ _ (by positivity) (ne_of_gt hn), div_le_div_iff₀ (by positivity) hpos]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ n - Dg) hnn) hn.le, hT,
      mul_nonneg hT (mul_nonneg hn.le hn.le)]

/-- **Diagonal correction** ("`Pr[s₁=s₂ | s₁,s₂⊃a] ≤ 1/|H|`"):
for `0 ≤ f ≤ 1`, the full pair average minus the diagonal probability `1/|S|` is
dominated by the off-diagonal (distinct-pair) average. -/
theorem avg_offDiag_prod_ge {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : S → ℝ) (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1) :
    Probability.avg (fun p : S × S => f p.1 * f p.2) - (1 / (Fintype.card S : ℝ))
    ≤ Probability.avg (fun p : {q : S × S // q.1 ≠ q.2} => f p.1.1 * f p.1.2) := by
  classical
  set N : ℕ := Fintype.card S with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNpos
  have hNR0 : (0:ℝ) < (N:ℝ) := by linarith
  set Dfs : Finset (S × S) := Finset.univ.filter (fun q => q.1 ≠ q.2) with hD
  have hdiagcard : (Finset.univ.filter (fun q : S × S => q.1 = q.2)).card = N := by
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp [Finset.sum_ite_eq]; rw [hN]
  have hDcard : Dfs.card = N * N - N := by
    have htot : (Finset.univ : Finset (S × S)).card = N * N := by
      rw [Finset.card_univ, Fintype.card_prod]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (S × S))) (p := fun q => q.1 = q.2)
    rw [htot, hdiagcard] at hsplit
    have heq : (Finset.univ.filter (fun q : S × S => ¬ q.1 = q.2)).card = Dfs.card := rfl
    rw [heq] at hsplit; omega
  set T : ℝ := ∑ q ∈ Dfs, f q.1 * f q.2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun q _ => mul_nonneg (hf0 _) (hf0 _))
  set Dg : ℝ := ∑ q ∈ Finset.univ.filter (fun q : S × S => q.1 = q.2), f q.1 * f q.2 with hDg
  have hDg_le : Dg ≤ (N:ℝ) := by
    rw [hDg]
    calc (∑ q ∈ Finset.univ.filter (fun q : S × S => q.1 = q.2), f q.1 * f q.2)
      ≤ ∑ _q ∈ Finset.univ.filter (fun q : S × S => q.1 = q.2), (1:ℝ) := by
          apply Finset.sum_le_sum
          intro q _
          calc
            f q.1 * f q.2 ≤ 1 * f q.2 :=
              mul_le_mul_of_nonneg_right (hf1 q.1) (hf0 q.2)
            _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hf1 q.2) zero_le_one
            _ = 1 := by ring
      _ = (N:ℝ) := by rw [Finset.sum_const, hdiagcard]; simp
  have htotsum : (∑ q : S × S, f q.1 * f q.2) = T + Dg := by
    rw [hT, hDg, hD, add_comm,
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : S × S => q.1 = q.2)]
  have hLHS : Probability.avg (fun p : S × S => f p.1 * f p.2) = (T + Dg) / ((N:ℝ) * (N:ℝ)) := by
    rw [Probability.avg, htotsum, Fintype.card_prod]; push_cast; ring
  have hRHScard : Fintype.card {q : S × S // q.1 ≠ q.2} = N * N - N := by
    rw [Fintype.card_subtype]; exact hDcard
  have hcast : ((N * N - N : ℕ) : ℝ) = (N:ℝ) * (N:ℝ) - (N:ℝ) := by
    have hle : N ≤ N * N := Nat.le_mul_of_pos_left N hNpos
    push_cast [Nat.cast_sub hle]; ring
  have hRHS : Probability.avg (fun p : {q : S × S // q.1 ≠ q.2} => f p.1.1 * f p.1.2)
      = T / ((N:ℝ) * (N:ℝ) - (N:ℝ)) := by
    rw [Probability.avg, hRHScard, hcast]; congr 1
    rw [hT]; exact sum_subtype_ne_eq_sum_filter (fun q => f q.1 * f q.2)
  rw [hLHS, hRHS]
  rcases lemma81_diag_arith hNR hT0 hDg_le with h | hz
  · exact h
  · rw [hz, div_zero]
    have hN_eq1 : N = 1 := by
      have : (N:ℝ) = 1 := by nlinarith
      exact_mod_cast this
    have hTval : T = 0 := by
      rw [hT]
      have hempty : Dfs = ∅ := by rw [← Finset.card_eq_zero, hDcard, hN_eq1]
      rw [hempty]; simp
    rw [hTval, hN_eq1]; push_cast; nlinarith [hDg_le, hN_eq1]

/-- **Lemma 8.1 second-moment / convexity core**.
For a per-super-hyperplane indicator `f : S → ℝ` (the
`f_s = E_{x∈a} 1[A(s)(x)=A(x)]`) with `0 ≤ f ≤ 1`: the squared average
(consistency `η²`) minus the diagonal `1/|S|` is dominated by the off-diagonal
pair average `E_{s₁≠s₂⊃a}[I_{s₁} I_{s₂}]`.  Composition of `avg_sq_eq_avg_prod`
and `avg_offDiag_prod_ge`. -/
theorem lemma81_secondMoment {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : S → ℝ) (hf0 : ∀ s, 0 ≤ f s) (hf1 : ∀ s, f s ≤ 1) :
    (Probability.avg f) ^ 2 - (1 / (Fintype.card S : ℝ))
      ≤ Probability.avg (fun p : {q : S × S // q.1 ≠ q.2} => f p.1.1 * f p.1.2) := by
  rw [avg_sq_eq_avg_prod f]; exact avg_offDiag_prod_ge f hf0 hf1

/-- **§6.3 Chebyshev budget from the field regime**.

With the concentration scale fixed maximally at `ε = 2ε₀` (so `level = η²−ε₀`),
the geometry record's `hbudget`
`(4/ε₀)·(1/(|K|·(2ε₀)²)) < η²−2ε₀` follows from
* `hfeas : 0 < η²−3ε₀` (which forces `η²−2ε₀ > ε₀ > 0`), and
* the cover regime `hcrit : 2 < |K|·ε₀⁴`.
LHS `= 1/(|K|·ε₀³) < ε₀ < η²−2ε₀`, the first `<` being exactly `1 < |K|·ε₀⁴`. -/
lemma goingUpEq5_hbudget_of_coverBudget
    (ε₀ cK η : ℝ) (hε_pos : 0 < ε₀) (hfeas : 0 < η ^ 2 - 3 * ε₀)
    (hcrit : 2 < cK * ε₀ ^ 4) :
    (4 / ε₀) * (1 / (cK * (2 * ε₀) ^ (2 : ℕ))) < η ^ 2 - 2 * ε₀ := by
  have hcK : 0 < cK := by nlinarith [pow_pos hε_pos 4]
  have hRHS : ε₀ < η ^ 2 - 2 * ε₀ := by linarith
  have hε3 : 0 < cK * ε₀ ^ (3:ℕ) := by positivity
  have hLHS_eq : (4 / ε₀) * (1 / (cK * (2 * ε₀) ^ (2 : ℕ))) = 1 / (cK * ε₀ ^ (3:ℕ)) := by
    field_simp; ring
  rw [hLHS_eq]
  have h1 : 1 / (cK * ε₀ ^ (3:ℕ)) < ε₀ := by
    rw [div_lt_iff₀ hε3]; nlinarith [hcrit, hε_pos]
  linarith

/-- **§6.3 Chebyshev budget at the paper datum scale `Δ = 16·ε₀`**.  With the
concentration scale fixed maximally at `ε = 2Δ = 32ε₀` (so `level = η²−Δ`), the geometry
record's `hbudget` `(4/Δ)·(1/(c·(2Δ)²)) < η²−2Δ` follows from
* `hfeas : 0 < η²−3Δ = η²−48ε₀` (which forces `η²−2Δ > Δ = 16ε₀ > 0`), and
* the cover regime `hcrit : 2 < c·ε₀⁴`.
LHS `= 1/(4096·c·ε₀³) < ε₀/4096 < 16ε₀ < η²−32ε₀`, the first `<` being
`1 < c·ε₀⁴` (131072× headroom overall). -/
lemma goingUpEq5_hbudget_of_coverBudget16
    (ε₀ c η : ℝ) (hε_pos : 0 < ε₀)
    (hfeas : 0 < η ^ 2 - 3 * (16 * ε₀)) (hcrit : 2 < c * ε₀ ^ 4) :
    (4 / (16 * ε₀)) * (1 / (c * (2 * (16 * ε₀)) ^ (2 : ℕ))) < η ^ 2 - 2 * (16 * ε₀) := by
  have hc : 0 < c := by nlinarith [pow_pos hε_pos 4]
  have hε3 : 0 < c * ε₀ ^ (3 : ℕ) := by positivity
  have hLHS_eq : (4 / (16 * ε₀)) * (1 / (c * (2 * (16 * ε₀)) ^ (2 : ℕ)))
      = (1 / 4096) * (1 / (c * ε₀ ^ (3 : ℕ))) := by
    field_simp; ring
  rw [hLHS_eq]
  have h1 : 1 / (c * ε₀ ^ (3 : ℕ)) < ε₀ := by
    rw [div_lt_iff₀ hε3]; nlinarith [hcrit, hε_pos]
  have h2 : (1 / 4096 : ℝ) * (1 / (c * ε₀ ^ (3 : ℕ))) < ε₀ := by
    have hpos : 0 < 1 / (c * ε₀ ^ (3 : ℕ)) := by positivity
    nlinarith [h1, hpos]
  -- RHS = (η² − 48ε₀) + 16ε₀ > 16ε₀ ≥ ε₀ > LHS.
  nlinarith [hfeas, hε_pos, h2]

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- `ε₀ = √(2kd₀/|F|) > 0`, derived from the cover regime `hcoverBudget` alone
(if the radicand were `0` then `hcoverBudget` would read `2 < 0`). -/
lemma goingUpEq5_eps_pos_of_coverBudget {k d0 : ℕ}
    (hcoverBudget : 2 < (Fintype.card K : ℝ) *
      (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ)) :
    0 < Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
  rw [Real.sqrt_pos]
  by_contra h
  push Not at h
  have hr_nn : (0:ℝ) ≤ ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by positivity
  have hr0 : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) = 0 := le_antisymm h hr_nn
  rw [hr0] at hcoverBudget; simp at hcoverBudget
  linarith

-- ============================================================================
-- §8.1 Lemma 8.1 finite-Fubini recount — the `hX` field of `Lemma82Provider.GoingUpEq5Geometry`.
-- The top-level `goingUpEq5_hX_of_residuals` proves `Pr[X] ≥ η² − 1/|K|`
-- (paper `1/|H|` with `|H| = |K|`) by using the
-- convexity core `lemma81_secondMoment`, reducing `hX` to the §4
-- uniformity transpose `htranspose` and the diagonal-correction
-- count `hdiag` (proved as `goingUpEq5_hdiag_field_le`).
-- ============================================================================

/-- Finite uniform-average monotonicity. -/
theorem hxAvgLeAvg {A : Type*} [Fintype A] (f g : A → ℝ) (h : ∀ a, f a ≤ g a) :
    Probability.avg f ≤ Probability.avg g := by
  classical
  unfold Probability.avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

/-- A pointwise upper bound bounds the uniform average. -/
theorem hxAvgLeConst {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ c) : Probability.avg f ≤ c :=
  le_trans (hxAvgLeAvg f (fun _ => c) h) (le_of_eq (avg_const_eq c))

/-- Reindex a uniform average along an equivalence. -/
theorem hxAvgEquivReindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (g : B → ℝ) :
    Probability.avg (fun a : A => g (e a)) = Probability.avg g := by
  classical
  unfold Probability.avg; rw [Fintype.card_congr e, ← Equiv.sum_comp e g]

/-- Nested uniform averages over independent finite types commute (Fubini swap). -/
theorem hxAvgAvgComm {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (g : A → B → ℝ) :
    Probability.avg (fun a : A => Probability.avg (fun b : B => g a b))
      = Probability.avg (fun b : B => Probability.avg (fun a : A => g a b)) := by
  classical
  unfold Probability.avg
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div,
    mul_comm (Fintype.card A : ℝ) (Fintype.card B : ℝ), Finset.sum_comm]

/-- Product uniform average splits into nested uniform averages. -/
theorem hxAvgProdEqAvgAvg {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (g : A × B → ℝ) :
    Probability.avg g = Probability.avg (fun a : A => Probability.avg (fun b : B => g (a, b))) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, ← Finset.sum_div, div_div, Nat.cast_mul,
    mul_comm (Fintype.card A : ℝ) (Fintype.card B : ℝ)]

/-- Nested Jensen: `(E_a E_b g)² ≤ E_a E_b g²` (convexity, outer+inner). -/
theorem hxSqNestedAvgLe {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (g : A → B → ℝ) :
    (Probability.avg (fun a => Probability.avg (fun b => g a b)))^2
      ≤ Probability.avg (fun a => Probability.avg (fun b => (g a b)^2)) :=
  le_trans (PCP.MRLowDegree.avg_sq_le_avg_square _)
    (hxAvgLeAvg _ _ (fun a => PCP.MRLowDegree.avg_sq_le_avg_square (fun b => g a b)))

/-- The per-`(a,x)` hyperplane-agreement indicator `I_{s,a,x} = 1[A(s)(x)=A(x)]`:
for a hyperplane carrier `V ⊇ a`, `1` iff `vertexOracleValue V` at the
intrinsic point `a.representative.point x` equals the going-up point oracle `a0`. -/
def hxJvertex {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) (x : Fin (k-1) → F)
    (V : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ :=
  if vertexOracleValue (K := K) (F := F) localPolynomial V.1
        ((PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x)
        (V.2 (by
          rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative (K := K) (F := F) (k := k) a]
          exact (a.representative).point_mem_carrier x))
      = a0 ((PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x)
  then 1 else 0

omit [Fintype Fˣ] in
theorem hxJvertex_nonneg {k : ℕ} (la) (a0) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) (x) (V) :
    0 ≤ hxJvertex (K := K) (F := F) (k := k) la a0 a x V := by unfold hxJvertex; split <;> norm_num
omit [Fintype Fˣ] in
theorem hxJvertex_le_one {k : ℕ} (la) (a0) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) (x) (V) :
    hxJvertex (K := K) (F := F) (k := k) la a0 a x V ≤ 1 := by unfold hxJvertex; split <;> norm_num

omit [DecidableEq F] [Fintype Fˣ] in
/-- The intrinsic point of `a` lies on the left carrier `s₁` of any `(s₁,s₂)∈S_a`. -/
theorem hxSaSubL {k : ℕ} (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k)
    (pair : plowDimLemma81Sa (K := K) (F := F) (k := k) a) : a.1 ⊆ pair.1.1.1 := fun y hy => by
  have h : y ∈ pair.1.1.1 ∩ pair.1.2.1 := by rw [pair.2.2]; exact hy
  exact h.1
omit [DecidableEq F] [Fintype Fˣ] in
/-- The intrinsic point of `a` lies on the right carrier `s₂` of any `(s₁,s₂)∈S_a`. -/
theorem hxSaSubR {k : ℕ} (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k)
    (pair : plowDimLemma81Sa (K := K) (F := F) (k := k) a) : a.1 ⊆ pair.1.2.1 := fun y hy => by
  have h : y ∈ pair.1.1.1 ∩ pair.1.2.1 := by rw [pair.2.2]; exact hy
  exact h.2

omit [Fintype Fˣ] in
open scoped Classical in
/-- **Event-X = product of fiber indicators**.  For `(s₁,s₂)∈S_a`
and `x∈a`, `eq5PointAgree` of the eq.(5) pair `⟨⟨a,pair⟩,x⟩` equals the product
`I_{s₁}·I_{s₂}` (both `vertexOracleValue` agree with `a0`). -/
theorem hxJvertex_prod_eq_indicator {k : ℕ}
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F) (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k)
    (pair : plowDimLemma81Sa (K := K) (F := F) (k := k) a) (x : Fin (k - 1) → F)
    (hL : a.1 ⊆ pair.1.1.1) (hR : a.1 ⊆ pair.1.2.1) :
    hxJvertex (K := K) (F := F) la a0 a x ⟨pair.1.1, hL⟩ * hxJvertex (K := K) (F := F) la a0 a x ⟨pair.1.2, hR⟩
      = (if eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, pair⟩, x⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0) := by
  classical
  have hkey : eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, pair⟩, x⟩ : GoingUpEq5Pair K F k)
      ↔ (vertexOracleValue (K := K) (F := F) la (⟨pair.1.1, hL⟩ : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a).1
            ((PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x)
            ((⟨pair.1.1, hL⟩ : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a).2 (by
              rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative (K := K) (F := F) (k := k) a]
              exact (a.representative).point_mem_carrier x))
          = a0 ((PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x))
        ∧ (vertexOracleValue (K := K) (F := F) la (⟨pair.1.2, hR⟩ : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a).1
            ((PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x)
            ((⟨pair.1.2, hR⟩ : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a).2 (by
              rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative (K := K) (F := F) (k := k) a]
              exact (a.representative).point_mem_carrier x))
          = a0 ((PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).point x)) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  unfold hxJvertex
  split_ifs with hc1 hc2 <;> simp_all

omit [Fintype Fˣ] in
open scoped Classical in
/-- **Per-`x` off-diagonal recount**: the uniform `S_a`-average of the
eq.(5) X-indicator equals the uniform off-diagonal-pair average of `I_{s₁}·I_{s₂}`,
via the `plowDimLemma81Sa ≃ {distinct hyperplane pairs}` equivalence. -/
theorem hxPerXIndicatorEq {k : ℕ} (hk1 : 1 ≤ k)
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) (x : Fin (k - 1) → F) :
    Probability.avg (fun pair : plowDimLemma81Sa (K := K) (F := F) (k := k) a =>
        (if eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, pair⟩, x⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0))
      = Probability.avg (fun pair : {qq : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ×
            plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a // qq.1 ≠ qq.2} =>
          hxJvertex (K := K) (F := F) la a0 a x pair.1.1 * hxJvertex (K := K) (F := F) la a0 a x pair.1.2) := by
  classical
  let eqv := (plowDimLemma81SaEquivDistinctSuperHyperplanePairs (K := K) (F := F) (k := k) hk1 a).trans
              (PlowDimLemma81DistinctSuperHyperplanePairs.equivSubtype (K := K) (F := F) (k := k) a)
  rw [← hxAvgEquivReindex eqv (fun pair => hxJvertex (K := K) (F := F) la a0 a x pair.1.1 * hxJvertex (K := K) (F := F) la a0 a x pair.1.2)]
  unfold Probability.avg
  congr 1
  apply Finset.sum_congr rfl
  intro pair _
  have hL := hxSaSubL (K := K) (F := F) a pair
  have hR := hxSaSubR (K := K) (F := F) a pair
  have e11 : (eqv pair).1.1 = (⟨pair.1.1, hL⟩ : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
    apply Subtype.ext; rfl
  have e12 : (eqv pair).1.2 = (⟨pair.1.2, hR⟩ : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
    apply Subtype.ext; rfl
  rw [e11, e12, hxJvertex_prod_eq_indicator la a0 a pair x hL hR]

omit [Fintype Fˣ] in
/-- **Per-flat second moment**, an application of the convexity core
`lemma81_secondMoment`.  For each codim-2 flat `a`,
`E_x[(E_V I)² − 1/|S_a^vtx|] ≤ E_x E_{(V₁,V₂) distinct}[I_{V₁} I_{V₂}]`. -/
theorem hxPerFlatSecondMoment {k : ℕ} (hk : 2 ≤ k)
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Probability.avg (fun x : Fin (k-1) → F =>
        (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2
          - 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ))
      ≤ Probability.avg (fun x : Fin (k-1) → F =>
          Probability.avg (fun pair : {q : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ×
              plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a // q.1 ≠ q.2} =>
            hxJvertex (K := K) (F := F) la a0 a x pair.1.1 * hxJvertex (K := K) (F := F) la a0 a x pair.1.2)) := by
  classical
  have : Nonempty (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
    rw [← Fintype.card_pos_iff]
    have := plowDimLemma81SuperHyperplaneCarrier_two_le (K := K) (F := F) (k := k) (by omega) a
    omega
  apply hxAvgLeAvg
  intro x
  exact lemma81_secondMoment (fun V => hxJvertex (K := K) (F := F) la a0 a x V)
    (fun V => hxJvertex_nonneg la a0 a x V) (fun V => hxJvertex_le_one la a0 a x V)

open Probability
omit [DecidableEq F] [Fintype Fˣ] in
open scoped Classical in
/-- **Uniform total = per-flat uniform** ("choose uniformly `a`, then
`(s₁,s₂)∈S_a`, then `x∈a`"): under the constant `|S_a|` count `count`, the uniform
`eventProb` over `GoingUpEq5Pair` equals `E_a E_{(pair,x)} indicator`. -/
theorem hxEq5EventProbEqAvgPerFlat {k : ℕ}
    (count : PlowDimLemma81SaConstantCount K F k)
    (E : GoingUpEq5Pair K F k → Prop) :
    eventProb E
      = Probability.avg (fun a : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
          Probability.avg (fun q : plowDimLemma81Sa (K := K) (F := F) (k := k) a × (Fin (k-1) → F) =>
            (if E (⟨⟨a, q.1⟩, q.2⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0))) := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) := count.flatNonempty
  have hSaNE : ∀ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k, Nonempty (plowDimLemma81Sa (K := K) (F := F) (k := k) a) := by
    intro a; rw [← Fintype.card_pos_iff, count.card_eq a]; exact count.fiberCard_pos
  let β : PlowDimFixedCoreSection8CodimTwoCarrier K F k → Type _ :=
    fun a => plowDimLemma81Sa (K := K) (F := F) (k := k) a × (Fin (k-1) → F)
  have : ∀ a, Nonempty (β a) := fun a => ⟨⟨Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩
  let e : GoingUpEq5Pair K F k ≃ Σ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k, β a :=
    { toFun := fun p => ⟨p.1.1, (p.1.2, p.2)⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun p => rfl, right_inv := fun p => rfl }
  set N : ℕ := count.fiberCard * Fintype.card (Fin (k-1) → F) with hN
  have hcard : ∀ a, Fintype.card (β a) = N := by
    intro a; rw [hN]; show Fintype.card (plowDimLemma81Sa (K := K) (F := F) (k := k) a × _) = _
    rw [Fintype.card_prod, count.card_eq a]
  show Probability.avg (fun ω : GoingUpEq5Pair K F k => if E ω then (1:ℝ) else 0) = _
  have hre := hxAvgEquivReindex e (fun w : Σ a, β a => if E (e.symm w) then (1:ℝ) else 0)
  simp only [Equiv.symm_apply_apply] at hre
  rw [hre, PCP.MRLowDegree.avg_sigma_eq_avg_fiber_avg_of_fiber_card_const N hcard]; rfl

omit [Fintype Fˣ] in
open scoped Classical in
/-- **Per-flat inner recount**: assembles `hxAvgProdEqAvgAvg` (split
`S_a × x`), `hxAvgAvgComm` (swap to `x`-outer), and `hxPerXIndicatorEq`. -/
theorem hxInnerIndicatorEq {k : ℕ}
    (count : PlowDimLemma81SaConstantCount K F k) (hk : 2 ≤ k)
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    Probability.avg (fun q : plowDimLemma81Sa (K := K) (F := F) (k := k) a × (Fin (k-1) → F) =>
        (if eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, q.1⟩, q.2⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0))
      = Probability.avg (fun x : Fin (k-1) → F =>
          Probability.avg (fun pair : {qq : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ×
              plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a // qq.1 ≠ qq.2} =>
            hxJvertex (K := K) (F := F) la a0 a x pair.1.1 * hxJvertex (K := K) (F := F) la a0 a x pair.1.2)) := by
  classical
  have : Nonempty (plowDimLemma81Sa (K := K) (F := F) (k := k) a) := by
    rw [← Fintype.card_pos_iff, count.card_eq a]; exact count.fiberCard_pos
  rw [hxAvgProdEqAvgAvg (fun q : plowDimLemma81Sa (K := K) (F := F) (k := k) a × (Fin (k-1) → F) =>
        (if eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, q.1⟩, q.2⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0))]
  rw [hxAvgAvgComm (fun pair (x : Fin (k-1)→F) =>
        (if eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, pair⟩, x⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0))]
  apply congrArg Probability.avg; funext x
  exact hxPerXIndicatorEq (by omega) la a0 a x

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Local value = carrier-vertex oracle value at the chart point**.
Under `sameCarrierConsistent la` (`hsame`), the local-polynomial evaluation
`eval x (la i)` equals the `vertexOracleValue` of the carrier vertex `ofIndex i`
at the ambient chart point `(hyp_i).point x`.  This is the deterministic
ingredient that lets the consistency indicator be rewritten in the
carrier-vertex / super-hyperplane form used by `hxJvertex`.

Proof: `vertexOracleValue la (ofIndex i) p` is by definition
`plowDimFixedCoreSection8LocalValue la (rep (ofIndex i)) p`; since `rep (ofIndex i)`
carries the same ambient hyperplane carrier as `i`, `hsame` gives
`plowDimFixedCoreSection8Consistent la i (rep (ofIndex i))`, so the local values at
`p` coincide; finally `plowDimFixedCoreSection8LocalValue_point` collapses the
`i`-side back to `eval x (la i)`. -/
theorem eval_eq_vertexOracleValue_ofIndex {k : ℕ}
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent la)
    (i : PlowDimRepresentedHyperplaneIndex K F k) (x : Fin k → F) :
    MvPolynomial.eval x (la i)
      = vertexOracleValue (K := K) (F := F) la
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i)
          ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x)
          ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_mem_carrier x) := by
  classical
  set V := PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i with hV
  set j := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V with hj
  -- the chosen representative `j` of `ofIndex i` carries the same carrier as `i`.
  have hcarrier :
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier =
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier := by
    have hcr := PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) V
    rw [← hj] at hcr
    rw [hcr, hV]
    rfl
  set p := (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i).point x with hp
  have hpi : p ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier :=
    (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).point_mem_carrier x
  have hpj : p ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
    rw [hcarrier]; exact hpi
  -- `vertexOracleValue la V p _ = localValue la j p _`.
  have hvov : vertexOracleValue (K := K) (F := F) la V p hpi
      = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) la j p hpj := rfl
  -- `hsame` consistency: local values at `p` for `i` and `j` agree.
  have hcons : plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) la i j :=
    hsame i j hcarrier.symm
  have hval : plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) la i p hpi
      = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) la j p hpj :=
    hcons p hpi hpj
  -- the `i`-side local value at the chart point collapses to `eval x (la i)`.
  have hpoint : plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) la i p hpi
      = MvPolynomial.eval x (la i) :=
    plowDimFixedCoreSection8LocalValue_point (K := K) (F := F) (k := k) la i x
  rw [hvov, ← hval, hpoint]

open Probability
open scoped Classical in
omit [Fintype Fˣ] in
/-- **§4 single-incidence flag transpose** (Prop 4.3/4.4).
The hyperplane-chart-point presentation average
— choosing a represented hyperplane `i` and an internal chart point `x : Fin k → F`
and reading off the carrier-vertex agreement indicator at the ambient point
`(hyp_i).point x` — equals the codim-2 carrier *flag* average — choosing a codim-2
carrier `a`, an internal point `x' : Fin (k-1) → F`, and a super-hyperplane `V ⊇ a`,
and reading off `hxJvertex`.

This is the measure-preserving §4 incidence count: every ambient
(carrier-vertex, chart-point) flag of the represented-hyperplane ensemble
`S^k_{k-1}` lies on a constant number of (codim-2 carrier `a`, internal point,
super-hyperplane `V ⊇ a`) flags, exactly as `exists_superflatCount_const`
(`PCP.MRLowDegree.Section4.SuperFlatCount`) provides the constant super-flat
count and `flat_uniform` / `avg_sigma_eq_avg_fiber_avg_of_fiber_card_const`
provide the Fubini bracketing.  It is the codim-2 refinement of the
hyperplane-projection uniformity
`uniformAvg_plowDimRepresentedHyperplanePointProjection_eq`.

The constant super-flat count (`exists_superflatCount_const`) together with the
internal-point and chart-base fiber counts gives the required
measure-preserving flag bijection.  The agreement indicator is aligned on both
sides by `eval_eq_vertexOracleValue_ofIndex`, so this theorem is the
counting transpose used in the Lemma 8.1 recount. -/
theorem carrierVertexChartAvg_eq_carrierFlagAvg {k : ℕ}
    (hk : 2 ≤ k)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F) :
    eventProb (fun s : Σ _i : PlowDimRepresentedHyperplaneIndex K F k, (Fin k → F) =>
        vertexOracleValue (K := K) (F := F) la
              (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s.1)
              ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s.1).point s.2)
              ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s.1).point_mem_carrier s.2)
            = a0 ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s.1).point s.2))
      = Probability.avg (fun a : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
          Probability.avg (fun x : Fin (k-1) → F =>
            Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))) := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  have hSHne : ∀ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
      Nonempty (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) := by
    intro a
    rw [← Fintype.card_pos_iff]
    have := plowDimLemma81SuperHyperplaneCarrier_two_le (K := K) (F := F) (k := k) (by omega) a
    omega
  -- the common carrier-vertex incidence indicator.
  set g : PCP.MRLowDegree.CVIncidence K F k → ℝ :=
    fun q => if vertexOracleValue (K := K) (F := F) la q.1 q.2.1 q.2.2 = a0 q.2.1
      then (1 : ℝ) else 0 with hg
  -- **LHS = E_q g** (the §4 hyperplane-chart marginalization).
  have hLHS : (eventProb fun s : Σ _i : PlowDimRepresentedHyperplaneIndex K F k, (Fin k → F) =>
        vertexOracleValue (K := K) (F := F) la
              (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s.1)
              ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s.1).point s.2)
              ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) s.1).point_mem_carrier s.2)
            = a0 ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s.1).point s.2))
      = Probability.avg g := by
    rw [eventProb]
    rw [← PCP.MRLowDegree.cvIncidence_hyperplaneChart_marginalizes (K := K) (F := F) (k := k) g]
    rw [← hxAvgEquivReindex
      (Equiv.sigmaEquivProd (PlowDimRepresentedHyperplaneIndex K F k) (Fin k → F))
      (fun s => g (PCP.MRLowDegree.sampleHyperplaneChart (K := K) (F := F) s))]
    apply congrArg Probability.avg
    funext ω
    simp only [hg, PCP.MRLowDegree.sampleHyperplaneChart, Equiv.sigmaEquivProd_apply,
      plowDimFixedCoreSection8Hyperplane]
    congr 1
  rw [hLHS]
  -- **RHS = E_q g**: convert the nested carrier-flag average to the flat sigma
  -- average, then apply the §4 codim-2 carrier-flag marginalization.
  symm
  -- collapse the nested `(x', V)` product back into the `CodimTwoFlagSample` sigma.
  have hRHS : Probability.avg (fun a : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
        Probability.avg (fun x : Fin (k-1) → F =>
          Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V)))
      = Probability.avg (fun s : PCP.MRLowDegree.CodimTwoFlagSample K F k =>
          g (PCP.MRLowDegree.sampleCodimTwoFlag (K := K) (F := F) s)) := by
    rw [PCP.MRLowDegree.avg_sigma_eq_avg_fiber_avg_of_fiber_card_const
      (Fintype.card (Fin (k-1) → F) *
        Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k)
          (Classical.arbitrary _)))
      (fun a => by
        rw [Fintype.card_prod]
        congr 1
        exact plowDimLemma81SuperHyperplaneCarrier_card_uniform (K := K) (F := F) (k := k) a _)
      (fun s => g (PCP.MRLowDegree.sampleCodimTwoFlag (K := K) (F := F) s))]
    apply congrArg Probability.avg
    funext a
    rw [hxAvgProdEqAvgAvg (fun q : (Fin (k-1) → F) ×
        plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a =>
      g (PCP.MRLowDegree.sampleCodimTwoFlag (K := K) (F := F) ⟨a, q⟩))]
    apply congrArg Probability.avg
    funext x
    apply congrArg Probability.avg
    funext V
    rfl
  rw [hRHS]
  exact PCP.MRLowDegree.cvIncidence_codimTwoFlag_marginalizes (K := K) (F := F) (k := k) hk g

open scoped Classical in
omit [Fintype Fˣ] in
/-- **§4 uniformity transpose (`htranspose`).** The going-up
hyperplane system's fixed-oracle consistency for a modified point oracle `a0`,
`𝒮.consistency a0 = E_{(i,x)}[eval x (la i) = a0(hyp_i.point x)]`, equals the
codimension-two carrier *flag* average

  `E_a E_{x∈a} E_{V⊇a} hxJvertex la a0 a x V`,

i.e. the same uniform incidence presented two ways: choosing a represented
hyperplane `i` together with an internal chart point is measure-equivalent to
choosing a codim-2 carrier `a`, an internal point `x∈a`, and a super-hyperplane
`V⊇a` (the §4 single-incidence flag uniformity, the
deterministic Lemma 8.1 transpose underlying eq.(5)).  Both sides carry the same
agreement indicator once `la` is carrier-consistent (`hsame`), via
`plowDimFixedCoreSection8LocalValue_point` / `vertexOracleValue` (the local value
is the oracle value at the carrier point).

The flat-internal-line flag count for the represented-hyperplane ensemble
`S^k_{k-1}` and its codim-2 refinement `S^k_{k-2}` is proved here.  The result
is used by `goingUpEq5_hX_of_residuals` in the nested-Jensen second-moment
recount. -/
theorem goingUpHyperplaneSystem_consistency_eq_carrierFlagAvg {k : ℕ}
    (hk : 2 ≤ k)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent la)
    (a0 : (Fin (k + 1) → F) → F) :
    (goingUpHyperplaneSystem (K := K) (F := F) (k := k) la).consistency a0
      = Probability.avg (fun a : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
          Probability.avg (fun x : Fin (k-1) → F =>
            Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))) := by
  classical
  -- **Step 1:** rewrite `consistency a0` into the carrier-vertex
  -- hyperplane-chart-point presentation.  The system's `localVal ω = eval ω.2 (la ω.1)`
  -- is rewritten into `vertexOracleValue la (ofIndex ω.1) (pt ω)` form by
  -- `eval_eq_vertexOracleValue_ofIndex` (using `hsame`); `consistency`/`eventProb`
  -- unfold to a `Probability.avg` over the sigma sample space `(i, x : Fin k → F)`.
  rw [SubspaceLDTSystem.consistency]
  rw [show (fun ω : (goingUpHyperplaneSystem (K := K) (F := F) (k := k) la).Ω =>
        (goingUpHyperplaneSystem (K := K) (F := F) (k := k) la).localVal ω
          = a0 ((goingUpHyperplaneSystem (K := K) (F := F) (k := k) la).pt ω))
      = (fun ω : Σ _i : PlowDimRepresentedHyperplaneIndex K F k, (Fin k → F) =>
          vertexOracleValue (K := K) (F := F) la
              (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) ω.1)
              ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1).point ω.2)
              ((plowDimFixedCoreSection8Hyperplane (K := K) (F := F) ω.1).point_mem_carrier ω.2)
            = a0 ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) ω.1).point ω.2))
      from by
        funext ω
        exact congrArg (fun v => v = a0 _)
          (eval_eq_vertexOracleValue_ofIndex (K := K) (F := F) (k := k) la hsame ω.1 ω.2)]
  -- **Step 2 (the §4 flag transpose):** the carrier-vertex hyperplane-chart
  -- average equals the codim-2 carrier-flag average.
  exact carrierVertexChartAvg_eq_carrierFlagAvg (K := K) (F := F) (k := k) hk la a0

open Probability
omit [Fintype Fˣ] in
open scoped Classical in
/-- **Lemma 8.1 finite-Fubini recount → `hX`**.  Proves the eq.(5)
record's `hX` field, `η² − 1/|K| ≤ Pr[X]` (the paper's `1/|H|` at the subfield count
`|H| = |K|`), from the convexity core `lemma81_secondMoment` and two inputs:
* `htranspose` — the §4 uniformity transpose
  (`goingUpHyperplaneSystem_consistency_eq_carrierFlagAvg`);
* `hdiag` — the diagonal correction, `|K| ≤ #{hyperplanes through a}`
  (`goingUpEq5_hdiag_field_le`). -/
theorem goingUpEq5_hX_of_residuals {k : ℕ}
    (hk : 2 ≤ k) (count : PlowDimLemma81SaConstantCount K F k)
    (la : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a0 : (Fin (k + 1) → F) → F) (η : ℝ) (hη : 0 ≤ η)
    (htranspose : η ≤ Probability.avg (fun a => Probability.avg (fun x : Fin (k-1) → F => Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))))
    (hdiag : ∀ a : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
        (Fintype.card K : ℝ) ≤ (Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ)) :
    η ^ 2 - (1 / (Fintype.card K : ℝ)) ≤ eventProb (eq5PointAgree (K := K) (F := F) la a0) := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) := count.flatNonempty
  have hKpos : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [hxEq5EventProbEqAvgPerFlat count]
  rw [show (fun a => Probability.avg (fun q : plowDimLemma81Sa (K := K) (F := F) (k := k) a × (Fin (k-1) → F) =>
        (if eq5PointAgree (K := K) (F := F) la a0 (⟨⟨a, q.1⟩, q.2⟩ : GoingUpEq5Pair K F k) then (1:ℝ) else 0)))
      = (fun a => Probability.avg (fun x : Fin (k-1) → F => Probability.avg (fun pair : {qq : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a ×
              plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a // qq.1 ≠ qq.2} =>
            hxJvertex (K := K) (F := F) la a0 a x pair.1.1 * hxJvertex (K := K) (F := F) la a0 a x pair.1.2)))
      from funext (fun a => hxInnerIndicatorEq count hk la a0 a)]
  refine le_trans ?_ (hxAvgLeAvg _ _ (fun a => hxPerFlatSecondMoment hk la a0 a))
  have hperA : ∀ a, Probability.avg (fun x : Fin (k-1) → F =>
        (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2
          - 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ))
      = Probability.avg (fun x : Fin (k-1) → F => (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2)
        - 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ) := by
    intro a
    rw [avg_sub_eq_sub_avg (fun x => (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2)
        (fun _ => 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ)),
      avg_const_eq]
  rw [show (fun a => Probability.avg (fun x : Fin (k-1) → F =>
        (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2
          - 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ)))
      = (fun a => Probability.avg (fun x : Fin (k-1) → F => (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2)
        - 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ))
      from funext hperA]
  rw [avg_sub_eq_sub_avg]
  have hJensen : η^2 ≤ Probability.avg (fun a => Probability.avg (fun x : Fin (k-1) → F => (Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V))^2)) :=
    le_trans (pow_le_pow_left₀ hη htranspose 2) (hxSqNestedAvgLe (fun a x => Probability.avg (fun V => hxJvertex (K := K) (F := F) la a0 a x V)))
  have hdiagavg : Probability.avg (fun a => 1/(Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ))
      ≤ 1/(Fintype.card K : ℝ) :=
    hxAvgLeConst _ _ (fun a => one_div_le_one_div_of_le hKpos (hdiag a))
  linarith [hJensen, hdiagavg]

-- ============================================================================
-- §8.3 going-up eq.(5) `hX`: the §4 counting lemmas behind Lemma 8.1 (the diagonal
-- count `hdiag`, via the projective-line bound, and the constant `|S_a|` count
-- provider).
-- ============================================================================

open scoped Classical in
/-- **§4 projective-line lower bound** (Prop 4.3/4.4).
For a `K`-subspace `W` of codimension two in `Kᵏ⁺¹` (finrank `k-1`), the number of
`k`-dimensional `K`-subspaces containing `W` is at least `|K|`.  Geometrically the
containing subspaces correspond to the `|K|+1` lines of the 2-dimensional quotient
`Kᵏ⁺¹/W`; the family `c ↦ W ⊔ K∙(c•x₀+x₁)` (`c ∈ K`) is an injective `|K|`-element
subfamily.  This is the cardinality anchor behind Lemma 8.1's diagonal correction
`Pr[s₁=s₂ ∣ s₁,s₂ ⊃ a] ≤ 1/|H|`.  Sharpens
`containingSubspaces_codimTwo_hyperplane_card_two_le` (which gives only `≥ 2`). -/
theorem containingSubspaces_codimTwo_card_field_le
    {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hk : 1 ≤ k) (W : Submodule K (Fin (k + 1) → K))
    (hW : Module.finrank K W = k - 1) :
    Fintype.card K ≤ Nat.card (containingSubspaces W k) := by
  classical
  have hquot₀ : Module.finrank K ((Fin (k + 1) → K) ⧸ W) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    have hamb : Module.finrank K (Fin (k + 1) → K) = k + 1 := Module.finrank_fin_fun (R := K)
    rw [hW, hamb] at hsum; omega
  set V := Fin (k + 1) → K with hVdef
  have hquot : Module.finrank K (V ⧸ W) = 2 := by simpa [V] using hquot₀
  let b : Module.Basis (Fin 2) K (V ⧸ W) := Module.finBasisOfFinrankEq K (V ⧸ W) hquot
  obtain ⟨x₀, hx₀⟩ := W.mkQ_surjective (b 0)
  obtain ⟨x₁, hx₁⟩ := W.mkQ_surjective (b 1)
  have hmkY : ∀ c : K, W.mkQ (c • x₀ + x₁) = c • b 0 + b 1 := by
    intro c; rw [map_add, map_smul, hx₀, hx₁]
  have hY_ne : ∀ c : K, W.mkQ (c • x₀ + x₁) ≠ 0 := by
    intro c h; rw [hmkY] at h
    have h2 : c • b 0 + b 1 = ∑ i, ![c, 1] i • b i := by simp [Fin.sum_univ_two]
    rw [h2] at h
    have hli := (Fintype.linearIndependent_iff.mp b.linearIndependent) ![c,1] h 1
    simp at hli
  have hfin : ∀ c : K, Module.finrank K ↥(W ⊔ K ∙ (c • x₀ + x₁)) = k := by
    intro c
    rw [SubfieldAffineFlat.finrank_sup_span_singleton_of_mkQ_ne_zero W (hY_ne c), hW]; omega
  let f : K → containingSubspaces W k := fun c => ⟨W ⊔ K ∙ (c • x₀ + x₁), le_sup_left, hfin c⟩
  have hinj : Function.Injective f := by
    intro c c' hcc'
    have hsup : W ⊔ K ∙ (c • x₀ + x₁) = W ⊔ K ∙ (c' • x₀ + x₁) := congrArg Subtype.val hcc'
    have hmem : (c • x₀ + x₁) ∈ W ⊔ K ∙ (c' • x₀ + x₁) := by
      rw [← hsup]
      exact (le_sup_right : (K ∙ (c • x₀ + x₁)) ≤ _) (Submodule.mem_span_singleton_self _)
    rw [Submodule.mem_sup] at hmem
    obtain ⟨w, hw, y, hy, hwy⟩ := hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hy
    have hmkw : W.mkQ w = 0 := by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hw
    have hkey : c • b 0 + b 1 = t • (c' • b 0 + b 1) := by
      have hh := congrArg W.mkQ hwy
      rw [map_add, hmkw, zero_add, ← ht, map_smul, hmkY, hmkY] at hh
      exact hh.symm
    have hexp : (c - t*c') • b 0 + (1 - t) • b 1 = 0 := by
      have heq : c • b 0 + b 1 = (t * c') • b 0 + t • b 1 := by
        rw [hkey, smul_add, smul_smul]
      rw [sub_smul, sub_smul, one_smul]
      have : (c • b 0 + b 1) - ((t*c') • b 0 + t • b 1) = 0 := by rw [heq]; abel
      rw [← this]; abel
    have hcomb : (c - t*c') • b 0 + (1 - t) • b 1 = ∑ i, ![c - t*c', 1 - t] i • b i := by
      simp [Fin.sum_univ_two]
    rw [hcomb] at hexp
    have hc0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) ![c-t*c', 1-t] hexp 0
    have hc1 := (Fintype.linearIndependent_iff.mp b.linearIndependent) ![c-t*c', 1-t] hexp 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    have ht1 : t = 1 := (sub_eq_zero.mp hc1).symm
    rw [ht1, one_mul] at hc0
    exact sub_eq_zero.mp hc0
  calc Fintype.card K = Nat.card K := by rw [Nat.card_eq_fintype_card]
    _ ≤ Nat.card (containingSubspaces W k) := Nat.card_le_card_of_injective f hinj

open Probability
open scoped Classical in
/-- **`hdiag` at the paper's `1/|H| = 1/|K|`**.
The number of carrier hyperplanes through a codimension-two carrier `a` is at least
`|K|`, hence `Pr[s₁=s₂ ∣ s₁,s₂ ⊃ a] = 1/#hyperplanes ≤ 1/|K| = 1/|H|`.  This is the
paper's diagonal correction, in the form of the `hdiag` hypothesis of
`goingUpEq5_hX_of_residuals`; a version with `|F|` in place of `|K|` would be too strong. -/
theorem goingUpEq5_hdiag_field_le {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (a : PlowDimFixedCoreSection8CodimTwoCarrier K F k) :
    (Fintype.card K : ℝ) ≤
      (Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a) : ℝ) := by
  classical
  rw [plowDimLemma81SuperHyperplaneCarrier_card_eq_containingSubspaces]
  have hfr := (PlowDimFixedCoreSection8CodimTwoCarrier.representative
    (K := K) (F := F) (k := k) a).directionSubmodule_finrank
  have h := containingSubspaces_codimTwo_card_field_le (K := K) (k := k) hk
    (PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) a).directionSubmodule
    hfr
  exact_mod_cast h

/-- **`count` provider at the going-up dimension `k ≥ 2`**.
The §4 constant-fiber count `|S_a|` is uniform in `a` for `2 ≤ k`, supplied by
`plowDimLemma81Sa_constantCount_exists`. -/
noncomputable def goingUpEq5_count_of_k2 {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype K] [Fintype F] {k : ℕ} (hk2 : 2 ≤ k) :
    PlowDimLemma81SaConstantCount K F k :=
  (plowDimLemma81Sa_constantCount_exists (K := K) (F := F) (k := k) hk2).some

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Incidence→carrier collapse for base-only events**: an event of the codim-2 carrier alone has
the same probability under the Lemma 8.1 incidence distribution `Σ a, S_a` as under the
uniform carrier distribution — the `S_a` fibers have constant cardinality
(`goingUpEq5_count_of_k2`, the §4 constant-fiber count). -/
theorem eventProb_pairIncidence_base_event {k : ℕ} (hk : 2 ≤ k)
    (E : PlowDimFixedCoreSection8CodimTwoCarrier K F k → Prop) :
    eventProb (fun q : PlowDimLemma81PairIncidence K F k => E q.1) =
      eventProb (fun c : PlowDimFixedCoreSection8CodimTwoCarrier K F k => E c) := by
  classical
  have count := goingUpEq5_count_of_k2 (K := K) (F := F) (k := k) hk
  have : Nonempty (PlowDimFixedCoreSection8CodimTwoCarrier K F k) := count.flatNonempty
  have : ∀ c : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
      Nonempty (plowDimLemma81Sa (K := K) (F := F) (k := k) c) := fun c =>
    Fintype.card_pos_iff.mp (by rw [count.card_eq c]; exact count.fiberCard_pos)
  show eventProb (fun q : Σ c : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
      plowDimLemma81Sa (K := K) (F := F) (k := k) c => E q.1) = _
  rw [eventProb, avg_sigma_eq_avg_fiber_avg_of_fiber_card_const count.fiberCard
    count.card_eq, eventProb]
  refine congrArg Probability.avg (funext fun c => ?_)
  show Probability.avg (fun _b : plowDimLemma81Sa (K := K) (F := F) (k := k) c =>
      if E c then (1 : ℝ) else 0) = if E c then (1 : ℝ) else 0
  exact avg_const_eq _

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§6.2 conditional-density transport for the eq.(5) experiment.**  The eq.(5)
agreeing-and-explained pair mass is
covered by the codim-2 carrier threshold event plus the level — the paper's
`Pr[C∧E] ≤ Pr[B] + Pr[C|E∧¬B]` step at the `a ∈ S^k_{k-2}` ensemble.  The
generic product transport `coverPair_transport_of_product` is applied at the
incidence base `(a,(s₁,s₂))` (the explanation witness is incidence-measurable,
not carrier-measurable), with the witness candidate from the eq.(5) event `E`
via `vertexExplains_eval_eq`; the base then collapses to the carrier by
the §4 constant-`|S_a|` count (`eventProb_pairIncidence_base_event`). -/
theorem goingUpEq5_coverPair_transport {k : ℕ} (hk : 2 ≤ k)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    {ιL : Type} (Qlist : ιL → MvPolynomial (Fin (k + 1)) F) (Good : Finset ιL)
    (a : (Fin (k + 1) → F) → F) {level : ℝ} (hlevel : 0 ≤ level) :
    eventProb (fun p : GoingUpEq5Pair K F k =>
        eq5PointAgree (K := K) (F := F) localPolynomial a p ∧
          eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist Good p) ≤
      eventProb (fun c : PlowDimFixedCoreSection8CodimTwoCarrier K F k =>
        ∃ i ∈ Good, level ≤
          codimTwoCarrierAgreementDensity (K := K) (F := F) a (Qlist i) c) + level := by
  classical
  have hqne : Nonempty (PlowDimLemma81PairIncidence K F k) :=
    plowDimLemma81PairIncidence_nonempty (K := K) (F := F) hk
  -- (1) the point-carrying σ-space transported to the product.
  have h1 :
      eventProb (fun p : GoingUpEq5Pair K F k =>
        eq5PointAgree (K := K) (F := F) localPolynomial a p ∧
          eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist Good p) =
      eventProb (fun p : PlowDimLemma81PairIncidence K F k × (Fin (k - 1) → F) =>
        eq5PointAgree (K := K) (F := F) localPolynomial a ⟨p.1, p.2⟩ ∧
          eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist Good ⟨p.1, p.2⟩) :=
    eventProb_equiv (Equiv.sigmaEquivProd _ _) _ _ (fun _ => Iff.rfl)
  rw [h1]
  -- (2) generic conditional-density transport at the incidence base.
  have h2 :
      eventProb (fun p : PlowDimLemma81PairIncidence K F k × (Fin (k - 1) → F) =>
        eq5PointAgree (K := K) (F := F) localPolynomial a ⟨p.1, p.2⟩ ∧
          eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist Good ⟨p.1, p.2⟩) ≤
      eventProb (fun q : PlowDimLemma81PairIncidence K F k =>
        ∃ i ∈ Good, level ≤
          codimTwoCarrierAgreementDensity (K := K) (F := F) a (Qlist i) q.1) + level := by
    refine coverPair_transport_of_product
      (Base := PlowDimLemma81PairIncidence K F k) (Fib := Fin (k - 1) → F)
      (Good := Good)
      (agree := fun i q w =>
        MvPolynomial.eval ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) q.1).point w) (Qlist i)
          = a ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) q.1).point w))
      (E := fun q : PlowDimLemma81PairIncidence K F k => ∃ i ∈ Good,
        vertexExplains (K := K) (F := F) localPolynomial (Qlist i) q.2.1.1 ∧
          vertexExplains (K := K) (F := F) localPolynomial (Qlist i) q.2.1.2)
      (X := fun q w => eq5PointAgree (K := K) (F := F) localPolynomial a ⟨q, w⟩)
      hlevel ?_
    intro q hE
    obtain ⟨i, hiGood, hexpL, _hexpR⟩ := hE
    refine ⟨i, hiGood, fun w hX => ?_⟩
    have heval := vertexExplains_eval_eq (K := K) (F := F) localPolynomial (Qlist i)
      (pairLeftVertex (K := K) (F := F) (⟨q, w⟩ : GoingUpEq5Pair K F k))
      (pairAmbientPoint (K := K) (F := F) (⟨q, w⟩ : GoingUpEq5Pair K F k))
      (pairAmbientPoint_mem_left (K := K) (F := F) (⟨q, w⟩ : GoingUpEq5Pair K F k))
      hexpL
    show MvPolynomial.eval
        (pairAmbientPoint (K := K) (F := F) (⟨q, w⟩ : GoingUpEq5Pair K F k)) (Qlist i)
      = a (pairAmbientPoint (K := K) (F := F) (⟨q, w⟩ : GoingUpEq5Pair K F k))
    rw [heval]
    exact hX.1
  -- (3) collapse the incidence base to the carrier (constant `|S_a|`).
  have h3 := eventProb_pairIncidence_base_event (K := K) (F := F) hk
    (fun c => ∃ i ∈ Good, level ≤
      codimTwoCarrierAgreementDensity (K := K) (F := F) a (Qlist i) c)
  exact h2.trans (le_of_eq (congrArg (fun z : ℝ => z + level) h3))

-- ============================================================================
-- §7.4 large-clique list datum, the Lemma 7.4 cover, and the §8.2 Schwartz–Zippel step.
-- The list fields
-- (Qlist/Good/hQdeg/hcard) are built from
-- `Lemma73Carrier.largeClique_to_polynomial` + `largePartFinset`; the cover/SZ
-- fields are derived from the analytic inputs supplied as hypotheses.
-- ============================================================================

/-- **§7.4 large-clique list datum** for the
going-up consistency graph, at the large-part threshold `t` (the paper's
`δ/4`, here `t = 4ε₀ = (16ε₀)/4`).  Bundles the §7.2 partition of the
represented-hyperplane index into parts (an abstract part-index type `ι` with a
projection `part` — the instantiation is `ι := Finset V` with
`part := graphComponentPart`), together with, for each **large** part `i`, the
cluster `cluster i` (its clique members) satisfying the §7.3 hypotheses:
`hclique` (clique-consistency), `hlarge` (density threshold
`> (2d/|F| + 1/|H|)·|V|`, available at the `t`-threshold since
`t·|V| > (ε₀² + 1/|K|)·|V|`), plus the Lemma 7.3 side conditions
`hsame`/`hdeg`/`hk1`.  The membership/clique/density fields are restricted to
the large parts `largePartFinset part t` — the §7.2 partition guarantees
nothing for small parts, and only large parts feed the §7.4 list.  The
`candidate`/degree/explanation fields are *derived* below (they are defined
through `largeClique_to_polynomial` on the large parts, `0` elsewhere), so the
degree bound `≤ 2d` is proved, not assumed. -/
structure GoingUpSection74List {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (d : ℕ) (t : ℝ) where
  /-- §7.2 abstract part-index type (instantiated at `Finset V`, the component
  carrier of the partition graph). -/
  ι : Type
  [ιFin : Fintype ι]
  [ιDec : DecidableEq ι]
  /-- §7.2 clique-partition projection (vertex ↦ its part index). -/
  part : PlowDimRepresentedHyperplaneIndex K F k → ι
  /-- The clique attached to a part index (its members in the §8 graph). -/
  cluster : ι → Finset (PlowDimRepresentedHyperplaneIndex K F k)
  /-- Carrier-determination of the per-hyperplane decoder (Lemma 7.3 hyp). -/
  hsame : Section8.DistinctNonedge.sameCarrierConsistent
    (K := K) (F := F) (k := k) localPolynomial
  /-- Local decoder degrees `≤ d` (Lemma 7.3 hyp). -/
  hdeg : ∀ s, (localPolynomial s).totalDegree ≤ d
  /-- `1 ≤ k` (Lemma 7.3 hyp). -/
  hk1 : 1 ≤ k
  /-- Each vertex of a large part lies in its part's cluster. -/
  hmem : ∀ i ∈ largePartFinset part t, ∀ v, part v = i → v ∈ cluster i
  /-- Each large part's cluster is a clique in the §8 consistency graph. -/
  hclique : ∀ i ∈ largePartFinset part t, ∀ s ∈ cluster i, ∀ u ∈ cluster i, s ≠ u →
    plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial s u
  /-- Each large part's cluster exceeds the §7.3 density threshold. -/
  hlarge : ∀ i ∈ largePartFinset part t,
    (((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
      (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) < (cluster i).card

attribute [instance] GoingUpSection74List.ιFin GoingUpSection74List.ιDec

namespace GoingUpSection74List

variable {k : ℕ}
variable [Fintype Kˣ]
variable {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable {d : ℕ} {t : ℝ}

/-- The §7.3 candidate polynomial of a part, produced by
`Lemma73Carrier.largeClique_to_polynomial` on the large parts,
`0` on the small parts (which never feed the list). -/
def candidate (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t)
    (i : L.ι) : MvPolynomial (Fin (k + 1)) F :=
  if h : i ∈ largePartFinset L.part t then
    Classical.choose
      (Lemma73Carrier.largeClique_to_polynomial L.hk1 L.hdeg L.hsame
        (L.hclique i h) (L.hlarge i h))
  else 0

/-- The candidate has total degree `≤ 2d`. -/
theorem candidate_totalDegree_le
    (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t)
    (i : L.ι) :
    (L.candidate i).totalDegree ≤ 2 * d := by
  unfold candidate
  split
  · exact (Classical.choose_spec
      (Lemma73Carrier.largeClique_to_polynomial L.hk1 L.hdeg L.hsame
        (L.hclique i ‹_›) (L.hlarge i ‹_›))).1
  · simp

/-- The candidate of a large part explains every member of its part's cluster
(`(Qᵢ ≡ 𝒜)(s)`).  This is the §7.4 explanation used
by `eq5ExplainedPair`. -/
theorem candidate_explains
    (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t)
    (i : L.ι) (h : i ∈ largePartFinset L.part t) :
    ∀ s ∈ L.cluster i, plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k) localPolynomial (L.candidate i) s := by
  intro s hs
  have hcand : L.candidate i =
      Classical.choose
        (Lemma73Carrier.largeClique_to_polynomial L.hk1 L.hdeg L.hsame
          (L.hclique i h) (L.hlarge i h)) := by
    unfold candidate
    rw [dite_eq_left h]
  rw [hcand]
  exact (Classical.choose_spec
    (Lemma73Carrier.largeClique_to_polynomial L.hk1 L.hdeg L.hsame
      (L.hclique i h) (L.hlarge i h))).2 s hs

/-- The good (large) candidate sub-list at the structure threshold `t`:
the §7.4 large parts `|partMass| ≥ t`. -/
def good (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t) :
    Finset L.ι :=
  largePartFinset L.part t

omit [DecidableEq F] [Fintype Fˣ] [Fintype Kˣ] in
/-- `hcard`: `|Good| ≤ 4/δ` at the paper threshold `t = δ/4`
(Lemma 7.4 list size `t ≤ 4/δ`).
Proof: `largePartFinset_card_le_four_div_delta`. -/
theorem good_card_le [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t)
    {δ : ℝ} (ht : t = δ / 4) (hδ_pos : 0 < δ) :
    ((L.good).card : ℝ) ≤ 4 / δ := by
  subst ht
  unfold good
  exact largePartFinset_card_le_four_div_delta L.part hδ_pos

/-- `hQdeg`: every good candidate has total degree `≤ 2d`. -/
theorem good_candidate_deg
    (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t) :
    ∀ i ∈ L.good, (L.candidate i).totalDegree ≤ 2 * d :=
  fun i _ => L.candidate_totalDegree_le i

end GoingUpSection74List

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§8.2 list cover** (Lemma 7.4 cover for the
eq.(5) pair experiment).  The cover `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|` follows from
any §7.2 graph-partition explanation event `cover` of mass `≥ 1 − ε₀` that
pointwise forces `¬C ∨ E` (the `−1/|K|` is pure slack, matching the
`hList` field).  The deep §7.2 partition cover + Prop 3.2 nondeg-pair
correction are the inputs `hcoverMass`/`hcoverImp`. -/
theorem goingUpEq5_hList_of_cover {k : ℕ}
    {ε₀ : ℝ} (consistentPair explainedPair cover : GoingUpEq5Pair K F k → Prop)
    (hcoverMass : 1 - ε₀ ≤ eventProb cover)
    (hcoverImp : ∀ pair, cover pair → ¬ consistentPair pair ∨ explainedPair pair) :
    1 - ε₀ - (1 / (Fintype.card K : ℝ)) ≤
      eventProb (fun pair : GoingUpEq5Pair K F k =>
        ¬ consistentPair pair ∨ explainedPair pair) := by
  have hmono := eventProb_mono hcoverImp
  have hK : (0 : ℝ) ≤ 1 / (Fintype.card K : ℝ) := by positivity
  linarith

-- ============================================================================
-- §8.3 `hList`: the §7.4 large-clique cover (Lemma 7.4)
-- ============================================================================

/-- **The eq.(5) vertex-pair projection**.
Sends an eq.(5) pair to the ordered pair of *represented-hyperplane indices* of
its two carrier vertices `s₁,s₂` — the vertices of the §7.2 / §8 consistency
graph `plowDimFixedCoreSection8OffDiagonalRelation` (the `E_A`).  By
construction `eq5ConsistentPair p` is *definitionally* equal to
`E_A (eq5VertexPair p).1 (eq5VertexPair p).2`, so the §7.2 graph cover's nonedge
case is literally `¬ eq5ConsistentPair p`. -/
noncomputable def eq5VertexPair {k : ℕ}
    (p : GoingUpEq5Pair K F k) :
    PlowDimRepresentedHyperplaneIndex K F k × PlowDimRepresentedHyperplaneIndex K F k :=
  ( PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
      (pairLeftVertex (K := K) (F := F) p),
    PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
      (pairRightVertex (K := K) (F := F) p) )

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§7.2 graph cover ⟹ `¬C ∨ E`.**  The §7.2 graph-partition good event
`PCP.Graph.nonedgeOrSameLargePart E_A part (ε₀/4)` evaluated on the eq.(5)
vertex pair forces the going-up disjunction `¬C ∨ E` *pointwise*.  This is the
§7.4 distributional-cover implication; the pointwise implication `C → E` is false as
stated:
* the **nonedge** case is *definitionally* `¬ eq5ConsistentPair p` (left disjunct);
* the **same-large-part** case yields a good candidate index
  `i ∈ largePartFinset part (ε₀/4)` whose §7.4 polynomial `Qlist i` explains both
  carrier vertices (via `hexpl`), i.e. `eq5ExplainedPair p` (right disjunct). -/
theorem eq5_nonedgeOrSameLargePart_imp {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Qlist : ι → MvPolynomial (Fin (k + 1)) F)
    (part : PlowDimRepresentedHyperplaneIndex K F k → ι)
    {α : ℝ}
    (hexpl : ∀ (i : ι)
        (V : PlowDimFixedCoreSection8CarrierVertex K F k),
      i ∈ largePartFinset part α →
      part (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) = i →
        vertexExplains (K := K) (F := F) localPolynomial (Qlist i) V)
    (p : GoingUpEq5Pair K F k)
    (hcover : nonedgeOrSameLargePart
      (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
      part α (eq5VertexPair (K := K) (F := F) p)) :
    ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial p ∨
      eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist (largePartFinset part α) p := by
  rcases hcover with hnonedge | hsame
  · exact Or.inl hnonedge
  · refine Or.inr ?_
    obtain ⟨hpart_eq, hlarge⟩ := hsame
    set i := part (eq5VertexPair (K := K) (F := F) p).1 with hi
    have hi_mem : i ∈ largePartFinset part α := by
      simp only [largePartFinset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlarge
    exact ⟨i, hi_mem, hexpl i (pairLeftVertex (K := K) (F := F) p) hi_mem rfl,
      hexpl i (pairRightVertex (K := K) (F := F) p) hi_mem hpart_eq.symm⟩

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Lemma 7.4 cover: `Pr[¬C ∨ E] ≥ 1 − ε₀ − 1/|K|`**.
Assembles the eq.(5) list-cover lower bound from
`hexpl` (the §7.4 large-part explanation, in the `hexplains` form required by
`PCP.Graph.eventProb_edge_not_largePart_explained_le`) and `hcoverMass` (the §7.2
partition good event `nonedgeOrSameLargePart E_A part α` has eq.(5)-pair mass
`≥ 1 − ε₀`; at the datum scale `ε₀ := 16·√(2kd₀/|F|)` and threshold
`α := ε₀/4`).  The cover event is the §7.2 partition good event, not
`cover := consistentPair`. -/
theorem goingUpEq5_hList_of_partitionCover {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Qlist : ι → MvPolynomial (Fin (k + 1)) F)
    (part : PlowDimRepresentedHyperplaneIndex K F k → ι)
    {ε₀ α : ℝ}
    (hexpl : ∀ (i : ι)
        (V : PlowDimFixedCoreSection8CarrierVertex K F k),
      i ∈ largePartFinset part α →
      part (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) = i →
        vertexExplains (K := K) (F := F) localPolynomial (Qlist i) V)
    (hcoverMass : 1 - ε₀ ≤ eventProb (fun p : GoingUpEq5Pair K F k =>
      nonedgeOrSameLargePart
        (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
        part α (eq5VertexPair (K := K) (F := F) p))) :
    1 - ε₀ - (1 / (Fintype.card K : ℝ)) ≤
      eventProb (fun p : GoingUpEq5Pair K F k =>
        ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial p ∨
          eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist
            (largePartFinset part α) p) :=
  goingUpEq5_hList_of_cover
    (eq5ConsistentPair (K := K) (F := F) localPolynomial)
    (eq5ExplainedPair (K := K) (F := F) localPolynomial Qlist (largePartFinset part α))
    (fun p => nonedgeOrSameLargePart
      (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
      part α (eq5VertexPair (K := K) (F := F) p))
    hcoverMass
    (fun p hcover => eq5_nonedgeOrSameLargePart_imp localPolynomial Qlist part hexpl p hcover)

-- ============================================================================
-- §8.3 going-up eq.(5) hList: hexpl (§7.4 explanation rigidity) + hcoverMass
--   (§7.2 partition cover, transported to the eq.(5) pair distribution).
-- Paper: Moshkovitz–Raz, Lemma 7.4, §7.2 and §7.3.
-- ============================================================================

section GoingUpEq5HList
variable [DecidableEq K] [Fintype Kˣ]
variable {k : ℕ}

omit [DecidableEq K] [Fintype Kˣ] [Fintype Fˣ] in
/-- **§7.3 polynomial-level rigidity**.
In the standard low-degree regime `2d < |F|`, agreement on the full chart space
`F^k` upgrades the pointwise `plowDimFixedCoreSection8PairExplains` to
polynomial equality `localPolynomial s = pullback_s Q` via multivariate
Schwartz–Zippel (`mvPolynomial_zero_eventProb_le_degree_div_card`). -/
theorem pairExplains_imp_localPolynomial_eq_pullback
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (s : PlowDimRepresentedHyperplaneIndex K F k)
    {d : ℕ}
    (hlocal_deg : (localPolynomial s).totalDegree ≤ 2 * d)
    (hQ_deg : Q.totalDegree ≤ 2 * d)
    (hcard : ((2 * d : ℕ) : ℝ) < (Fintype.card F : ℝ))
    (hexpl : plowDimFixedCoreSection8PairExplains (K := K) (F := F) (k := k) localPolynomial Q s) :
    localPolynomial s =
      plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s Q := by
  classical
  by_contra hpoly
  have hDne :
      localPolynomial s -
          plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s Q ≠ 0 := by
    rwa [sub_ne_zero]
  have hDdeg :
      (localPolynomial s -
          plowDimRepresentedHyperplanePullbackPolynomial
            (K := K) (F := F) (k := k) s Q).totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hlocal_deg ?_)
    exact (plowDimRepresentedHyperplanePullbackPolynomial_totalDegree_le
      (K := K) (F := F) (k := k) s Q).trans hQ_deg
  have hsz :
      eventProb (fun x : Fin k → F =>
          MvPolynomial.eval x
              (localPolynomial s -
                plowDimRepresentedHyperplanePullbackPolynomial
                  (K := K) (F := F) (k := k) s Q) = 0) ≤
        ((2 * d : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
    mvPolynomial_zero_eventProb_le_degree_div_card (K := F) (n := k) (d := 2 * d)
      (localPolynomial s -
        plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s Q)
      hDne hDdeg
  have hall : (fun x : Fin k → F =>
      MvPolynomial.eval x
          (localPolynomial s -
            plowDimRepresentedHyperplanePullbackPolynomial
              (K := K) (F := F) (k := k) s Q) = 0) = (fun _ => True) := by
    funext x
    rw [MvPolynomial.eval_sub, eval_plowDimRepresentedHyperplanePullbackPolynomial, sub_eq_zero]
    simp only [eq_iff_iff, iff_true]
    exact hexpl x
  rw [hall, eventProb_const, propIndicator] at hsz
  have hcardpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    have := Fintype.card_pos (α := F); exact_mod_cast this
  simp only [ite_eq_left] at hsz
  rw [le_div_iff₀ hcardpos] at hsz
  linarith

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Polynomial equality ⟹ `vertexExplains`**.
`vertexExplains` is definitionally the polynomial identity `localPolynomial (rep V) =
pullback`, so it follows from the polynomial equality by `unfold` + `symm`. -/
theorem vertexExplains_of_localPolynomial_eq_pullback
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (h : localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) =
      plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) Q) :
    vertexExplains (K := K) (F := F) localPolynomial Q V := by
  unfold vertexExplains plowDimRepresentedHyperplanePullbackPolynomial at *
  exact h.symm

omit [DecidableEq K] in
/-- **§7.4 large-part explanation (`hexpl`), in the regime `2d < |F|`.**  For a large part
`i` (at the structure threshold `t`) and any carrier vertex `V` with `L.part (rep V) = i`, the
§7.4 candidate `L.candidate i` explains `V` via `vertexExplains`. -/
theorem goingUpEq5_hexpl_of_list
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    {d : ℕ} {t : ℝ}
    (L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial d t)
    (hcard : ((2 * d : ℕ) : ℝ) < (Fintype.card F : ℝ)) :
    ∀ (i : L.ι)
        (V : PlowDimFixedCoreSection8CarrierVertex K F k),
      i ∈ largePartFinset L.part t →
      L.part (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) = i →
        vertexExplains (K := K) (F := F) localPolynomial (L.candidate i) V := by
  classical
  intro i V hlarge hpart
  set s := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V with hs
  have hmem : s ∈ L.cluster i := L.hmem i hlarge s hpart
  have hpair := L.candidate_explains i hlarge s hmem
  refine vertexExplains_of_localPolynomial_eq_pullback localPolynomial (L.candidate i) V ?_
  rw [← hs]
  exact pairExplains_imp_localPolynomial_eq_pullback localPolynomial (L.candidate i) s
    ((L.hdeg s).trans (by omega)) (L.candidate_totalDegree_le i) hcard hpair

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **§7.2 cover transported to eq.(5) (`hcoverMass`).**  Combines the abstract
uniform-pair cover bound `PCP.Graph.eventProb_nonedgeOrSameLargePart_ge` with the
numeric budget `η + ε₀/4 ≤ ε₀` and the Prop 3.2 nondegenerate-pair transport `htransport`,
yielding `1 − ε₀ ≤ eventProb_eq5(...)`.  The two deep inputs are the hypotheses
`hpartition` (§7.2 partition existence) and `htransport`. -/
theorem goingUpEq5_hcoverMass_of_partition_transport {ι : Type} [Fintype ι] [DecidableEq ι]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (part : PlowDimRepresentedHyperplaneIndex K F k → ι)
    {ε₀ η : ℝ}
    (hε₀_nonneg : 0 ≤ ε₀)
    (hpartition : eventProb (partitionFailure
        (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
        part) ≤ η)
    (hbudget : η + ε₀ / 4 ≤ ε₀)
    (htransport :
      eventProb (nonedgeOrSameLargePart
          (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
          part (ε₀ / 4)) ≤
        eventProb (fun p : GoingUpEq5Pair K F k =>
          nonedgeOrSameLargePart
            (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
            part (ε₀ / 4) (eq5VertexPair (K := K) (F := F) p))) :
    1 - ε₀ ≤ eventProb (fun p : GoingUpEq5Pair K F k =>
      nonedgeOrSameLargePart
        (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
        part (ε₀ / 4) (eq5VertexPair (K := K) (F := F) p)) := by
  classical
  have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  have hα_nonneg : (0 : ℝ) ≤ ε₀ / 4 := by linarith
  have habs := eventProb_nonedgeOrSameLargePart_ge
    (V := PlowDimRepresentedHyperplaneIndex K F k)
    (ι := ι)
    (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
    part (η := η) (α := ε₀ / 4) hα_nonneg hpartition
  linarith [habs, htransport]

-- ============================================================================
-- hcoverMass transport (Prop 3.2 "by uniformity"):
-- the eq.(5) vertex-pair marginal is the uniform ordered carrier-vertex pair
-- distribution conditioned on the transverse-distinct event.  Ingredients:
--   (a) the point coordinate `Fin (k-1) → F` is an independent constant fiber
--       (`eventProb_eq5VertexPair_eq_pairIncidence`);
--   (b) the unique-carrier equivalence `PlowDimLemma81PairIncidence ≃
--       {transverse-distinct pairs}` (`pairIncidenceEquivTransverseVertexPairs`;
--       carriers are sets, so the codim-2 flat of a transverse pair is unique —
--       `s₁ ∩ s₂` itself — and no multiplicity correction arises);
--   (c) exact finite conditional probability with loss `δ/(1−ε)`
--       (`eq5_coverMass_of_uniformCover`), with the numeric
--       constants `δ = 9ε₀`, `ε = 1/4`: `9/(3/4) = 12 ≤ 16`
--       (`goingUpEq5_hcoverMass_of_uniformCover_budget`).
-- This generic statement takes the uniform-pair §7.2 cover (`hunif`) and the
-- Prop 3.2 degenerate-pair fraction (`hdeg`) explicitly; the concrete going-up
-- construction supplies both from the witness and counting lemmas.
-- ============================================================================

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Transverse-distinct ordered carrier-vertex pairs** (Prop 3.2 nondegeneracy event).
The two hyperplane carriers are distinct and their
intersection is a *represented* codimension-two carrier.  The eq.(5) pair
experiment samples exactly the uniform ordered carrier-vertex pair conditioned on
this event (`pairIncidenceEquivTransverseVertexPairs`). -/
def eq5TransverseVertexPair
    (uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
      PlowDimFixedCoreSection8CarrierVertex K F k) : Prop :=
  uv.1 ≠ uv.2 ∧
    ∃ fl : SubfieldAffineFlat K F (k - 1) (k + 1), fl.carrier = uv.1.1 ∩ uv.2.1

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- The represented-hyperplane-index pair of an incidence sample: the
`Sigma.fst`-only factorization of `eq5VertexPair` (definitional:
`eq5VertexPair p = pairIncidenceVertexPair p.1`). -/
noncomputable def pairIncidenceVertexPair
    (q : PlowDimLemma81PairIncidence K F k) :
    PlowDimRepresentedHyperplaneIndex K F k × PlowDimRepresentedHyperplaneIndex K F k :=
  ( PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) q.2.1.1,
    PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) q.2.1.2 )

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Unique-carrier equivalence (Prop 3.2 nondegenerate support)**:
incidence samples `(a, (s₁,s₂) ∈ S_a)` are in bijection
with transverse-distinct ordered carrier-vertex pairs.  Both the codim-2 carrier
`a` and the vertices are sets (carrier subtypes), so a transverse pair determines
its carrier uniquely as `s₁ ∩ s₂` — no multiplicity correction is needed. -/
def pairIncidenceEquivTransverseVertexPairs :
    PlowDimLemma81PairIncidence K F k ≃
      {uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k //
        eq5TransverseVertexPair (K := K) (F := F) uv} where
  toFun q :=
    ⟨q.2.1, q.2.2.1, by
      rw [q.2.2.2]
      exact ⟨PlowDimFixedCoreSection8CodimTwoCarrier.representative
          (K := K) (F := F) (k := k) q.1,
        PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
          (K := K) (F := F) (k := k) q.1⟩⟩
  invFun uv := ⟨⟨uv.1.1.1 ∩ uv.1.2.1, uv.2.2⟩, ⟨uv.1, uv.2.1, rfl⟩⟩
  left_inv q := by
    rcases q with ⟨⟨S, hS⟩, ⟨uv, hne, hint⟩⟩
    have hint' : uv.1.1 ∩ uv.2.1 = S := hint
    subst hint'
    rfl
  right_inv uv := rfl

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **(a) Point-coordinate marginalization**:
eq.(5) events that factor through the vertex pair have the same probability
under the point-carrying space `GoingUpEq5Pair = Σ pair, (Fin (k-1) → F)` and
under the bare incidence space — the point coordinate is an independent
constant-size fiber (mirrors the `goingUpEq5_hSZ_of_fiber` Fubini split). -/
theorem eventProb_eq5VertexPair_eq_pairIncidence (hk : 2 ≤ k)
    (E : PlowDimRepresentedHyperplaneIndex K F k ×
      PlowDimRepresentedHyperplaneIndex K F k → Prop) :
    eventProb (fun p : GoingUpEq5Pair K F k => E (eq5VertexPair (K := K) (F := F) p)) =
      eventProb (fun q : PlowDimLemma81PairIncidence K F k =>
        E (pairIncidenceVertexPair (K := K) (F := F) q)) := by
  classical
  have : Nonempty (PlowDimLemma81PairIncidence K F k) :=
    plowDimLemma81PairIncidence_nonempty (K := K) (F := F) hk
  show eventProb (fun p : Σ _q : PlowDimLemma81PairIncidence K F k, (Fin (k - 1) → F) =>
      E (eq5VertexPair (K := K) (F := F) p)) = _
  rw [eventProb, avg_sigma_eq_avg_fiber_avg_of_fiber_card_const
    (Fintype.card (Fin (k - 1) → F)) (fun _ => rfl), eventProb]
  refine congrArg Probability.avg (funext fun q => ?_)
  show Probability.avg (fun _b : Fin (k - 1) → F =>
      if E (pairIncidenceVertexPair (K := K) (F := F) q) then (1 : ℝ) else 0) =
    if E (pairIncidenceVertexPair (K := K) (F := F) q) then (1 : ℝ) else 0
  exact avg_const_eq (Ω := Fin (k - 1) → F) _

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **hcoverMass transport core (Prop 3.2 "by uniformity")**.
Any event of the eq.(5) vertex pair inherits a
uniform ordered carrier-vertex-pair lower bound with the exact conditional
probability loss `δ ↦ δ/(1−ε)`, where `ε` bounds the degenerate (equal or
non-transverse) pair fraction: the eq.(5) marginal is uniform on
transverse-distinct pairs (`pairIncidenceEquivTransverseVertexPairs` +
`eventProb_eq5VertexPair_eq_pairIncidence`), and conditioning costs exactly
`δ/(1−ε)` (`eventProb_subtype_event_ge_one_sub_div_one_sub_of_eventProb_ge_of_not_good_le`). -/
theorem eq5_coverMass_of_uniformCover (hk : 2 ≤ k)
    (E : PlowDimRepresentedHyperplaneIndex K F k ×
      PlowDimRepresentedHyperplaneIndex K F k → Prop)
    {δ ε : ℝ}
    (hunif : 1 - δ ≤ eventProb
      (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        E (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) uv.1,
          PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) uv.2)))
    (hdeg : eventProb
      (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        ¬ eq5TransverseVertexPair (K := K) (F := F) uv) ≤ ε)
    (hε_lt_one : ε < 1) :
    1 - δ / (1 - ε) ≤
      eventProb (fun p : GoingUpEq5Pair K F k => E (eq5VertexPair (K := K) (F := F) p)) := by
  classical
  have hQne : Nonempty (PlowDimLemma81PairIncidence K F k) :=
    plowDimLemma81PairIncidence_nonempty (K := K) (F := F) hk
  have : Nonempty
      {uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k //
        eq5TransverseVertexPair (K := K) (F := F) uv} :=
    ⟨pairIncidenceEquivTransverseVertexPairs (K := K) (F := F)
      (Classical.arbitrary (PlowDimLemma81PairIncidence K F k))⟩
  have : Nonempty (PlowDimFixedCoreSection8CarrierVertex K F k ×
      PlowDimFixedCoreSection8CarrierVertex K F k) :=
    ⟨(Classical.arbitrary (PlowDimLemma81PairIncidence K F k)).2.1⟩
  have h1 := eventProb_eq5VertexPair_eq_pairIncidence (K := K) (F := F) hk E
  have h2 : eventProb (fun q : PlowDimLemma81PairIncidence K F k =>
        E (pairIncidenceVertexPair (K := K) (F := F) q)) =
      eventProb (fun uv : {uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
            PlowDimFixedCoreSection8CarrierVertex K F k //
          eq5TransverseVertexPair (K := K) (F := F) uv} =>
        E (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) uv.1.1,
          PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) uv.1.2)) :=
    eventProb_equiv (pairIncidenceEquivTransverseVertexPairs (K := K) (F := F)) _ _
      (fun q => Iff.rfl)
  rw [h1, h2]
  exact eventProb_subtype_event_ge_one_sub_div_one_sub_of_eventProb_ge_of_not_good_le
    (eq5TransverseVertexPair (K := K) (F := F))
    (fun uv => E (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) uv.1,
      PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) uv.2))
    hunif hdeg hε_lt_one

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **`hcoverMass` numeric step.**  From the uniform carrier-vertex
pair §7.2 cover at budget `δ = 9ε₀` (partition loss `5ε₀` + threshold loss `4ε₀`)
and the Prop 3.2 degenerate-pair fraction `≤ 1/4`, the eq.(5) cover mass is
`≥ 1 − 9ε₀/(3/4) = 1 − 12ε₀ ≥ 1 − 16ε₀` (`4ε₀` slack inside the reserved
`6ε₀`; the crude `1/4` degenerate budget is far above the paper's `≤ 1/|K|`). -/
theorem goingUpEq5_hcoverMass_of_uniformCover_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    (hk : 2 ≤ k)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (part : PlowDimRepresentedHyperplaneIndex K F k → ι)
    {ε₀ : ℝ} (hε₀_nonneg : 0 ≤ ε₀)
    (hunif : 1 - 9 * ε₀ ≤ eventProb
      (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        nonedgeOrSameLargePart
          (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
          part (4 * ε₀)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) uv.1,
            PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) uv.2)))
    (hdeg : eventProb
      (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        ¬ eq5TransverseVertexPair (K := K) (F := F) uv) ≤ 1 / 4) :
    1 - 16 * ε₀ ≤ eventProb (fun p : GoingUpEq5Pair K F k =>
      nonedgeOrSameLargePart
        (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
        part (4 * ε₀) (eq5VertexPair (K := K) (F := F) p)) := by
  have h := eq5_coverMass_of_uniformCover (K := K) (F := F) hk
    (fun ij => nonedgeOrSameLargePart
      (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
      part (4 * ε₀) ij)
    hunif hdeg (by norm_num)
  have h' : 1 - 9 * ε₀ / (1 - 1 / 4) ≤ eventProb (fun p : GoingUpEq5Pair K F k =>
      nonedgeOrSameLargePart
        (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
        part (4 * ε₀) (eq5VertexPair (K := K) (F := F) p)) := h
  have harith : 9 * ε₀ / (1 - 1 / 4) = 12 * ε₀ := by ring
  linarith [h', harith]

-- ============================================================================
-- Prop 3.2 degenerate-pair reduction: the only
-- degenerate ordered carrier-vertex pairs are equal or disjoint (parallel)
-- pairs — distinct pairs that meet are transverse, with a represented codim-2
-- intersection (Prop 4.6 closure-under-intersection pinned at codim 2 by the
-- hyperplane-pair dimension count).  This reduces the `hdeg` input of
-- `eq5_coverMass_of_uniformCover` to the equal-or-parallel pair counting.
-- ============================================================================

omit [DecidableEq K] [Fintype K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Hyperplane-pair dimension count**: two distinct rank-`k`
`K`-direction subspaces of `K^{k+1}` meet in rank exactly `k-1`. -/
theorem finrank_inf_eq_pred_of_distinct_hyperplane_subspaces
    (Y₁ Y₂ : Submodule K (Fin (k + 1) → K))
    (h1 : Module.finrank K Y₁ = k) (h2 : Module.finrank K Y₂ = k) (hne : Y₁ ≠ Y₂) :
    Module.finrank K ↥(Y₁ ⊓ Y₂) = k - 1 := by
  have hamb : Module.finrank K (Fin (k + 1) → K) = k + 1 := Module.finrank_fin_fun (R := K)
  have hsup_le : Module.finrank K ↥(Y₁ ⊔ Y₂) ≤ k + 1 := by
    have h := Submodule.finrank_le (Y₁ ⊔ Y₂)
    omega
  have hlt : Y₁ < Y₁ ⊔ Y₂ := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hY2le : Y₂ ≤ Y₁ := by rw [heq]; exact le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hY2le (h2.trans h1.symm)).symm
  have hsup_gt : k < Module.finrank K ↥(Y₁ ⊔ Y₂) := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [h1] at h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq Y₁ Y₂
  rw [h1, h2] at hsum
  omega

omit [DecidableEq K] [Fintype K] [Fintype F] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Prop 4.6 at pinned codimension two**: two represented hyperplanes
of `F^{k+1}` with a common point and distinct `K`-direction subspaces intersect
in a represented `(k-1)`-flat.  Mirrors
`SubfieldAffineFlat.exists_intersection_flat`, with the dimension pinned to
`k-1` by `finrank_inf_eq_pred_of_distinct_hyperplane_subspaces`. -/
theorem exists_codimTwo_intersection_flat
    (s₁ s₂ : SubfieldAffineFlat K F k (k + 1))
    {z : Fin (k + 1) → F} (hz₁ : z ∈ s₁.carrier) (hz₂ : z ∈ s₂.carrier)
    (hdir_ne : s₁.directionSubmodule ≠ s₂.directionSubmodule) :
    ∃ s₃ : SubfieldAffineFlat K F (k - 1) (k + 1),
      s₃.carrier = s₁.carrier ∩ s₂.carrier := by
  classical
  set W : Submodule K (Fin (k + 1) → K) := s₁.directionSubmodule ⊓ s₂.directionSubmodule
    with hW
  have hrank : Module.finrank K ↥W = k - 1 :=
    finrank_inf_eq_pred_of_distinct_hyperplane_subspaces (K := K) _ _
      s₁.directionSubmodule_finrank s₂.directionSubmodule_finrank hdir_ne
  let bW : Module.Basis (Fin (k - 1)) K W := (Module.finBasis K W).reindex (finCongr hrank)
  let b : Fin (k - 1) → Fin (k + 1) → K := fun i => (bW i : Fin (k + 1) → K)
  have hb_indep : LinearIndependent K b :=
    (bW.linearIndependent).map' W.subtype (by simp [Submodule.ker_subtype])
  have hb_span : Submodule.span K (Set.range b) = W := by
    have hmap : Submodule.span K (Set.range b) =
        Submodule.map W.subtype (Submodule.span K (Set.range bW)) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_image, b]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨bW i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [hmap, bW.span_eq, Submodule.map_subtype_top]
  refine ⟨SubfieldAffineFlat.ofKIndependent z b hb_indep, ?_⟩
  rw [SubfieldAffineFlat.carrier_eq_base_add_directionFSubmodule,
    SubfieldAffineFlat.inter_carrier_eq_translate_inf s₁ s₂ hz₁ hz₂]
  congr 1
  have hdir : (SubfieldAffineFlat.ofKIndependent (K := K) (F := F)
        z b hb_indep).directionFSubmodule
      = Submodule.span F
          (embeddedSubfieldVector (K := K) (F := F) '' (W : Set (Fin (k + 1) → K))) := by
    rw [SubfieldAffineFlat.directionFSubmodule]
    exact SubfieldAffineFlat.span_image_embedded_basis_eq_span_image b hb_span
  rw [hdir,
    SubfieldAffineFlat.directionFSubmodule_inf_eq_span_image_directionSubmodule_inf s₁ s₂, hW]

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Distinct carrier vertices that meet are transverse**
(Prop 3.2 nondegeneracy; Prop 4.6 + the dimension
count).  This is the geometry half of the degenerate-pair bound: degeneracy can
only come from equal or disjoint (parallel) pairs. -/
theorem eq5TransverseVertexPair_of_ne_of_meet
    (U V : PlowDimFixedCoreSection8CarrierVertex K F k)
    (hne : U ≠ V) (hmeet : (U.1 ∩ V.1).Nonempty) :
    eq5TransverseVertexPair (K := K) (F := F) (U, V) := by
  classical
  set URep := plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
    with hURepDef
  set VRep := plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)
    with hVRepDef
  have hU_car : URep.carrier = U.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) U
  have hV_car : VRep.carrier = V.1 :=
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) V
  obtain ⟨z, hzU, hzV⟩ := hmeet
  have hzU' : z ∈ URep.carrier := by rw [hU_car]; exact hzU
  have hzV' : z ∈ VRep.carrier := by rw [hV_car]; exact hzV
  have hdir_ne : URep.directionSubmodule ≠ VRep.directionSubmodule := by
    intro heq
    have hcar : URep.carrier = VRep.carrier :=
      SubfieldAffineFlat.carrier_eq_of_directionSubmodule_eq_of_common_point
        (K := K) (F := F) URep VRep heq hzU' hzV'
    exact hne (Subtype.ext (by rw [← hU_car, ← hV_car, hcar]))
  obtain ⟨s₃, hs₃⟩ := exists_codimTwo_intersection_flat (K := K) (F := F)
    URep VRep hzU' hzV' hdir_ne
  exact ⟨hne, ⟨s₃, by rw [hs₃, hU_car, hV_car]⟩⟩

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Degenerate ⟹ equal-or-disjoint**: the complement of the
transverse-distinct event consists only of equal pairs and disjoint (parallel)
pairs. -/
theorem not_eq5TransverseVertexPair_imp
    (uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
      PlowDimFixedCoreSection8CarrierVertex K F k)
    (hnot : ¬ eq5TransverseVertexPair (K := K) (F := F) uv) :
    uv.1 = uv.2 ∨ uv.1.1 ∩ uv.2.1 = ∅ := by
  by_cases heq : uv.1 = uv.2
  · exact Or.inl heq
  by_cases hmeet : (uv.1.1 ∩ uv.2.1) = ∅
  · exact Or.inr hmeet
  exact absurd (eq5TransverseVertexPair_of_ne_of_meet (K := K) (F := F) uv.1 uv.2 heq
    (Set.nonempty_iff_ne_empty.mpr hmeet)) hnot

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **hdeg reduction**: the Prop 3.2 degenerate-pair fraction is
bounded by the equal-or-disjoint ordered-pair fraction (diagonal + parallel
classes), the quantity counted in the paper. -/
theorem eventProb_not_transverse_le_of_equalOrDisjoint {ε : ℝ}
    (hpar : eventProb
      (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        uv.1 = uv.2 ∨ uv.1.1 ∩ uv.2.1 = ∅) ≤ ε) :
    eventProb
      (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        ¬ eq5TransverseVertexPair (K := K) (F := F) uv) ≤ ε :=
  le_trans
    (eventProb_mono fun uv h => not_eq5TransverseVertexPair_imp (K := K) (F := F) uv h)
    hpar

-- ============================================================================
-- Prop 3.2 equal-or-parallel counting (§3 Prop 3.2
-- "degenerate direction tuples have mass ≤ 1/|H|").  Both degenerate cases
-- (equal or disjoint/parallel) force equal carrier directions, so the whole
-- degenerate event sits inside the same-direction event, whose exact mass is
-- `1/#directions ≤ 1/|K| ≤ 1/4` in the going-up field regime.
-- ============================================================================

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Prop 3.2 parallel-class direction read-off**:
disjoint carrier vertices have equal quotient
directions.  Contrapositive: distinct represented directions are distinct
codimension-one `F`-submodules, hence span the ambient space
(`codim_one_sup_eq_top_of_ne`), and two affine flats with spanning direction
sum always meet (`inter_nonempty_of_directionFSubmodule_sup_eq_top`). -/
theorem carrierVertex_direction_eq_of_disjoint
    {U V : PlowDimFixedCoreSection8CarrierVertex K F k}
    (hdisj : U.1 ∩ V.1 = ∅) :
    PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) U =
      PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V := by
  classical
  by_contra hne
  have hdir_ne :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) U) ≠
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V) :=
    fun h => hne (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := k) h)
  have hsup :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) U) ⊔
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V) =
        ⊤ :=
    codim_one_sup_eq_top_of_ne _ _
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) _)
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := k) _)
      hdir_ne
  -- The chosen representative hyperplanes carry exactly these `F`-directions.
  have hU :=
    PlowDimFixedCoreSection8CarrierDirectionFiber.representative_directionFSubmodule_eq_dir
      (K := K) (F := F) (k := k)
      (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) U) ⟨U, rfl⟩
  have hV :=
    PlowDimFixedCoreSection8CarrierDirectionFiber.representative_directionFSubmodule_eq_dir
      (K := K) (F := F) (k := k)
      (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V) ⟨V, rfl⟩
  -- restate at the chosen representatives (definitional: the fiber element is `⟨U, rfl⟩`)
  have hU' : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) U)).directionFSubmodule =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) U) := hU
  have hV' : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
      (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) V)).directionFSubmodule =
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V) := hV
  have hmeet :=
    SubfieldAffineFlat.inter_nonempty_of_directionFSubmodule_sup_eq_top
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U))
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))
      (by rw [hU', hV']; exact hsup)
  rw [PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) U,
    PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) V,
    hdisj] at hmeet
  exact Set.not_nonempty_empty hmeet

/-- **Diagonal mass on a finite square**: the uniform ordered-pair
diagonal has probability exactly `1/|Ω|` (the `1/|H|`
factor). -/
theorem goingUpEq5_eventProb_pair_diagonal {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    eventProb (fun dd : Ω × Ω => dd.1 = dd.2) = 1 / (Fintype.card Ω : ℝ) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  have hfib : ∀ a : Ω,
      eventProb (fun b : Ω => (a, b).1 = (a, b).2) = 1 / (Fintype.card Ω : ℝ) := by
    intro a
    show eventProb (fun b : Ω => a = b) = _
    change Probability.avg (fun b : Ω => if a = b then (1 : ℝ) else 0) = _
    rw [Probability.avg_dite_indicator]
    have hfilter : ((Finset.univ : Finset Ω).filter fun b : Ω => a = b) = {a} := by
      ext b
      simp [eq_comm]
    rw [hfilter]
    simp
  rw [Probability.avg_eq_of_const hfib]
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
  unfold Probability.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Same-direction pair mass**: on
uniform ordered carrier-vertex pairs, the same-direction event has probability
exactly `1/#directions`.  Pushforward along the direction-pair sample (constant
fiber `|F|²` by the parallel-class-size-`|F|` fact
`carrierDirectionFiber_card_eq_cardF`), then the exact diagonal count. -/
theorem eventProb_carrierVertex_sameDirection_eq :
    eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
        PlowDimFixedCoreSection8CarrierVertex K F k =>
      PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1 =
        PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.2) =
      1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) := by
  classical
  -- the per-pair direction fiber is the product of two parallel classes
  have hfiberEquiv : ∀ dd : RepresentedHyperplaneDirection K F k ×
        RepresentedHyperplaneDirection K F k,
      {uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k //
        (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1,
          PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.2) =
            dd} ≃
        PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) dd.1 ×
          PlowDimFixedCoreSection8CarrierDirectionFiber (K := K) (F := F) (k := k) dd.2 :=
    fun dd =>
      { toFun := fun w => (⟨w.1.1, congrArg Prod.fst w.2⟩, ⟨w.1.2, congrArg Prod.snd w.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), by rw [p.1.2, p.2.2]⟩
        left_inv := fun w => rfl
        right_inv := fun p => rfl }
  have hfiber : ∀ dd : RepresentedHyperplaneDirection K F k ×
        RepresentedHyperplaneDirection K F k,
      Fintype.card
        {uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
            PlowDimFixedCoreSection8CarrierVertex K F k //
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1,
            PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.2) =
              dd} = Fintype.card F * Fintype.card F := by
    intro dd
    rw [Fintype.card_congr (hfiberEquiv dd), Fintype.card_prod,
      PlowDimFixedCoreSection8CarrierDirectionFiber.carrierDirectionFiber_card_eq_cardF
        (K := K) (F := F) (k := k) dd.1,
      PlowDimFixedCoreSection8CarrierDirectionFiber.carrierDirectionFiber_card_eq_cardF
        (K := K) (F := F) (k := k) dd.2]
  have : ∀ dd : RepresentedHyperplaneDirection K F k ×
        RepresentedHyperplaneDirection K F k,
      Nonempty
        {uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
            PlowDimFixedCoreSection8CarrierVertex K F k //
          (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1,
            PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.2) =
              dd} := fun dd =>
    Fintype.card_pos_iff.mp
      (by rw [hfiber dd]; exact Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hpush := eventProb_preimage_eq_eventProb_of_fiber_card_const
    (sample := fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
        PlowDimFixedCoreSection8CarrierVertex K F k =>
      (PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1,
        PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.2))
    (Fintype.card F * Fintype.card F) hfiber
    (fun dd : RepresentedHyperplaneDirection K F k ×
        RepresentedHyperplaneDirection K F k => dd.1 = dd.2)
  exact hpush.trans
    (goingUpEq5_eventProb_pair_diagonal (Ω := RepresentedHyperplaneDirection K F k))

omit [DecidableEq K] [DecidableEq F] [Fintype Kˣ] [Fintype Fˣ] in
/-- **Direction-count lower bound** (the
`1/|H| = 1/|K|` budget): `|K| ≤ #directions`.  The directions of the carrier
hyperplanes through a fixed codim-2 carrier `a₀` are pairwise distinct (equal
directions force equal-or-disjoint carriers, but all contain `a₀`), and there
are at least `|K|` such hyperplanes (`goingUpEq5_hdiag_field_le`). -/
theorem cardK_le_card_representedHyperplaneDirection (hk : 1 ≤ k) :
    (Fintype.card K : ℝ) ≤
      (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) := by
  classical
  obtain ⟨a₀⟩ :=
    plowDimFixedCoreSection8CodimTwoCarrier_nonempty (K := K) (F := F) (k := k)
  have hinj : Function.Injective
      (fun V : plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a₀ =>
        PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) V.1) := by
    intro V W h
    rcases PlowDimFixedCoreSection8CarrierVertex.carrier_eq_or_disjoint_of_direction_eq
        (K := K) (F := F) (k := k) h with heq | hdisj
    · exact Subtype.ext (Subtype.ext heq)
    · exfalso
      have hbase :
          (PlowDimFixedCoreSection8CodimTwoCarrier.representative
            (K := K) (F := F) (k := k) a₀).base ∈ a₀.1 := by
        rw [← PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative
          (K := K) (F := F) (k := k) a₀]
        exact SubfieldAffineFlat.base_mem_carrier _
      exact Set.disjoint_left.mp hdisj (V.2 hbase) (W.2 hbase)
  have hcard := Fintype.card_le_of_injective _ hinj
  exact (goingUpEq5_hdiag_field_le (K := K) (F := F) (k := k) hk a₀).trans
    (by exact_mod_cast hcard)

/-- **Numeric core 1**: in the going-up field regime
`|F| ≥ 2²⁰(k+1)d₀` (`hFq`), the eq.(5) scale satisfies `ε₀² ≤ 1/2¹⁹`. -/
theorem goingUpEq5_epsSq_le_of_hFq {k d0 : ℕ} {cF : ℝ} (hd0 : 1 ≤ d0)
    (hcF : ((1048576 * (k + 1) * d0 : ℕ) : ℝ) ≤ cF) :
    ((2 * k * d0 : ℕ) : ℝ) / cF ≤ 1 / 524288 := by
  have hposN : 0 < 1048576 * (k + 1) * d0 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos k)) hd0
  have hcFpos : (0 : ℝ) < cF := lt_of_lt_of_le (by exact_mod_cast hposN) hcF
  rw [div_le_div_iff₀ hcFpos (by norm_num : (0 : ℝ) < 524288)]
  have hN : ((2 * k * d0 : ℕ) : ℝ) * 524288 ≤ ((1048576 * (k + 1) * d0 : ℕ) : ℝ) := by
    have hmul : 2 * k * d0 * 524288 = 1048576 * k * d0 := by ring
    have hle : 1048576 * k * d0 ≤ 1048576 * (k + 1) * d0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (le_refl 1048576) (Nat.le_succ k)) (le_refl d0)
    exact_mod_cast hmul ▸ hle
  linarith

/-- **Numeric core 2**: `ε² ≤ 1/2¹⁹` and the cover budget `2 < cK·ε⁴`
(`hcoverBudget`) force `cK ≥ 4` (indeed `cK > 2³⁹`). -/
theorem goingUpEq5_four_le_of_eps_pow_budget {cK e : ℝ}
    (he2 : e ^ 2 ≤ 1 / 524288) (hcrit : 2 < cK * e ^ 4) :
    (4 : ℝ) ≤ cK := by
  have he2nn : (0 : ℝ) ≤ e ^ 2 := sq_nonneg e
  have he4nn : (0 : ℝ) ≤ e ^ 4 := by positivity
  have he4 : e ^ 4 ≤ (1 / 524288) ^ 2 := by nlinarith
  by_contra hlt
  push Not at hlt
  have hcK : (0 : ℝ) < cK := by nlinarith
  have h1 : cK * e ^ 4 ≤ cK * (1 / 524288) ^ 2 :=
    mul_le_mul_of_nonneg_left he4 (le_of_lt hcK)
  nlinarith

omit [DecidableEq F] [Fintype Fˣ] [DecidableEq K] [Fintype Kˣ] in
/-- **Prop 3.2 equal-or-parallel counting**:
on uniform ordered carrier-vertex pairs, the
degenerate (equal or disjoint/parallel) event has mass at most `1/4` once
`4 ≤ |K|`.  Both cases force equal directions
(`carrierVertex_direction_eq_of_disjoint`), the same-direction mass is exactly
`1/#directions` (`eventProb_carrierVertex_sameDirection_eq`), and
`#directions ≥ |K| ≥ 4` (`cardK_le_card_representedHyperplaneDirection`). -/
theorem goingUpEq5_equalOrDisjoint_le_quarter (hk : 2 ≤ k)
    (h4K : (4 : ℝ) ≤ (Fintype.card K : ℝ)) :
    eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
        PlowDimFixedCoreSection8CarrierVertex K F k =>
      uv.1 = uv.2 ∨ uv.1.1 ∩ uv.2.1 = ∅) ≤ 1 / 4 := by
  have hmono : eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
        PlowDimFixedCoreSection8CarrierVertex K F k =>
      uv.1 = uv.2 ∨ uv.1.1 ∩ uv.2.1 = ∅) ≤
      eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1 =
          PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.2) := by
    refine eventProb_mono ?_
    rintro uv (heq | hdisj)
    · rw [heq]
    · exact carrierVertex_direction_eq_of_disjoint (K := K) (F := F) (k := k) hdisj
  have hKdir :=
    cardK_le_card_representedHyperplaneDirection (K := K) (F := F) (k := k) (by omega)
  have h4dir : (4 : ℝ) ≤ (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) :=
    h4K.trans hKdir
  calc eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
        PlowDimFixedCoreSection8CarrierVertex K F k =>
      uv.1 = uv.2 ∨ uv.1.1 ∩ uv.2.1 = ∅) ≤
      eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        PlowDimFixedCoreSection8CarrierVertex.direction (K := K) (F := F) (k := k) uv.1 =
          PlowDimFixedCoreSection8CarrierVertex.direction
            (K := K) (F := F) (k := k) uv.2) := hmono
    _ = 1 / (Fintype.card (RepresentedHyperplaneDirection K F k) : ℝ) :=
        eventProb_carrierVertex_sameDirection_eq (K := K) (F := F) (k := k)
    _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4dir

end GoingUpEq5HList

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§8.2 intersection-line Schwartz–Zippel step** (`Pr[¬C ∧ X] ≤ d'/|F|`).  Reduces, via the
constant-fiber Fubini split over the codim-2 carrier point coordinate `Fin (k-1) → F`
(`GoingUpEq5Pair = Σ pair,
(Fin (k-1) → F)`), to a per-class difference Schwartz–Zippel on the intersection
line `a`.  Mirrors the `goingUpHyperplaneSystem_hSZ` pattern
(`avg_sigma_eq_avg_fiber_avg_of_fiber_card_const` + `avg_le_of_forall_le`).
The fiberwise SZ bound `hfiber` is a hypothesis. -/
theorem goingUpEq5_hSZ_of_fiber {k : ℕ} (hk : 2 ≤ k) {d' : ℕ}
    (consistentPair pointAgree : GoingUpEq5Pair K F k → Prop)
    (hfiber : ∀ p : PlowDimLemma81PairIncidence K F k,
      eventProb (fun x : Fin (k - 1) → F =>
          ¬ consistentPair ⟨p, x⟩ ∧ pointAgree ⟨p, x⟩) ≤
        ((d' : ℝ) / (Fintype.card F : ℝ))) :
    eventProb (fun pair : GoingUpEq5Pair K F k =>
        ¬ consistentPair pair ∧ pointAgree pair) ≤
      ((d' : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  have := plowDimLemma81PairIncidence_nonempty (K := K) (F := F) hk
  show eventProb (fun pair : Σ _p : PlowDimLemma81PairIncidence K F k, (Fin (k - 1) → F) =>
      ¬ consistentPair pair ∧ pointAgree pair) ≤ _
  rw [eventProb, avg_sigma_eq_avg_fiber_avg_of_fiber_card_const
    (Fintype.card (Fin (k - 1) → F)) (fun _ => rfl)]
  exact avg_le_of_forall_le _ hfiber

/-
=============================================================================
§8.2 eq.(5) Schwartz–Zippel fiber core (hSZ / hfiber).
Paper: Moshkovitz–Raz §8.2:
"x is uniform within s₁∩s₂ = a. By Schwartz–Zippel, Pr[X | ¬C] ≤ d/|F|."
=============================================================================
-/

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§8.2 distinct representatives.**  The two carrier *vertices* of an
eq.(5) pair are distinct (`plowDimLemma81Sa` datum `p.2.2.1`), hence so are their
represented-hyperplane indices: equal representatives would force equal carrier
sets (`carrier_representative`), contradicting vertex distinctness.  This is the
`i ≠ j` precondition the off-diagonal relation needs. -/
theorem eq5_repLeft_ne_repRight {k : ℕ}
    (p : PlowDimLemma81PairIncidence K F k) (x : Fin (k - 1) → F) :
    (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
        (pairLeftVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k)))
      ≠ (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
        (pairRightVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))) := by
  intro h
  apply p.2.2.1
  apply Subtype.ext
  have e1 := PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k)
    (pairLeftVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
  have e2 := PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k)
    (pairRightVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
  show (pairLeftVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k)).1
      = (pairRightVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k)).1
  rw [← e1, ← e2, h]

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§8.2 `¬C ⟹ ¬Consistent`.**  Event `C = (s₁,s₂) ∈ E_A` is exactly
`offDiagonalRelation Consistent (rep s₁) (rep s₂) = (rep s₁ ≠ rep s₂) ∧ Consistent`.
Since the representatives are always distinct (`eq5_repLeft_ne_repRight`), `¬C`
reduces to `¬ Consistent` (the off-diagonal mechanism, via
`not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne`):
the two local oracle polynomials disagree somewhere on `a = s₁∩s₂`
("¬C means A(s₁) ≠ A(s₂) on a"). -/
theorem eq5_notConsistent_of_notC {k : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (p : PlowDimLemma81PairIncidence K F k) (x : Fin (k - 1) → F)
    (hC : ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial ⟨p, x⟩) :
    ¬ plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
          (pairLeftVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k)))
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
          (pairRightVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))) := by
  rw [eq5ConsistentPair] at hC
  rw [not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
    (eq5_repLeft_ne_repRight (K := K) (F := F) p x)] at hC
  exact hC

/-- **§8.2 carrier-restriction datum.**
The two hyperplane oracles `A(s₁), A(s₂)`, restricted to the codim-2 intersection
carrier `a = s₁∩s₂`, as degree-`≤ d'` polynomials `PL, PR` over the
`(k-1)`-coordinate chart `Fin (k-1) → F` of `a`: `eval x PV` is *exactly* the
chart-inverting oracle value `vertexOracleValue PV (a.representative.point x)`.

Such `PV` exist: they are the affine restriction of
`localPolynomial (rep sᵢ)` along the chart composition
`a.representative.point` ↦ `(rep sᵢ).coordinateEquivCarrier.symm` (an affine map
between nested flats, `a ⊆ sᵢ`), so degree-preserving (`aeval_totalDegree_le`); they are
constructed in `goingUpEq5CarrierRestrictionOfLocalDeg`.  This is the §8.2 SZ geometry:
expressing the two oracle restrictions on the intersection line as `Fin (k-1)`-variable
polynomials. -/
structure GoingUpEq5CarrierRestriction {k : ℕ}
    (d' : ℕ)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (p : PlowDimLemma81PairIncidence K F k) where
  PL : MvPolynomial (Fin (k - 1)) F
  PR : MvPolynomial (Fin (k - 1)) F
  hPLdeg : PL.totalDegree ≤ d'
  hPRdeg : PR.totalDegree ≤ d'
  hPLeval : ∀ x : Fin (k - 1) → F,
    MvPolynomial.eval x PL = vertexOracleValue (K := K) (F := F) localPolynomial
      (pairLeftVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
      (pairAmbientPoint (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
      (pairAmbientPoint_mem_left (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
  hPReval : ∀ x : Fin (k - 1) → F,
    MvPolynomial.eval x PR = vertexOracleValue (K := K) (F := F) localPolynomial
      (pairRightVertex (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
      (pairAmbientPoint (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))
      (pairAmbientPoint_mem_right (K := K) (F := F) (⟨p, x⟩ : GoingUpEq5Pair K F k))

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§8.2 `¬C ⟹ PL ≠ PR` (the off-diagonal mechanism).**  From `¬C` (some `x`) get `¬Consistent`,
i.e. a witness ambient point `y ∈ carrier(rep s₁) ∩ carrier(rep s₂)` where the local values
differ.  Since those carriers are `s₁.1, s₂.1` with `s₁.1 ∩ s₂.1 = a.1`, the
witness lies on `a`, hence `y = a.representative.point w` for a chart parameter
`w`; the eval identities then give `eval w PL = A(s₁)(y) ≠ A(s₂)(y) = eval w PR`,
so `PL ≠ PR`.  This is the paper's "the two restrictions are distinct on a",
derived — not assumed. -/
theorem eq5_restriction_ne_of_notC {k : ℕ}
    {d' : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (p : PlowDimLemma81PairIncidence K F k)
    (R : GoingUpEq5CarrierRestriction (K := K) (F := F) (k := k) d' localPolynomial p)
    (hexists : ∃ x : Fin (k - 1) → F, ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial ⟨p, x⟩) :
    R.PL ≠ R.PR := by
  obtain ⟨x0, hC⟩ := hexists
  have hNC := eq5_notConsistent_of_notC (K := K) (F := F) localPolynomial p x0 hC
  rw [plowDimFixedCoreSection8Consistent] at hNC
  push Not at hNC
  obtain ⟨y, hyi, hyj, hyne⟩ := hNC
  set VL := pairLeftVertex (K := K) (F := F) (⟨p, x0⟩ : GoingUpEq5Pair K F k) with hVL
  set VR := pairRightVertex (K := K) (F := F) (⟨p, x0⟩ : GoingUpEq5Pair K F k) with hVR
  have hyiV : y ∈ VL.1 := by
    have := PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) VL
    rw [this] at hyi; exact hyi
  have hyjV : y ∈ VR.1 := by
    have := PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k) VR
    rw [this] at hyj; exact hyj
  have hinter : VL.1 ∩ VR.1 = (p.1).1 := p.2.2.2
  have hya : y ∈ (p.1).1 := by rw [← hinter]; exact ⟨hyiV, hyjV⟩
  have hyac : y ∈ (PlowDimFixedCoreSection8CodimTwoCarrier.representative
      (K := K) (F := F) (k := k) p.1).carrier := by
    rw [PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative (K := K) (F := F) (k := k) p.1]
    exact hya
  obtain ⟨w, _hw⟩ := ((PlowDimFixedCoreSection8CodimTwoCarrier.representative
    (K := K) (F := F) (k := k) p.1).mem_carrier_iff y).mp hyac
  intro hPLR
  apply hyne
  have hePL := R.hPLeval w
  have hePR := R.hPReval w
  have hL : MvPolynomial.eval w R.PL = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k)
      localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) VL) y hyi := by
    rw [hePL]; unfold vertexOracleValue; congr 1
  have hR2 : MvPolynomial.eval w R.PR = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k)
      localPolynomial (PlowDimFixedCoreSection8CarrierVertex.representative
        (K := K) (F := F) (k := k) VR) y hyj := by
    rw [hePR]; unfold vertexOracleValue; congr 1
  rw [← hL, ← hR2, hPLR]

omit [Fintype Fˣ] in
/-- **§8.2 per-class difference-Schwartz–Zippel fiber bound.**  For one eq.(5) pair-class `p`, with
the carrier restriction datum `R`:  `Pr_x[¬C ∧ X] ≤ d'/|F|`, `x` uniform on the carrier chart
`Fin (k-1) → F`. -/
theorem goingUpEq5_hfiber_of_restriction {k : ℕ}
    {d' : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : (Fin (k + 1) → F) → F)
    (p : PlowDimLemma81PairIncidence K F k)
    (R : GoingUpEq5CarrierRestriction (K := K) (F := F) (k := k) d' localPolynomial p) :
    eventProb (fun x : Fin (k - 1) → F =>
        ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial ⟨p, x⟩ ∧
          eq5PointAgree (K := K) (F := F) localPolynomial a ⟨p, x⟩) ≤
      ((d' : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  by_cases hexists : ∃ x : Fin (k - 1) → F,
      ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial ⟨p, x⟩
  · have hPLR : R.PL ≠ R.PR :=
      eq5_restriction_ne_of_notC (K := K) (F := F) localPolynomial p R hexists
    refine le_trans (eventProb_mono ?_)
      (agreement_eventProb_le_of_ne R.PR R.PL R.hPRdeg R.hPLdeg hPLR)
    intro x hx
    obtain ⟨_hnotC, hX⟩ := hx
    rw [eq5PointAgree] at hX
    rw [R.hPLeval x, R.hPReval x, hX.1, hX.2]
  · push Not at hexists
    have hempty : (fun x : Fin (k - 1) → F =>
        ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial ⟨p, x⟩ ∧
          eq5PointAgree (K := K) (F := F) localPolynomial a ⟨p, x⟩) = fun _ => False := by
      funext x
      simp only [eq_iff_iff, iff_false, not_and]
      intro hnotC
      exact absurd (hexists x) hnotC
    rw [hempty]
    have hz : eventProb (fun _ : Fin (k - 1) → F => False) = 0 := by simp [eventProb, Probability.avg]
    rw [hz]; positivity

omit [Fintype Fˣ] in
/-- **§8.2 full `hSZ` `Pr[¬C ∧ X] ≤ d'/|F|` from a carrier-restriction
datum family.**  Lifts the fiber bound across the eq.(5)
pair sample space via the constant-fiber step `goingUpEq5_hSZ_of_fiber`. -/
theorem goingUpEq5_hSZ_via_restriction {k : ℕ}
    {d' : ℕ} (hk : 2 ≤ k)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (a : (Fin (k + 1) → F) → F)
    (Rfam : ∀ p : PlowDimLemma81PairIncidence K F k,
      GoingUpEq5CarrierRestriction (K := K) (F := F) (k := k) d' localPolynomial p) :
    eventProb (fun pair : GoingUpEq5Pair K F k =>
        ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial pair ∧
          eq5PointAgree (K := K) (F := F) localPolynomial a pair) ≤
      ((d' : ℝ) / (Fintype.card F : ℝ)) := by
  refine goingUpEq5_hSZ_of_fiber hk
    (eq5ConsistentPair (K := K) (F := F) localPolynomial)
    (eq5PointAgree (K := K) (F := F) localPolynomial a) ?_
  intro p
  exact goingUpEq5_hfiber_of_restriction (K := K) (F := F) localPolynomial a p (Rfam p)

-- ============================================================================
-- §8.2 hSZ carrier-restriction family (Rfam).
-- Closes hSZ via goingUpEq5_hSZ_via_restriction.
-- The nested-dimension affine chart change (analogue of the
-- equal-dimension `chartChangePoly` in `PCP.MRLowDegree.Section8.Carrier.ChartChange`).
-- ============================================================================

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Base shift between a nested (smaller-dim) flat `t` and an ambient flat `r`
with `t.carrier ⊆ r.carrier` lies in `r`'s direction carrier. -/
theorem nestedBaseShift_mem {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier) :
    t.base - r.base ∈ r.directionCarrier :=
  r.sub_mem_directionCarrier_of_mem_carrier (hsub t.base_mem_carrier) r.base_mem_carrier

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Each `t`-direction basis vector lies in `r`'s direction carrier when
`t.carrier ⊆ r.carrier` (`t.point(single) ∈ t.carrier ⊆ r.carrier`). -/
theorem nestedTdir_mem {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier) (j' : Fin k') :
    t.directionVector (Pi.single j' 1) ∈ r.directionCarrier := by
  have h1 : t.point (Pi.single j' (1:F)) ∈ r.carrier := hsub (t.point_mem_carrier _)
  have hsubm := r.sub_mem_directionCarrier_of_mem_carrier h1 (hsub t.base_mem_carrier)
  rwa [t.point_sub_base _] at hsubm

open PCP.MRLowDegree.SubfieldAffineFlat
/-- The nested affine chart-change coordinate map `x ↦ coord_r (t.point x)`,
`t.carrier ⊆ r.carrier`, built from the `r`-direction coordinates of the base
shift and of `t`'s direction frame (the different-dimension analogue of
`SubfieldAffineFlat.chartMap`). -/
def nestedChartMap {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier)
    (x : Fin k' → F) : Fin k → F :=
  SubfieldAffineFlat.dirCoord r (nestedBaseShift_mem r t hsub) +
    ∑ j' : Fin k', x j' • SubfieldAffineFlat.dirCoord r (nestedTdir_mem r t hsub j')

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The nested chart map is affine: its `r`-direction is the carrier
displacement of `t.point x`. -/
theorem nestedChartMap_dir {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier) (x : Fin k' → F) :
    r.directionVector (nestedChartMap r t hsub x)
      = (t.base - r.base) + t.directionVector x := by
  unfold nestedChartMap
  rw [directionVector_add]
  congr 1
  · exact SubfieldAffineFlat.dirCoord_spec r _
  · have hsum : r.directionVector
          (∑ j' : Fin k', x j' • SubfieldAffineFlat.dirCoord r (nestedTdir_mem r t hsub j'))
        = ∑ j' : Fin k', x j' • t.directionVector (Pi.single j' (1 : F)) := by
      rw [show r.directionVector
              (∑ j' : Fin k', x j' • SubfieldAffineFlat.dirCoord r (nestedTdir_mem r t hsub j'))
            = SubfieldAffineFlat.dirVecₗ r
              (∑ j' : Fin k', x j' • SubfieldAffineFlat.dirCoord r (nestedTdir_mem r t hsub j'))
            from rfl, map_sum]
      exact Finset.sum_congr rfl
        (fun j' _ => by rw [map_smul, SubfieldAffineFlat.dirVecₗ_apply,
          SubfieldAffineFlat.dirCoord_spec r])
    rw [hsum]
    have hx : t.directionVector x
        = ∑ j' : Fin k', x j' • t.directionVector (Pi.single j' (1 : F)) := by
      conv_lhs => rw [SubfieldAffineFlat.coords_eq_sum_single x]
      rw [show t.directionVector (∑ j', x j' • Pi.single j' (1 : F))
            = SubfieldAffineFlat.dirVecₗ t (∑ j', x j' • Pi.single j' (1 : F)) from rfl, map_sum]
      exact Finset.sum_congr rfl
        (fun j' _ => by rw [map_smul, SubfieldAffineFlat.dirVecₗ_apply])
    rw [hx]

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [DecidableEq F] [Fintype Fˣ] [Fintype F] in
/-- The nested chart map computes the `r`-coordinate of the carrier point
`t.point x`. -/
theorem nestedChartMap_eq_coord {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier) (x : Fin k' → F) :
    nestedChartMap r t hsub x =
      r.coordinateEquivCarrier.symm ⟨t.point x, hsub (t.point_mem_carrier x)⟩ := by
  apply r.point_injective
  have hrhs : r.point (r.coordinateEquivCarrier.symm
      ⟨t.point x, hsub (t.point_mem_carrier x)⟩) = t.point x :=
    congrArg Subtype.val (r.coordinateEquivCarrier.apply_symm_apply
      ⟨t.point x, hsub (t.point_mem_carrier x)⟩)
  rw [hrhs]
  have hkey : r.point (nestedChartMap r t hsub x) - r.base = t.point x - r.base := by
    rw [point_sub_base, nestedChartMap_dir]; rw [point]; abel
  linear_combination (norm := abel) hkey

open PCP.MRLowDegree.SubfieldAffineFlat
/-- The degree-`≤ 1` coordinate polynomials of the nested affine chart change. -/
def nestedChartChangePoly {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier)
    (j : Fin k) : MvPolynomial (Fin k') F :=
  MvPolynomial.C (SubfieldAffineFlat.dirCoord r (nestedBaseShift_mem r t hsub) j) +
    ∑ j' : Fin k',
      MvPolynomial.C (SubfieldAffineFlat.dirCoord r (nestedTdir_mem r t hsub j') j) * MvPolynomial.X j'

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem nestedChartChangePoly_degree_le {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier) (j : Fin k) :
    (nestedChartChangePoly r t hsub j).totalDegree ≤ 1 := by
  unfold nestedChartChangePoly
  apply le_trans (MvPolynomial.totalDegree_add _ _)
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j' _
    apply le_trans (MvPolynomial.totalDegree_mul _ _); simp

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem nestedChartChangePoly_eval {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier) (x : Fin k' → F) (j : Fin k) :
    MvPolynomial.eval x (nestedChartChangePoly r t hsub j) =
      r.coordinateEquivCarrier.symm ⟨t.point x, hsub (t.point_mem_carrier x)⟩ j := by
  rw [← nestedChartMap_eq_coord r t hsub x]
  unfold nestedChartChangePoly nestedChartMap
  simp only [map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_mul, MvPolynomial.eval_X]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j' _; ring

open PCP.MRLowDegree.SubfieldAffineFlat
/-- Pull a degree-`≤ d` decoder on `r` to the `(k')`-chart of the nested flat `t`. -/
def nestedPull {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier)
    (decoder : MvPolynomial (Fin k) F) : MvPolynomial (Fin k') F :=
  MvPolynomial.aeval (nestedChartChangePoly r t hsub) decoder

open PCP.MRLowDegree.SubfieldAffineFlat
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Nested affine chart change does not increase total degree. -/
theorem nestedPull_totalDegree_le {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier)
    (decoder : MvPolynomial (Fin k) F) {d : ℕ} (hdec : decoder.totalDegree ≤ d) :
    (nestedPull r t hsub decoder).totalDegree ≤ d :=
  le_trans
    (totalDegree_aeval_le_of_totalDegree_le_one (nestedChartChangePoly r t hsub)
      (nestedChartChangePoly_degree_le r t hsub) decoder) hdec

open PCP.MRLowDegree.SubfieldAffineFlat Codes.ReedMuller Probability PCP.MRLowDegree.ReedMuller Codes
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The nested pull evaluates the decoder at the `r`-coordinate of the shared
nested carrier point `t.point x`. -/
theorem nestedPull_eval {k' m : ℕ} (r : SubfieldAffineFlat K F k m)
    (t : SubfieldAffineFlat K F k' m) (hsub : t.carrier ⊆ r.carrier)
    (decoder : MvPolynomial (Fin k) F) (x : Fin k' → F) :
    MvPolynomial.eval x (nestedPull r t hsub decoder) =
      MvPolynomial.eval
        (r.coordinateEquivCarrier.symm ⟨t.point x, hsub (t.point_mem_carrier x)⟩) decoder := by
  unfold nestedPull
  rw [show MvPolynomial.eval x (MvPolynomial.aeval (nestedChartChangePoly r t hsub) decoder)
        = MvPolynomial.eval (fun j => MvPolynomial.eval x (nestedChartChangePoly r t hsub j)) decoder by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left (MvPolynomial.eval x)]
      congr 1; ext1 a; simp]
  apply congrArg (fun pt : Fin k → F => MvPolynomial.eval pt decoder)
  funext j
  exact nestedChartChangePoly_eval r t hsub x j

/-- **§8.2 carrier-restriction datum for one eq.(5) pair.**
`PL`/`PR` are the nested affine restrictions
(`nestedPull`) of the two super-hyperplane local decoders `A(s₁)`/`A(s₂)` to the
`(k-1)`-chart of the codim-2 carrier `a = s₁∩s₂`.  Degree `≤ d'` is preserved by
the affine pullback; the eval identity is `vertexOracleValue`. -/
def goingUpEq5CarrierRestrictionOfLocalDeg
    {d' : ℕ}
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ d')
    (p : PlowDimLemma81PairIncidence K F k) :
    GoingUpEq5CarrierRestriction (K := K) (F := F) (k := k) d' localPolynomial p := by
  classical
  set aRep := PlowDimFixedCoreSection8CodimTwoCarrier.representative (K := K) (F := F) (k := k) p.1
    with haRep
  set iL := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) (p.2.1.1)
    with hiL
  set iR := PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) (p.2.1.2)
    with hiR
  set hL := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) iL with hhL
  set hR := plowDimFixedCoreSection8Hyperplane (K := K) (F := F) iR with hhR
  have hinter : (p.2.1.1).1 ∩ (p.2.1.2).1 = (p.1).1 := p.2.2.2
  have hsubL : aRep.carrier ⊆ hL.carrier := by
    rw [haRep, PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative]
    rw [hhL, hiL, PlowDimFixedCoreSection8CarrierVertex.carrier_representative]
    intro x hx; rw [← hinter] at hx; exact hx.1
  have hsubR : aRep.carrier ⊆ hR.carrier := by
    rw [haRep, PlowDimFixedCoreSection8CodimTwoCarrier.carrier_representative]
    rw [hhR, hiR, PlowDimFixedCoreSection8CarrierVertex.carrier_representative]
    intro x hx; rw [← hinter] at hx; exact hx.2
  refine
    { PL := nestedPull hL aRep hsubL (localPolynomial iL)
      PR := nestedPull hR aRep hsubR (localPolynomial iR)
      hPLdeg := nestedPull_totalDegree_le hL aRep hsubL (localPolynomial iL) (hdeg iL)
      hPRdeg := nestedPull_totalDegree_le hR aRep hsubR (localPolynomial iR) (hdeg iR)
      hPLeval := ?_
      hPReval := ?_ }
  · intro w
    rw [nestedPull_eval]
    unfold vertexOracleValue plowDimFixedCoreSection8LocalValue
    congr 1
  · intro w
    rw [nestedPull_eval]
    unfold vertexOracleValue plowDimFixedCoreSection8LocalValue
    congr 1

omit [Fintype Fˣ] in
/-- **§8.2 full `hSZ` `Pr[¬C ∧ X] ≤ d'/|F|` from the local-decoder degree bound.**  The
per-pair carrier-restriction family is built by the nested affine chart change
(`goingUpEq5CarrierRestrictionOfLocalDeg`), so `hSZ` follows from
`goingUpEq5_hSZ_via_restriction`. -/
theorem goingUpEq5_hSZ_of_localDeg
    {d' : ℕ} (hk : 2 ≤ k)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ d')
    (a : (Fin (k + 1) → F) → F) :
    eventProb (fun pair : GoingUpEq5Pair K F k =>
        ¬ eq5ConsistentPair (K := K) (F := F) localPolynomial pair ∧
          eq5PointAgree (K := K) (F := F) localPolynomial a pair) ≤
      ((d' : ℝ) / (Fintype.card F : ℝ)) :=
  goingUpEq5_hSZ_via_restriction (K := K) (F := F) hk localPolynomial a
    (goingUpEq5CarrierRestrictionOfLocalDeg (K := K) (F := F) localPolynomial hdeg)

-- ============================================================================
-- §7.2 partition witness `L` (Lemma 7.2) — the
-- construction: Lemma 7.1 almost-transitivity at
-- ε_AT = 1/|K| + (k·d0)/|F| ≤ ε₀² feeds the Raz–Safra deletion process
-- (`exists_componentGraphPartitionResult_of_almostTransitive`) at α := ε₀,
-- whose final components are the §7.4 clusters at threshold t = 4·ε₀.
-- ============================================================================

/-- **Numeric step (Lemma 7.1 → 7.2 budget).**  In the regime
`0 ≤ r ≤ 1`, `0 < κ`, `2 < κ·r²` (the §6.3 cover budget at `r = ε₀²`), the
Lemma 7.1 almost-transitivity error `1/κ + r/2` is at most `r = ε₀² = α²`:
`1/κ < r²/2 ≤ r/2`. -/
theorem goingUpSection74_ATError_le {r κ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hκ : 0 < κ) (hbudget : 2 < κ * r ^ (2 : ℕ)) :
    1 / κ + r / 2 ≤ r := by
  have hinv : 1 / κ < r ^ 2 / 2 := by
    rw [div_lt_div_iff₀ hκ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  nlinarith

/-- **Numeric step (§7.3 clique threshold vs large-part threshold).**
The §7.3 density threshold `r + 1/κ = ε₀² + 1/|K|` is strictly below the
large-part threshold `4·ε₀` (2.6× headroom):
`ε₀² ≤ ε₀` and `1/|K| < ε₀⁴/2 ≤ ε₀/2`. -/
theorem goingUpSection74_threshold_lt {r κ ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
    (hsq : ε ^ 2 = r) (hκ : 0 < κ) (hbudget : 2 < κ * r ^ (2 : ℕ)) :
    r + 1 / κ < 4 * ε := by
  have hr_le : r ≤ ε := by nlinarith
  have hcube : ε ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) hε1
  have hr2_le : r ^ 2 ≤ ε := by
    have hpow : r ^ 2 = ε * ε ^ 3 := by rw [← hsq]; ring
    rw [hpow]
    nlinarith
  have hinv : 1 / κ < r ^ 2 / 2 := by
    rw [div_lt_div_iff₀ hκ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

/-- **Fiber mass to cardinality for the §7.2 partition.**  If a part has
`partMass ≥ t`, then any finset enumerating its fiber has at least `t·|V|`
elements.  Stated against an abstract fiber finset `c` (with its defining
membership property) to stay independent of `Decidable` instance choices. -/
theorem le_filter_card_of_le_partMass {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    (part : V → ι) (i : ι) (c : Finset V)
    (hc : ∀ v : V, v ∈ c ↔ part v = i) {t : ℝ}
    (ht : t ≤ partMass part i) :
    t * (Fintype.card V : ℝ) ≤ (c.card : ℝ) := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmass : partMass part i = (c.card : ℝ) / (Fintype.card V : ℝ) := by
    unfold partMass eventProb
    rw [@Probability.avg_dite_indicator V _ _ _ (Classical.decPred _)]
    congr 2
    apply congrArg Finset.card
    ext v
    simp [hc v]
  rw [hmass] at ht
  calc t * (Fintype.card V : ℝ)
      ≤ ((c.card : ℝ) / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right ht (le_of_lt hpos)
    _ = (c.card : ℝ) := div_mul_cancel₀ _ (ne_of_gt hpos)

/-- **§7.2 partition failure bound from the bundled partition result**.
The `good_pair_bound` field of
`ComponentGraphPartitionResult` is exactly the complement of the
`partitionFailure` event at the component partition, so
`Pr[partitionFailure] ≤ 5α`. -/
theorem eventProb_partitionFailure_le_of_partitionResult
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {E₀ Efinal : V → V → Prop} {α : ℝ}
    (R : ComponentGraphPartitionResult E₀ Efinal α) :
    eventProb (partitionFailure (V := V) (ι := Finset V) E₀ (graphComponentPart Efinal)) ≤
      5 * α := by
  classical
  have hgood := R.good_pair_bound
  have hnot :
      eventProb (fun uv : V × V => ¬ nonedgeOrSameComponent E₀ Efinal uv) =
        1 - eventProb (nonedgeOrSameComponent E₀ Efinal) :=
    eventProb_not_eq_one_sub (Ω := V × V) (nonedgeOrSameComponent E₀ Efinal)
  have hevent :
      (fun uv : V × V => ¬ nonedgeOrSameComponent E₀ Efinal uv) =
        partitionFailure (V := V) (ι := Finset V) E₀ (graphComponentPart Efinal) := by
    funext uv
    apply propext
    simp [nonedgeOrSameComponent, partitionFailure, not_or]
  rw [hevent] at hnot
  linarith

/-- **§7.2 partition cover at the large-part threshold, on uniform ordered pairs**.
Stated separately for the eq.(5) `hcoverMass` proof: the partition `good_pair_bound` (loss `5α`)
transported through the same-non-large-part loss (`≤ t`, `eventProb_sameNonlargePart_le`) gives
`Pr[nonedgeOrSameLargePart] ≥ 1 − (5α + t)` at any threshold `t ≥ 0` for the
component partition `graphComponentPart Efinal`.  At the constants
(`α = ε₀`, `t = 4ε₀`) the loss is `9ε₀ ≤ 16ε₀`, leaving `7ε₀` of slack for the
Prop 3.2 nondegenerate-pair conditioning onto the eq.(5) marginal. -/
theorem eventProb_nonedgeOrSameLargePart_of_partitionResult
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {E₀ Efinal : V → V → Prop} {α t : ℝ} (ht : 0 ≤ t)
    (R : ComponentGraphPartitionResult E₀ Efinal α) :
    1 - (5 * α + t) ≤
      eventProb (nonedgeOrSameLargePart (V := V) (ι := Finset V) E₀
        (graphComponentPart Efinal) t) := by
  classical
  exact eventProb_nonedgeOrSameLargePart_ge E₀ (graphComponentPart Efinal) ht
    (eventProb_partitionFailure_le_of_partitionResult R)

omit [Fintype Fˣ] in
/-- **Lemma 7.1 almost-transitivity at `2 ≤ k`**.
Wrapper of `Section8.CoreA.almostTransitive_offDiagonalRelation_any` (stated at
`k = n + 2`) for an arbitrary `2 ≤ k`: the §8 off-diagonal consistency graph of
the local decoders is `(1/|K| + d/|F|)`-almost-transitive. -/
theorem goingUpSection74_almostTransitive {k d : ℕ} (hk : 2 ≤ k)
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
      (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  exact Section8.CoreA.almostTransitive_offDiagonalRelation_any
    (K := K) (F := F) (n := n) (d := d) hsame hdeg

omit [Fintype Fˣ] in
/-- **§7.2 partition witness `L` + uniform-pair cover (Lemmas 7.1–7.3).**  Constructs the §7.4 list
datum `GoingUpSection74List` at the large-part threshold `t = 4·ε₀`:

* Lemma 7.1 (`goingUpSection74_almostTransitive`): the §8 consistency graph is
  `ε_AT`-almost-transitive with `ε_AT = 1/|K| + (k·d0)/|F| ≤ ε₀² = α²`
  (`goingUpSection74_ATError_le`, from the §6.3 cover budget);
* Lemma 7.2 (`exists_componentGraphPartitionResult_of_almostTransitive` at
  `α := ε₀`): the Raz–Safra deletion process yields a final component partition
  whose components are cliques and whose failure mass is `≤ 5ε₀`;
* Lemma 7.3 threshold (`goingUpSection74_threshold_lt`): a `4ε₀`-large part has
  fiber cardinality `> (2(k·d0)/|F| + 1/|K|)·|V|`, so
  `largeClique_to_polynomial` applies to every large part (through the structure's
  derived `candidate`);
* the second component is the uniform-pair cover
  `Pr[nonedgeOrSameLargePart E_A L.part (4ε₀)] ≥ 1 − 9ε₀` for this `L.part`
  (`eventProb_nonedgeOrSameLargePart_of_partitionResult`), the §7.2 input of
  the eq.(5) `hcoverMass` Prop 3.2 transport (`9ε₀ + 7ε₀`-slack
  budget vs the `16ε₀` datum scale). -/
theorem exists_goingUpSection74List_cover {k d0 : ℕ} (hk : 2 ≤ k)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    (hlocalDeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (hcoverBudget : 2 < (Fintype.card K : ℝ) *
      (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (2 : ℕ))
    (hFcard : 2 * (k * d0) < Fintype.card F) :
    ∃ L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial (k * d0)
        (4 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))),
      1 - 9 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        eventProb (nonedgeOrSameLargePart
          (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
            localPolynomial)
          L.part (4 * Real.sqrt (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)))) := by
  classical
  set r : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hr
  set ε₀ : ℝ := Real.sqrt r with hε₀
  have hr_nn : (0 : ℝ) ≤ r := by rw [hr]; positivity
  have hε_pos : 0 < ε₀ :=
    goingUpEq5_eps_pos_of_coverBudget (K := K) (F := F) (k := k) (d0 := d0) hcoverBudget
  have hsq : ε₀ ^ 2 = r := Real.sq_sqrt hr_nn
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr_le_one : r ≤ 1 := by
    rw [hr, div_le_one hFpos]
    have h2 : 2 * k * d0 < Fintype.card F := by rw [mul_assoc]; exact hFcard
    exact_mod_cast Nat.le_of_lt h2
  have hε_le_one : ε₀ ≤ 1 := by rw [hε₀]; exact Real.sqrt_le_one.mpr hr_le_one
  -- Lemma 7.1: almost-transitivity at ε_AT = 1/|K| + (k·d0)/|F|.
  have hAT := goingUpSection74_almostTransitive (K := K) (F := F) hk localPolynomial
    hsame hlocalDeg
  -- ε_AT ≤ ε₀² = α² (1/|K| < ε₀⁴/2, (k·d0)/|F| = ε₀²/2).
  have hhalf : ((k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) = r / 2 := by
    rw [hr]; push_cast; ring
  have hε_le : 1 / (Fintype.card K : ℝ) + ((k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      ε₀ ^ (2 : ℕ) := by
    rw [hhalf, hsq]
    exact goingUpSection74_ATError_le hr_nn hr_le_one hKpos hcoverBudget
  -- Lemma 7.2: the Raz–Safra deletion process at α := ε₀.
  have : DecidableEq (PlowDimRepresentedHyperplaneIndex K F k) := Classical.decEq _
  obtain ⟨Efinal, -, R⟩ :=
    FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := PlowDimRepresentedHyperplaneIndex K F k)
      (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
      (α := ε₀) hAT
      (graphSymmetric_plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
        localPolynomial)
      (graphAdjLoopless_plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
        localPolynomial)
      (le_of_lt hε_pos) hε_le
  -- §7.4 list fields at threshold t = 4ε₀.
  have hmem' : ∀ i ∈ largePartFinset (graphComponentPart Efinal) (4 * ε₀),
      ∀ v, graphComponentPart Efinal v = i →
        v ∈ (Finset.univ.filter fun v => graphComponentPart Efinal v = i) := by
    intro i _hi v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  have hclique' : ∀ i ∈ largePartFinset (graphComponentPart Efinal) (4 * ε₀),
      ∀ s ∈ (Finset.univ.filter fun v => graphComponentPart Efinal v = i),
        ∀ u ∈ (Finset.univ.filter fun v => graphComponentPart Efinal v = i), s ≠ u →
          plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k)
            localPolynomial s u := by
    intro i _hi s hs u hu hne
    have hps : graphComponentPart Efinal s = i := by
      simpa using (Finset.mem_filter.mp hs).2
    have hpu : graphComponentPart Efinal u = i := by
      simpa using (Finset.mem_filter.mp hu).2
    have hadj := R.clique s u (hps.trans hpu.symm) (Ne.symm hne)
    rcases hadj with h | h
    · exact h.2
    · exact plowDimFixedCoreSection8Consistent_symm (K := K) (F := F) (k := k) h.2
  have hlarge' : ∀ i ∈ largePartFinset (graphComponentPart Efinal) (4 * ε₀),
      (((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        ((Finset.univ.filter fun v => graphComponentPart Efinal v = i).card : ℝ) := by
    intro i hi
    have hmass : 4 * ε₀ ≤ partMass (graphComponentPart Efinal) i :=
      (Finset.mem_filter.mp hi).2
    have hthr : r + 1 / (Fintype.card K : ℝ) < 4 * ε₀ :=
      goingUpSection74_threshold_lt hε_pos hε_le_one hsq hKpos hcoverBudget
    have hVpos : (0 : ℝ) < (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard := le_filter_card_of_le_partMass (graphComponentPart Efinal) i
      (Finset.univ.filter fun v => graphComponentPart Efinal v = i)
      (fun v => by simp) hmass
    have hcast : ((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) = r := by
      rw [hr]; push_cast; ring
    rw [hcast]
    calc (r + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ)
        < (4 * ε₀) * (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) :=
          mul_lt_mul_of_pos_right hthr hVpos
      _ ≤ _ := hcard
  -- the §7.2 uniform-pair cover at threshold 4ε₀ (loss 5ε₀ + 4ε₀ = 9ε₀).
  have hcover : 1 - 9 * ε₀ ≤
      eventProb (nonedgeOrSameLargePart
        (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
          localPolynomial)
        (graphComponentPart Efinal) (4 * ε₀)) := by
    have hge := eventProb_nonedgeOrSameLargePart_of_partitionResult
      (V := PlowDimRepresentedHyperplaneIndex K F k)
      (t := 4 * ε₀) (by positivity) R
    linarith
  exact ⟨{ ι := Finset (PlowDimRepresentedHyperplaneIndex K F k)
           part := graphComponentPart Efinal
           cluster := fun i => Finset.univ.filter fun v => graphComponentPart Efinal v = i
           hsame := hsame
           hdeg := hlocalDeg
           hk1 := by omega
           hmem := hmem'
           hclique := hclique'
           hlarge := hlarge' }, hcover⟩

omit [DecidableEq F] [Fintype Fˣ] in
/-- **Carrier-congruence of the raw §8 consistency relation**.
Under the carrier-determination datum `hsame`, the
raw pointwise consistency `plowDimFixedCoreSection8Consistent` depends only on
the ambient carriers of the two representations: replacing each side by any
representation of the same carrier preserves consistency.  This is the
transfer step for the carrier-vertex lift of the §7.2 partition. -/
theorem plowDimFixedCoreSection8Consistent_congr_carrier {k : ℕ}
    {localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    {i i' j j' : PlowDimRepresentedHyperplaneIndex K F k}
    (hi : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i').carrier)
    (hj : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier =
      (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j').carrier)
    (h : plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial i j) :
    plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k) localPolynomial i' j' := by
  intro x hxi' hxj'
  have hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i).carrier := by
    rw [hi]; exact hxi'
  have hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) j).carrier := by
    rw [hj]; exact hxj'
  calc plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial i' x hxi'
      = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial i x hxi :=
        (hsame i i' hi x hxi hxi').symm
    _ = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial j x hxj :=
        h x hxi hxj
    _ = plowDimFixedCoreSection8LocalValue (K := K) (F := F) (k := k) localPolynomial j' x hxj' :=
        hsame j j' hj x hxj hxj'

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§4 Prop 4.1 at the carrier-vertex projection**.
Every hyperplane carrier is described by the same positive number `T`
of represented indices: the `ofIndex`-fiber of a carrier vertex is in
bijection with the carrier-equal frames of any representative flat, whose
count is the Prop 4.1 frame multiplicity constant
(`SubfieldAffineFlat.exists_frameMultiplicity_const`). -/
theorem exists_carrierVertexRepresentationFiber_card_const {k : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)] :
    ∃ T : ℕ, 0 < T ∧
      ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
        Fintype.card {i : PlowDimRepresentedHyperplaneIndex K F k //
          PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} =
          T := by
  classical
  obtain ⟨T, hT⟩ :=
    SubfieldAffineFlat.exists_frameMultiplicity_const (K := K) (F := F) k (k + 1)
  have hcard : ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
      Fintype.card {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} =
        T := by
    intro V
    have hVcar := PlowDimFixedCoreSection8CarrierVertex.carrier_representative
      (K := K) (F := F) (k := k) V
    -- the `ofIndex`-fiber is the set of carrier-equal frames of the representative.
    let e : {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} ≃
        {r : SubfieldAffineFlat K F k (k + 1) //
          r.carrier = (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := k) V)).carrier} :=
      { toFun := fun i =>
          ⟨plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i.1, by
            have h1 : (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) i.1).carrier =
                V.1 := congrArg Subtype.val i.2
            rw [h1, hVcar]⟩
        invFun := fun r =>
          ⟨plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) r.1, by
            have hsymm : plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) r.1) =
                  r.1 :=
              (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F)
                (k := k)).symm_apply_apply r.1
            apply Subtype.ext
            show (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
              (plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F) (k := k) r.1)).carrier =
                V.1
            rw [hsymm, r.2, hVcar]⟩
        left_inv := fun i => Subtype.ext
          ((plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F)
            (k := k)).apply_symm_apply i.1)
        right_inv := fun r => Subtype.ext
          ((plowDimRepresentedHyperplaneEquivIndex (K := K) (F := F)
            (k := k)).symm_apply_apply r.1) }
    let : Fintype {r : SubfieldAffineFlat K F k (k + 1) //
        r.carrier = (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) V)).carrier} :=
      SubfieldAffineFlat.frameRepresentationsFintype (K := K) (F := F) _
    exact (Fintype.card_congr e).trans (hT _)
  refine ⟨T, ?_, hcard⟩
  obtain ⟨i0⟩ := ‹Nonempty (PlowDimRepresentedHyperplaneIndex K F k)›
  have h0 := hcard (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i0)
  rw [← h0]
  exact Fintype.card_pos_iff.mpr ⟨⟨i0, rfl⟩⟩

omit [DecidableEq F] [Fintype Fˣ] in
/-- **§4 Prop 4.1 uniform pushforward along the carrier-vertex projection.**
The `ofIndex`-fibers all have the same positive cardinality
(`exists_carrierVertexRepresentationFiber_card_const`), so the uniform
distribution on represented indices pushes forward to the uniform distribution
on carrier vertices.  This is the transport that converts every third-vertex /
part-mass average between the representation and carrier levels. -/
theorem eventProb_comp_carrierVertexOfIndex_eq {k : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (E : PlowDimFixedCoreSection8CarrierVertex K F k → Prop) :
    eventProb (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        E (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i)) =
      eventProb E := by
  classical
  obtain ⟨T, -, hT⟩ :=
    exists_carrierVertexRepresentationFiber_card_const (K := K) (F := F) (k := k)
  have : Nonempty (PlowDimFixedCoreSection8CarrierVertex K F k) :=
    ⟨PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)
      (Classical.arbitrary _)⟩
  have : ∀ V : PlowDimFixedCoreSection8CarrierVertex K F k,
      Nonempty {i : PlowDimRepresentedHyperplaneIndex K F k //
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i = V} :=
    fun V =>
      ⟨⟨PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V,
        PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative
          (K := K) (F := F) (k := k) V⟩⟩
  exact eventProb_preimage_eq_eventProb_of_fiber_card_const
    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)) T hT E

omit [DecidableEq F] [Fintype Fˣ] in
/-- Part masses of a carrier-vertex partition agree when measured on uniform
represented indices or on uniform carrier vertices (Prop 4.1 fiber transport,
special case of `eventProb_comp_carrierVertexOfIndex_eq`). -/
theorem partMass_comp_carrierVertexOfIndex_eq {k : ℕ}
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    {ι : Type*} [Fintype ι]
    (g : PlowDimFixedCoreSection8CarrierVertex K F k → ι) (c : ι) :
    partMass (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        g (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i)) c =
      partMass g c :=
  eventProb_comp_carrierVertexOfIndex_eq (K := K) (F := F) (k := k)
    (fun V => g V = c)

/-- `partMass` is invariant under relabeling the parts by an equivalence. -/
theorem partMass_comp_equiv {V ι κ : Type*} [Fintype V] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (g : V → ι) (c : ι) :
    partMass (fun v => e (g v)) (e c) = partMass g c := by
  unfold partMass
  exact congrArg eventProb (funext fun v => propext (Equiv.apply_eq_iff_eq e))

omit [Fintype Fˣ] in
/-- **Lemma 7.1 almost-transitivity at the carrier-vertex level**.  The §7.1 vertex set is
the set of hyperplanes themselves (carriers), so the third-vertex average runs over carrier
vertices.  The lift from the representation-level Lemma 7.1
(`goingUpSection74_almostTransitive`) is not pointwise: the common-neighbor
average is pulled back along `ofIndex` (constant Prop 4.1 fibers,
`eventProb_comp_carrierVertexOfIndex_eq`) and then included into the
representation-level common-neighbor event using carrier-congruence of
consistency (`plowDimFixedCoreSection8Consistent_congr_carrier`). -/
theorem goingUpSection74_almostTransitive_CV {k d : ℕ} (hk : 2 ≤ k)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ d) :
    AlmostTransitive
      (fun U V : PlowDimFixedCoreSection8CarrierVertex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))
      (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  intro U V hUV hnE
  have hAT := goingUpSection74_almostTransitive (K := K) (F := F) hk localPolynomial hsame hdeg
  have hrep_ne :
      PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U ≠
        PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V := by
    intro h
    apply hUV
    have h2 := congrArg
      (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)) h
    rwa [PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative,
      PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative] at h2
  -- pull the carrier-level third-vertex average back to represented indices
  -- (Prop 4.1 constant fibers).
  have hkey : commonNeighborProb
      (fun U V : PlowDimFixedCoreSection8CarrierVertex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))
      U V =
      eventProb (fun w : PlowDimRepresentedHyperplaneIndex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) w)) ∧
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) w))
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)) :=
    (eventProb_comp_carrierVertexOfIndex_eq (K := K) (F := F) (k := k)
      (fun W : PlowDimFixedCoreSection8CarrierVertex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) W) ∧
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) W)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) V))).symm
  rw [hkey]
  -- include the pulled-back event into the representation-level common-neighbor
  -- event (the de-duplication of same-carrier representations).
  refine le_trans (eventProb_mono ?_)
    (hAT (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
      (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)
      hrep_ne hnE)
  rintro w ⟨⟨hne1, hc1⟩, hne2, hc2⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro hwe
    exact hne1 (by
      rw [← hwe, PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative])
  · exact plowDimFixedCoreSection8Consistent_congr_carrier (K := K) (F := F) (k := k)
      hsame rfl
      (PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) w)) hc1
  · intro hwe
    exact hne2 (by
      rw [hwe, PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative])
  · exact plowDimFixedCoreSection8Consistent_congr_carrier (K := K) (F := F) (k := k)
      hsame
      (PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k)
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) w)) rfl hc2

omit [Fintype Fˣ] in
/-- **§7.2 partition witness with the cover at the carrier-vertex level.**
Same witness type as
`exists_goingUpSection74List_cover`, but the §7.2 cover is stated on
uniform ordered carrier-vertex pairs evaluated at `representative` — exactly
the `hunif` input of `goingUpEq5_hcoverMass_of_uniformCover_budget`.

The Idx-level cover does not transfer to this
statement for the same witness (`representative` is an injective section
`CarrierVertex ↪ Idx`, and the partition event of the Idx-level witness need
not be carrier-invariant), so the Raz–Safra deletion process
(`exists_componentGraphPartitionResult_of_almostTransitive`) is re-run
natively at `V := PlowDimFixedCoreSection8CarrierVertex K F k` with
`E_CV U V := E_A (representative U) (representative V)`:

* Lemma 7.1 at CV (`goingUpSection74_almostTransitive_CV`): not a pointwise
  lift — the third-vertex average is pulled back along `ofIndex` (constant
  Prop 4.1 fibers, `eventProb_comp_carrierVertexOfIndex_eq`) and included into
  the Idx-level common-neighbor event by carrier-congruence of consistency;
* the §7.4 fields live at the Idx level for
  `part := enumerate ∘ graphComponentPart Efinal_CV ∘ ofIndex` (the `Type 0`
  enumeration `Fintype.equivFin` of the CV components): `hclique` upgrades
  clique-adjacency of the two chosen representatives to each pair of cluster
  members (same-carrier members via `hsame`, distinct-carrier members via
  `plowDimFixedCoreSection8Consistent_congr_carrier`), `hlarge` is the
  verbatim Idx-level threshold count;
* the CV-uniform cover at budget `9ε₀ = 5ε₀ + 4ε₀` is the CV
  partition `good_pair_bound` transported through the same-non-large-part loss
  (`eventProb_nonedgeOrSameLargePart_of_partitionResult`), with the part-mass
  bookkeeping moved between the Idx- and CV-uniform measures by the Prop 4.1
  fiber transport (`partMass_comp_carrierVertexOfIndex_eq`). -/
theorem exists_goingUpSection74List_coverCV {k d0 : ℕ} (hk : 2 ≤ k)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    (hlocalDeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    ∃ L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial (k * d0)
        (4 * goingUpCoverRadius K F k d0),
      1 - 9 * goingUpCoverRadius K F k d0 ≤
        eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
            PlowDimFixedCoreSection8CarrierVertex K F k =>
          nonedgeOrSameLargePart
            (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
              localPolynomial)
            L.part (4 * goingUpCoverRadius K F k d0)
            (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := k) uv.1,
              PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := k) uv.2)) := by
  classical
  set r : ℝ := ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) with hr
  -- `ε₀` is the `|F|`-independent cover radius `ρ`, not the Schwartz–Zippel radius `√r`;
  -- the deletion-process radius, the §7.4 threshold and the cover budget below all use `ρ`.
  set ε₀ : ℝ := goingUpCoverRadius K F k d0 with hε₀
  have hr_nn : (0 : ℝ) ≤ r := by rw [hr]; positivity
  have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hε_pos : 0 < ε₀ := goingUpCoverRadius_pos K F k d0
  have hε_le_one : ε₀ ≤ 1 := goingUpCoverRadius_le_one K F hK hFq
  have hcrit : 2 < (Fintype.card K : ℝ) * ε₀ ^ (4 : ℕ) := goingUpCoverBudget_of_cardK K F k d0
  have hcrit4 : 2 < (Fintype.card K : ℝ) * (ε₀ ^ (2 : ℕ)) ^ (2 : ℕ) := by
    have heq : (ε₀ ^ (2 : ℕ)) ^ (2 : ℕ) = ε₀ ^ (4 : ℕ) := by ring
    rw [heq]; exact hcrit
  -- `r ≤ ε₀²`: the Schwartz–Zippel radius `√r` is dominated by `ε₀`.
  have hr_le_ε0sq : r ≤ ε₀ ^ (2 : ℕ) := by
    have hstep : Real.sqrt r ≤ ε₀ := by
      rw [hr]; exact goingUpCoverRadius_ge_eps0 K F k d0
    calc r = (Real.sqrt r) ^ 2 := (Real.sq_sqrt hr_nn).symm
      _ ≤ ε₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep 2
  -- Lemma 7.1 at the carrier-vertex level (Prop 4.1 fiber pullback of the
  -- third-vertex average + carrier-congruence inclusion).
  have hAT := goingUpSection74_almostTransitive_CV (K := K) (F := F) hk localPolynomial
    hsame hlocalDeg
  -- ε_AT ≤ ε₀² = α² (composed via the generic budget lemma at `r := ε₀²`,
  -- then passed to `r = 2kd0/|F|` through `hr_le_ε0sq`).
  have hhalf : ((k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) = r / 2 := by
    rw [hr]; push_cast; ring
  have hε_le : 1 / (Fintype.card K : ℝ) + ((k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      ε₀ ^ (2 : ℕ) := by
    have hAT0 := goingUpSection74_ATError_le (r := ε₀ ^ (2 : ℕ)) (κ := (Fintype.card K : ℝ))
      (by positivity) (pow_le_one₀ hε_pos.le hε_le_one) hKpos hcrit4
    rw [hhalf]
    linarith [hAT0, hr_le_ε0sq]
  have : Nonempty (PlowDimFixedCoreSection8CarrierVertex K F k) :=
    ⟨PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)
      (Classical.arbitrary _)⟩
  -- symmetry / looplessness of the CV relation, inherited from the Idx level.
  have hsymmCV : GraphSymmetric
      (fun U V : PlowDimFixedCoreSection8CarrierVertex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) V)) := by
    intro U V h
    exact graphSymmetric_plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
      localPolynomial _ _ h
  have hloopCV : GraphAdjLoopless
      (fun U V : PlowDimFixedCoreSection8CarrierVertex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) V)) := by
    intro V hadj
    have hadj' : plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
        localPolynomial
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)
        (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V) ∨
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
          localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)
          (PlowDimFixedCoreSection8CarrierVertex.representative
            (K := K) (F := F) (k := k) V) := hadj
    exact graphAdjLoopless_plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F)
      (k := k) localPolynomial
      (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V)
      (Or.inl (hadj'.elim id id))
  -- Lemma 7.2: the Raz–Safra deletion process at V := CarrierVertex, α := ε₀.
  obtain ⟨Efinal, -, R⟩ :=
    FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := PlowDimFixedCoreSection8CarrierVertex K F k)
      (fun U V : PlowDimFixedCoreSection8CarrierVertex K F k =>
        plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) V))
      (α := ε₀) hAT hsymmCV hloopCV (le_of_lt hε_pos) hε_le
  -- `Type 0` part labels: the structure's `ι` field lives in `Type`, while
  -- `Finset CV : Type u`; enumerate the CV components through `Fintype.equivFin`.
  let e : Finset (PlowDimFixedCoreSection8CarrierVertex K F k) ≃
      Fin (Fintype.card (Finset (PlowDimFixedCoreSection8CarrierVertex K F k))) :=
    Fintype.equivFin _
  let part : PlowDimRepresentedHyperplaneIndex K F k →
      Fin (Fintype.card (Finset (PlowDimFixedCoreSection8CarrierVertex K F k))) :=
    fun i => e (graphComponentPart Efinal
      (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))
  -- §7.4 list fields at threshold t = 4ε₀ (Idx level, against the CV partition).
  have hmem' : ∀ c ∈ largePartFinset part (4 * ε₀),
      ∀ v, part v = c →
        v ∈ (Finset.univ.filter fun v => part v = c) := by
    intro c _hc v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  have hclique' : ∀ c ∈ largePartFinset part (4 * ε₀),
      ∀ s ∈ (Finset.univ.filter fun v => part v = c),
        ∀ u ∈ (Finset.univ.filter fun v => part v = c), s ≠ u →
          plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k)
            localPolynomial s u := by
    intro c _hc s hs u hu _hne
    have hps : part s = c := by
      simpa using (Finset.mem_filter.mp hs).2
    have hpu : part u = c := by
      simpa using (Finset.mem_filter.mp hu).2
    have hcomp : graphComponentPart Efinal
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s) =
        graphComponentPart Efinal
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) u) :=
      e.injective (hps.trans hpu.symm)
    by_cases hcar : PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s =
        PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) u
    · -- same carrier: carrier-determination of the decoder.
      exact hsame s u (congrArg Subtype.val hcar)
    · -- distinct carriers in one final component: clique adjacency of the two
      -- chosen representatives, transported by carrier-congruence.
      have hadj := R.clique
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s)
        (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) u)
        hcomp (Ne.symm hcar)
      have hcons : plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := k)
          localPolynomial
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s))
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k)
            (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) u)) := by
        rcases hadj with h | h
        · exact h.2
        · exact plowDimFixedCoreSection8Consistent_symm (K := K) (F := F) (k := k) h.2
      exact plowDimFixedCoreSection8Consistent_congr_carrier (K := K) (F := F) (k := k)
        hsame
        (PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) s))
        (PlowDimFixedCoreSection8CarrierVertex.carrier_representative (K := K) (F := F) (k := k)
          (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) u))
        hcons
  have hlarge' : ∀ c ∈ largePartFinset part (4 * ε₀),
      (((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) <
        ((Finset.univ.filter fun v => part v = c).card : ℝ) := by
    intro c hc
    have hmass : 4 * ε₀ ≤ partMass part c :=
      (Finset.mem_filter.mp hc).2
    have hthr : r + 1 / (Fintype.card K : ℝ) < 4 * ε₀ := by
      have hthr0 := goingUpSection74_threshold_lt (r := ε₀ ^ (2 : ℕ)) (κ := (Fintype.card K : ℝ))
        (ε := ε₀) hε_pos hε_le_one rfl hKpos hcrit4
      linarith [hthr0, hr_le_ε0sq]
    have hVpos : (0 : ℝ) < (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hcard := le_filter_card_of_le_partMass part c
      (Finset.univ.filter fun v => part v = c)
      (fun v => by simp) hmass
    have hcast : ((2 * (k * d0) : ℕ) : ℝ) / (Fintype.card F : ℝ) = r := by
      rw [hr]; push_cast; ring
    rw [hcast]
    calc (r + 1 / (Fintype.card K : ℝ)) *
          (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ)
        < (4 * ε₀) * (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) :=
          mul_lt_mul_of_pos_right hthr hVpos
      _ ≤ _ := hcard
  -- the §7.2 cover on uniform carrier-vertex pairs at threshold 4ε₀
  -- (loss 5ε₀ + 4ε₀ = 9ε₀), transported to the Idx-level `part` bookkeeping
  -- by the Prop 4.1 fiber transport.
  have hgeCV := eventProb_nonedgeOrSameLargePart_of_partitionResult
    (V := PlowDimFixedCoreSection8CarrierVertex K F k)
    (t := 4 * ε₀) (by positivity) R
  have hcover : 1 - 9 * ε₀ ≤
      eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
          PlowDimFixedCoreSection8CarrierVertex K F k =>
        nonedgeOrSameLargePart
          (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
            localPolynomial)
          part (4 * ε₀)
          (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) uv.1,
            PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := k) uv.2)) := by
    have hmono : eventProb (nonedgeOrSameLargePart
          (fun U V : PlowDimFixedCoreSection8CarrierVertex K F k =>
            plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
              localPolynomial
              (PlowDimFixedCoreSection8CarrierVertex.representative (K := K) (F := F) (k := k) U)
              (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := k) V))
          (graphComponentPart Efinal) (4 * ε₀)) ≤
        eventProb (fun uv : PlowDimFixedCoreSection8CarrierVertex K F k ×
            PlowDimFixedCoreSection8CarrierVertex K F k =>
          nonedgeOrSameLargePart
            (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
              localPolynomial)
            part (4 * ε₀)
            (PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := k) uv.1,
              PlowDimFixedCoreSection8CarrierVertex.representative
                (K := K) (F := F) (k := k) uv.2)) := by
      apply eventProb_mono
      intro uv h
      have h' : ¬ plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k)
            localPolynomial
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := k) uv.1)
            (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := k) uv.2) ∨
          (graphComponentPart Efinal uv.1 = graphComponentPart Efinal uv.2 ∧
            4 * ε₀ ≤ partMass (graphComponentPart Efinal)
              (graphComponentPart Efinal uv.1)) := h
      rcases h' with hne | ⟨heq, hmass⟩
      · exact Or.inl hne
      · refine Or.inr ⟨?_, ?_⟩
        · show e (graphComponentPart Efinal
              (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)
                (PlowDimFixedCoreSection8CarrierVertex.representative
                  (K := K) (F := F) (k := k) uv.1))) =
            e (graphComponentPart Efinal
              (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)
                (PlowDimFixedCoreSection8CarrierVertex.representative
                  (K := K) (F := F) (k := k) uv.2)))
          simp only [PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative]
          exact congrArg e heq
        · have hpart1 : part (PlowDimFixedCoreSection8CarrierVertex.representative
              (K := K) (F := F) (k := k) uv.1) =
              e (graphComponentPart Efinal uv.1) := by
            show e (graphComponentPart Efinal
                (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k)
                  (PlowDimFixedCoreSection8CarrierVertex.representative
                    (K := K) (F := F) (k := k) uv.1))) = _
            rw [PlowDimFixedCoreSection8CarrierVertex.ofIndex_representative]
          calc (4 : ℝ) * ε₀
              ≤ partMass (graphComponentPart Efinal) (graphComponentPart Efinal uv.1) := hmass
            _ = partMass (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
                  graphComponentPart Efinal
                    (PlowDimFixedCoreSection8CarrierVertex.ofIndex (K := K) (F := F) (k := k) i))
                  (graphComponentPart Efinal uv.1) :=
                (partMass_comp_carrierVertexOfIndex_eq (K := K) (F := F) (k := k)
                  (graphComponentPart Efinal) (graphComponentPart Efinal uv.1)).symm
            _ = partMass part (e (graphComponentPart Efinal uv.1)) :=
                (partMass_comp_equiv e
                  (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
                    graphComponentPart Efinal
                      (PlowDimFixedCoreSection8CarrierVertex.ofIndex
                        (K := K) (F := F) (k := k) i))
                  (graphComponentPart Efinal uv.1)).symm
            _ = partMass part (part (PlowDimFixedCoreSection8CarrierVertex.representative
                  (K := K) (F := F) (k := k) uv.1)) := by rw [hpart1]
    calc (1 : ℝ) - 9 * ε₀ = 1 - (5 * ε₀ + 4 * ε₀) := by ring
      _ ≤ _ := le_trans hgeCV hmono
  exact ⟨{ ι := Fin (Fintype.card (Finset (PlowDimFixedCoreSection8CarrierVertex K F k)))
           part := part
           cluster := fun c => Finset.univ.filter fun v => part v = c
           hsame := hsame
           hdeg := hlocalDeg
           hk1 := by omega
           hmem := hmem'
           hclique := hclique'
           hlarge := hlarge' }, hcover⟩

/--
**Per-oracle Lemma 8.2 list provider for the going-up system.**

This is the §7.4 large-clique list + §8.1 eq.(5) pair-counting experiment + §6.2
distributional-oracle transport + Corollary 5.6 density, assembled for an *arbitrary*
modified point oracle `a` with `0 < η ≤ 𝒮.consistency a`, at the paper datum scale
`Δ := 16·ε₀` (`Δ` dominates the paper's `16·max(√(d/|F|), ⁴√(1/|H|))`).  The `prov`
hypothesis of `exists_planeOracleGoingUpLinearDatum_of_geometry` follows from it by
`lemma82Provider_goingUp` (the eq.(5) slack `2/|K| + d'/|F| ≤ Δ` is discharged internally
from `2kd₀ ≤ |F|` and the cover budget via `eq5_slack_le_sixteen_sqrt`).

* The eq.(5) pair `Pair` field is the **point-carrying** space
  `GoingUpEq5Pair K F k` (`Fintype`/`Nonempty` proved), with `pairAmbientPoint`/
  `pairLeftVertex`/`pairRightVertex` projections available to state `X`/`C`/`E`.
* The concentration scale is fixed at `ε = 2Δ = 32ε₀` (`level = η²−Δ`), which makes
  `hgap` and `hbudget` provable.
* `hX` is at the paper's `η²−1/|K|` (`hdiag` from `goingUpEq5_hdiag_field_le`, `count` from
  `goingUpEq5_count_of_k2`); the §7.4 list is threshold-restricted at `t = Δ/4 = 4ε₀`.

The §7.2 partition witness `L` is supplied by
`exists_goingUpSection74List_coverCV`; its Idx-level and carrier-vertex cover
bounds come from the finite partition construction.  The
`htranspose`, equal-or-parallel count, transport, and Corollary 5.6 fields are
discharged by the named finite/probabilistic lemmas below. -/
noncomputable def goingUpLemma82ListProvider
    {k d0 : ℕ} (hk : 2 ≤ k)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    -- **§8.2 local-decoder degree datum.**  The per-hyperplane
    -- local decoders `A(sᵢ)` are degree-`≤ k·d0` (this is the same degree datum
    -- `hdeg` of `exists_planeOracleGoingUpLinearDatum_of_geometryFamily`);
    -- it closes the §8.2 `hSZ` field via `goingUpEq5_hSZ_of_localDeg`.
    (hlocalDeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    -- **§7.2/§7.3 carrier-determination datum.**  Same-carrier
    -- representations have consistent local views; feeds Lemma 7.1 almost-transitivity
    -- (`goingUpSection74_almostTransitive`) and the §7.4 list candidate construction
    -- (`largeClique_to_polynomial`), taken from the hypothesis `hSameCarrier`.
    (hsame : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    (a : (Fin (k + 1) → F) → F) {η : ℝ} (hη : 0 < η)
    (hcons : η ≤
      (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial).consistency a)
    -- **eq.(5) regime (decoder short-circuit).**  The
    -- Lemma 8.2 datum is only needed when the decoding target `η²−3Δ` (datum scale
    -- `Δ = 16ε₀`) is positive; below it the decoder short-circuits with `Q = 0`
    -- (`Lemma82Decoder.isSubspaceDecoder_of_lemma82Inputs`).  In this regime
    -- `η²−2Δ > Δ > 0`, which the datum's `hBudget` needs.
    (hfeas : 0 < η ^ 2 -
      3 * (16 * goingUpCoverRadius K F k d0))
    -- **Subfield-size floor `|K| ≥ 2⁴⁸`.**  A cover budget of the form
    -- `2 < |K|·(2kd₀/|F|)²` would force an upper bound on `|F|`
    -- relative to `|K|` (false for the inner `K = F` regime).  The
    -- `|F|`-independent cover budget `2 < |K|·ρ⁴` holds unconditionally
    -- (`goingUpCoverBudget_of_cardK`).
    (hK : 281474976710656 ≤ Fintype.card K)
    -- **Paper field-size regime `1048576·(k+1)·d₀ ≤ |F|`.**
    -- Implies the §7.3 low-degree regime `2(k·d0) < |F|` (the
    -- Schwartz–Zippel rigidity threshold closing the `hexpl` half of `hList` via
    -- `goingUpEq5_hexpl_of_list`, derived as `hFcard` below), and — with the
    -- subfield floor `hK` — closes the going-up field regime that the Prop 3.2
    -- equal-or-parallel counting in `hList` uses.
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F) :
    Lemma82Provider.Lemma82OracleListDatum (K := K) (F := F) (k := k) (2 * k * d0)
      (16 * goingUpCoverRadius K F k d0) a η := by
  classical
  -- the §7.3 low-degree regime `2(k·d0) < |F|`, from `hFq`.
  have hFcard : 2 * (k * d0) < Fintype.card F := by
    have hFpos : 0 < Fintype.card F := Fintype.card_pos
    rcases Nat.eq_zero_or_pos d0 with hd0 | hd0
    · simpa [hd0] using hFpos
    · have : 2 * (k * d0) < 1048576 * (k + 1) * d0 := by nlinarith
      omega
  set ε₀ : ℝ := goingUpCoverRadius K F k d0 with hε₀
  -- The §7.4 + §8.1 + §6.2 + Cor 5.6 eq.(5) experiment for `a`, on the point-carrying eq.(5)
  -- pair space `GoingUpEq5Pair` at the paper datum scale `Δ = 16ε₀`; `hgap` and `hbudget` follow
  -- from the cover budget `hcrit`.
  have hpairNE : Nonempty (PlowDimLemma81PairIncidence K F k) :=
    plowDimLemma81PairIncidence_nonempty (K := K) (F := F) hk
  have hε_pos : 0 < ε₀ := goingUpCoverRadius_pos K F k d0
  have hcrit : 2 < (Fintype.card K : ℝ) * ε₀ ^ 4 := goingUpCoverBudget_of_cardK K F k d0
  -- `Fintype Kˣ` for the §7.4 list candidate construction (`largeClique_to_polynomial`).
  have : DecidableEq K := Classical.decEq K
  haveI : Fintype Kˣ := Fintype.ofFinite _
  -- The §7.2 partition witness, supplied by
  -- `exists_goingUpSection74List_coverCV`: Lemma 7.1 almost-transitivity
  -- (ε_AT = 1/|K| + kd₀/|F| ≤ ε₀² = α², via `goingUpSection74_almostTransitive`
  -- and the cover budget) feeds the Raz–Safra deletion process at `α := ε₀`, with
  -- `ι := Finset V`, `part := graphComponentPart`, `cluster :=` the component
  -- fiber; `hlarge` from the threshold `4ε₀·|V| > (ε₀² + 1/|K|)·|V|`.  Every
  -- list field (`Qlist`/`Good`/`hcard`/`hQdeg`) and the explanation event
  -- `eq5ExplainedPair` are built from it.  The companion
  -- `hLcover` is the §7.2 cover `≥ 1 − 9ε₀` on uniform carrier-vertex
  -- pairs for this `L.part`, used by the `hcoverMass` Prop 3.2 transport
  -- below.  `exists_goingUpSection74List_coverCV` constructs both the list
  -- and its carrier-vertex cover from the carrier-level partition.
  -- (`Classical.choose`, not `obtain`: this is a `def`, the eliminator must
  -- land in `Type`.)
  have hLex :=
    exists_goingUpSection74List_coverCV (K := K) (F := F) (k := k) (d0 := d0) hk
      localPolynomial hsame hlocalDeg hK hFq
  set L : GoingUpSection74List (K := K) (F := F) (k := k) localPolynomial (k * d0)
      (4 * ε₀) := Classical.choose hLex with hLdef
  have hLcover := Classical.choose_spec hLex
  -- The eq.(5) events X/C/E, in terms of the
  -- geometry: `pointAgree`/`consistentPair` via `vertexOracleValue` and the §8
  -- off-diagonal relation, `explainedPair` via the §7.4 candidate list `L`.
  set cP : GoingUpEq5Pair K F k → Prop := eq5ConsistentPair (K := K) (F := F) localPolynomial
    with hcP
  set pA : GoingUpEq5Pair K F k → Prop := eq5PointAgree (K := K) (F := F) localPolynomial a
    with hpA
  set eP : GoingUpEq5Pair K F k → Prop :=
    eq5ExplainedPair (K := K) (F := F) localPolynomial L.candidate L.good with heP
  have geo :
      Lemma82Provider.GoingUpEq5Geometry (K := K) (F := F) (k := k) (2 * k * d0)
        (16 * ε₀) a η :=
  { -- point-carrying eq.(5) pair space:
    Pair := GoingUpEq5Pair K F k
    pairFintype := inferInstance
    pairNonempty := goingUpEq5Pair_nonempty (K := K) (F := F) hk
    ιList := L.ι
    ιDec := inferInstance
    -- §7.4 large-clique list, built
    -- through `largeClique_to_polynomial` (via `L.candidate`).
    Qlist := L.candidate
    -- `largePartFinset` at threshold `Δ/4 = 4ε₀` (`L.good`).
    Good := L.good
    -- carrier degree bound: `≤ 2·(k·d0) = 2·k·d0 = d'`.
    hQdeg := by
      intro i hi
      have hdeg := L.candidate_totalDegree_le i
      have hee : 2 * (k * d0) = 2 * k * d0 := by ring
      omega
    -- the events X/C/E (`pointAgree`/`consistentPair`/`explainedPair`),
    -- defined from the geometry above.
    pointAgree := pA
    consistentPair := cP
    explainedPair := eP
    -- §8.1 Lemma 8.1 recount: the finite-Fubini steps, nested Jensen
    -- and the convexity core `lemma81_secondMoment`
    -- (`goingUpEq5_hX_of_residuals`).  `hX` reduces to three inputs:
    --   • count (§4 constant fiber |S_a|, `PlowDimLemma81SaConstantCount`, from
    --     `plowDimLemma81Sa_constantCount_exists` at `2 ≤ k`)
    --   • htranspose (§4 uniformity transpose): the system↔eq.(5)
    --     presentation uniformity bijection.
    --   • hdiag (diagonal correction): |K| ≤ #hyperplanes-through-a,
    --     supplied below by `goingUpEq5_hdiag_field_le` via the projective-line count.
    hX := by
      have count : PlowDimLemma81SaConstantCount K F k :=
        goingUpEq5_count_of_k2 (K := K) (F := F) (k := k) hk
      -- htranspose (§4 Prop 4.3/4.4 single-incidence flag uniformity): the system consistency
      -- equals the carrier-flag average, chained with `hcons`.
      have htranspose : η ≤ Probability.avg (fun a' => Probability.avg (fun x : Fin (k-1) → F =>
          Probability.avg (fun V => hxJvertex (K := K) (F := F) localPolynomial a a' x V))) :=
        hcons.trans (le_of_eq (goingUpHyperplaneSystem_consistency_eq_carrierFlagAvg
          (K := K) (F := F) (k := k) hk localPolynomial hsame a))
      -- hdiag: `|K| ≤ #hyperplanes through a'` (the paper's `1/|H| = 1/|K|`), by the
      -- projective-line count.
      have hdiag : ∀ a' : PlowDimFixedCoreSection8CodimTwoCarrier K F k,
          (Fintype.card K : ℝ) ≤
            (Fintype.card (plowDimLemma81SuperHyperplaneCarrier (K := K) (F := F) (k := k) a') : ℝ) :=
        fun a' => goingUpEq5_hdiag_field_le (K := K) (F := F) (k := k) (by omega) a'
      exact goingUpEq5_hX_of_residuals hk count localPolynomial a η (le_of_lt hη) htranspose hdiag
    -- §7.4 cover: the §7.2 graph-partition good event
    -- (`nonedgeOrSameLargePart E_A L.part (4ε₀)`) drives the cover via the pointwise core
    -- `eq5_nonedgeOrSameLargePart_imp` (nonedge ⇒ ¬C definitionally; same-large-part ⇒ E via the
    -- §7.4 candidate `L.candidate`), assembled by `goingUpEq5_hList_of_partitionCover`.
    hList := by
      -- hexpl (`goingUpEq5_hexpl_of_list`, §7.3 rigidity at `2(kd0) < |F|`):
      -- the §7.4 pointwise candidate explanation is upgraded to the eq.(5) event's
      -- polynomial-equality `vertexExplains` by multivariate Schwartz–Zippel.
      have hFcard' : ((2 * (k * d0) : ℕ) : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hFcard
      have hexpl := goingUpEq5_hexpl_of_list (K := K) (F := F) (k := k) L hFcard'
      -- hcoverMass (§7.2 partition cover transported to the eq.(5) pair distribution, with the
      -- Prop 3.2 nondegeneracy correction): the transport is `eq5_coverMass_of_uniformCover`
      -- (constant point fiber + unique-carrier equivalence + exact conditional probability), with
      -- the numeric constants handled by `goingUpEq5_hcoverMass_of_uniformCover_budget`
      -- (9ε₀/(3/4) = 12ε₀ ≤ 16ε₀).
      have hcoverMass : 1 - 16 * ε₀ ≤ eventProb (fun p : GoingUpEq5Pair K F k =>
          nonedgeOrSameLargePart
            (plowDimFixedCoreSection8OffDiagonalRelation (K := K) (F := F) (k := k) localPolynomial)
            L.part (4 * ε₀) (eq5VertexPair (K := K) (F := F) p)) := by
        refine goingUpEq5_hcoverMass_of_uniformCover_budget (K := K) (F := F) hk
          localPolynomial L.part (le_of_lt hε_pos) ?_ ?_
        -- §7.2 cover at budget 9ε₀ on uniform carrier-vertex pairs, the second component of
        -- the `exists_goingUpSection74List_coverCV` witness.  It is stated on carrier vertices
        -- because the partition event is not carrier-invariant at the index level.
        · exact hLcover
        -- Prop 3.2 degenerate-pair fraction: the geometry half
        -- (`eventProb_not_transverse_le_of_equalOrDisjoint`: distinct pairs that
        -- meet are transverse, by Prop 4.6 + the hyperplane-pair dimension count)
        -- plus the equal-or-parallel counting
        -- (`goingUpEq5_equalOrDisjoint_le_quarter`): both
        -- degenerate cases force equal directions, the same-direction mass is
        -- exactly `1/#directions ≤ 1/|K|`, and `4 ≤ |K|` is immediate from
        -- the subfield floor `hK : 2⁴⁸ ≤ |K|`.
        · refine eventProb_not_transverse_le_of_equalOrDisjoint (K := K) (F := F) ?_
          have h4K : (4 : ℝ) ≤ (Fintype.card K : ℝ) := by
            have : (4 : ℕ) ≤ Fintype.card K := le_trans (by norm_num) hK
            exact_mod_cast this
          exact goingUpEq5_equalOrDisjoint_le_quarter (K := K) (F := F) (k := k) hk h4K
      exact goingUpEq5_hList_of_partitionCover localPolynomial L.candidate L.part hexpl hcoverMass
    -- §8.2 Schwartz–Zippel field `hSZ`: `Pr[¬C ∧ X] ≤ d'/|F|`.
    hSZ := by
      -- Off-diagonal ⟹ distinct restrictions ⟹ difference Schwartz–Zippel.  The
      -- carrier-restriction family is the nested affine chart-composition restriction of each local
      -- decoder onto the codim-2 line `a`, which preserves degree, so `hSZ` follows from the
      -- local-decoder degree bound `hlocalDeg` via `goingUpEq5_hSZ_of_localDeg`.
      exact goingUpEq5_hSZ_of_localDeg (K := K) (F := F) hk localPolynomial
        (fun i => (hlocalDeg i).trans (by nlinarith [Nat.zero_le (k * d0)])) a
    -- `|Good| ≤ 4/Δ` at the paper threshold `t = Δ/4 = 4ε₀`.
    hcard := L.good_card_le (by ring) (by linarith)
    -- §6.2 transport constants: level at `η²−40ε₀` (the concentration scale and
    -- the transported mass are both `8ε₀`; the level is lowered from `η²−16ε₀` to
    -- absorb the conditional-density loss).
    level := η ^ 2 - 40 * ε₀
    -- The Lemma 6.3 sampler is the codim-2 carrier ensemble —
    -- no marginal map into the line sampler (a deterministic `toSample`
    -- cannot work, `deterministic_hdom_impossible`).
    Samp := PlowDimFixedCoreSection8CodimTwoCarrier K F k
    sampFintype := inferInstance
    density := fun i c =>
      codimTwoCarrierAgreementDensity (K := K) (F := F) a (L.candidate i) c
    -- §6.2 conditional-density transport (`goingUpEq5_coverPair_transport`):
    -- exact Fubini + `vertexExplains_eval_eq` witness + constant-`|S_a|`
    -- incidence→carrier collapse; `level ≥ 0` from the eq.(5) regime `hfeas`
    -- (`η² > 48ε₀ > 40ε₀`).
    hcoverPair := by
      have hlev_nn : (0 : ℝ) ≤ η ^ 2 - 40 * ε₀ := by linarith [hfeas, hε_pos]
      exact goingUpEq5_coverPair_transport (K := K) (F := F) hk localPolynomial
        L.candidate L.good a hlev_nn
    -- Cor 5.6 at the carrier ensemble.
    hvar := fun i _hi =>
      cor56_codimTwoCarrier_agreement_variance (K := K) (F := F) hk a (L.candidate i)
    -- gap `= 8ε₀ > 0`.
    hgap := by
      show 0 < (η ^ 2 - 40 * ε₀) - (η ^ 2 - 3 * (16 * ε₀))
      have h : (η ^ 2 - 40 * ε₀) - (η ^ 2 - 3 * (16 * ε₀)) = 8 * ε₀ := by ring
      rw [h]; linarith
    -- Chebyshev budget at the transported mass `η²−32ε₀−level = 8ε₀`
    -- (`goingUpEq5_coverPair_budget`, from `hcrit : 2 < |K|·ε₀⁴`).
    hbudget := by
      show (4 / (16 * ε₀)) * (1 / ((Fintype.card K : ℝ) *
          ((η ^ 2 - 40 * ε₀) - (η ^ 2 - 3 * (16 * ε₀))) ^ (2 : ℕ))) <
        η ^ 2 - 2 * (16 * ε₀) - (η ^ 2 - 40 * ε₀)
      have hg : (η ^ 2 - 40 * ε₀) - (η ^ 2 - 3 * (16 * ε₀)) = 8 * ε₀ := by ring
      have hrhs : η ^ 2 - 2 * (16 * ε₀) - (η ^ 2 - 40 * ε₀) = 8 * ε₀ := by ring
      rw [hg, hrhs]
      exact goingUpEq5_coverPair_budget ε₀ (Fintype.card K : ℝ) hε_pos hcrit }
  exact Lemma82Provider.lemma82OracleListDatum_of_eq5Geometry geo

omit [Fintype Fˣ] in
/-- **Corollary 5.6 density lower bound**,
in agreement-set form, from the variance bound via one-sided
Chebyshev.  The probability that a uniformly random subfield-direction `F`-line
has agreement hitting rate exceeding `globaldensity − ε` is at least
`1 − 1/(|K|·ε²)`.  Here `globaldensity = lowDegreeAgreementProb B Q` is the
global agreement of the point prover `B` with the candidate `Q`, and the per-line
quantity `agreementHittingRate B Q sample` is the fraction of points of
the sampled `F`-line at which `B = Q`.  Variance input:
`lowDegreeAgreement_sampling_deviation_le_inv` (proved from `A_Q`'s Fourier
energy in `PCP.MRLowDegree.Sampling.AgreementCorollary56`).

This is the probabilistic Corollary 5.6 density lower bound that the paper's §6.2
transport uses.  It bounds a
probability over a random line and is not a pointwise bound over explained samples; the
transport builder `goingUpTransport` uses the corresponding variance field.
-/
theorem cor56_agreementHittingRate_lower_density {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {ε : ℝ} (hε_pos : 0 < ε) :
    1 - 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        lowDegreeAgreementProb (K := F) (n := m) B Q - ε <
          agreementHittingRate (K := K) (F := F) B Q sample) := by
  classical
  have hdev := lowDegreeAgreement_sampling_deviation_le_inv (K := K) (F := F) (m := m) B Q hε_pos
  have hnot := eventProb_not_eq_one_sub
    (fun sample : (Fin m → K) × (Fin m → F) =>
      ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
            lowDegreeAgreementProb (K := F) (n := m) B Q|)
  have hcompl :
      1 - 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        ¬ (ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
            lowDegreeAgreementProb (K := F) (n := m) B Q|)) := by
    rw [hnot]; linarith [hdev]
  refine le_trans hcompl (eventProb_mono ?_)
  intro sample hnotdev
  rw [not_le] at hnotdev
  have := (abs_lt.mp hnotdev).1
  linarith

-- ============================================================================
-- §6.2 transport: the randomized-carrier design and the transport lemmas,
-- against the Cor 5.6 carrier.
--
-- These lemmas decompose the §6.2 transport.  The generic transport statement below keeps
-- the paper's sampler, conditional-density and variance fields explicit; the going-up
-- construction supplies them with the represented-hyperplane sampler and the transport and
-- variance lemmas.  A deterministic `toSample`/pointwise-density design cannot work
-- (`deterministic_hdom_impossible`).
-- ============================================================================

/-- Uniform probability of the singleton event `{s₀}` over a finite type. -/
theorem eventProb_singleton_eq {S : Type*} [Fintype S] [DecidableEq S] (s0 : S) :
    eventProb (fun s : S => s = s0) = 1 / (Fintype.card S : ℝ) := by
  simp only [eventProb, Probability.avg]; congr 1
  rw [Finset.sum_eq_single s0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ s0) h

/-- **The deterministic-carrier obstruction.**  No *total deterministic*
`toSample : Pair → Sample` with `|Pair| < |Sample|` can satisfy the domination
field `hdom`: the singleton event `{toSample p₀}` already gets source-mass
`≥ 1/|Pair| > 1/|Sample|`.  So the deterministic carrier `toSample ω = (0, pt ω)` (and any
deterministic `𝒮.Ω → Sample`) makes `hdom` false: the going-up `𝒮.Ω = Σ i, (Fin k → F)`
carries no `K`-direction randomness and is strictly smaller than the Cor 5.6 sampler space
`(Fin (k+1) → K) × (Fin (k+1) → F)`.  The carrier must be enlarged. -/
theorem deterministic_hdom_impossible {Pair Sample : Type*}
    [Fintype Pair] [Nonempty Pair] [Fintype Sample]
    (hlt : Fintype.card Pair < Fintype.card Sample)
    (toSample : Pair → Sample) :
    ¬ (∀ A : Sample → Prop,
        eventProb (fun p : Pair => A (toSample p)) ≤ eventProb A) := by
  classical
  intro hdom
  obtain ⟨p0⟩ := (inferInstance : Nonempty Pair)
  have h := hdom (fun s => s = toSample p0)
  have hLge : 1 / (Fintype.card Pair : ℝ) ≤
      eventProb (fun p : Pair => toSample p = toSample p0) := by
    have hmem : eventProb (fun p : Pair => p = p0) ≤
        eventProb (fun p : Pair => toSample p = toSample p0) :=
      eventProb_mono (fun p hp => by rw [hp])
    rw [eventProb_singleton_eq p0] at hmem; exact hmem
  rw [eventProb_singleton_eq (toSample p0)] at h
  have hPpos : (0:ℝ) < Fintype.card Pair := by exact_mod_cast Fintype.card_pos
  have hlt' : (Fintype.card Pair : ℝ) < Fintype.card Sample := by exact_mod_cast hlt
  have hdiv : 1 / (Fintype.card Sample : ℝ) < 1 / (Fintype.card Pair : ℝ) :=
    one_div_lt_one_div_of_lt hPpos hlt'
  linarith [hLge, h, hdiv]

/-- First-factor marginal on the enlarged **product** carrier `Ω × Sample`:
a pulled-back event (depending only on the going-up factor) keeps its probability.
Hence `hConsist`/`hCover` transfer verbatim from `𝒮.Ω` to `𝒮.Ω × Sample`. -/
theorem eventProb_prod_fst {Ω Sample : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype Sample] [Nonempty Sample] (P : Ω → Prop) :
    eventProb (fun p : Ω × Sample => P p.1) = eventProb P := by
  classical
  unfold eventProb Probability.avg
  rw [Fintype.card_prod, show (∑ p : Ω × Sample, if P p.1 then (1:ℝ) else 0)
      = ∑ o : Ω, ∑ _s : Sample, if P o then (1:ℝ) else 0 from by rw [Fintype.sum_prod_type]]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS : (0:ℝ) < Fintype.card Sample := by exact_mod_cast Fintype.card_pos
  rw [show (∑ x : Ω, (Fintype.card Sample : ℝ) * if P x then (1:ℝ) else 0)
      = (Fintype.card Sample : ℝ) * ∑ x : Ω, if P x then (1:ℝ) else 0 from by rw [Finset.mul_sum]]
  push_cast; field_simp

/-- Second-factor marginal on `Ω × Sample`: the pushforward of the uniform
distribution under `Prod.snd` is **exactly** uniform on `Sample`. -/
theorem eventProb_prod_snd {Ω Sample : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype Sample] (G : Sample → Prop) :
    eventProb (fun p : Ω × Sample => G p.2) = eventProb G := by
  classical
  unfold eventProb Probability.avg
  rw [Fintype.card_prod, show (∑ p : Ω × Sample, if G p.2 then (1:ℝ) else 0)
      = ∑ _o : Ω, ∑ s : Sample, if G s then (1:ℝ) else 0 from by rw [Fintype.sum_prod_type]]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hΩ : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  push_cast; field_simp

/-- **The randomized-carrier `hdom`**.
On the enlarged carrier `Ω × Sample`, the projection `toSample := Prod.snd` has
uniform pushforward marginal, so `hdom` holds for every sampler event (with
*equality*, not collapse).  This is the carrier the §6.2 transport
needs: `Ω × Sample` adjoins the `K`-line randomness that the going-up sample
space `𝒮.Ω` lacks. -/
theorem hdom_randomizedCarrier {Ω Sample : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype Sample] (A : Sample → Prop) :
    eventProb (fun p : Ω × Sample => A (Prod.snd p)) ≤ eventProb A :=
  le_of_eq (eventProb_prod_snd A)

/-- **Joint product-carrier AND-mass (union bound)**.
If the eq.(5) explained event `P` has mass `≥ a` on the going-up factor `Ω` and
the Cor 5.6 line-density event `G` has mass `≥ b` on the sampler factor, then on
`Ω × Sample` the conjunction has mass `≥ a + b − 1`.  This is the
*probabilistic* coupling used in place of *pointwise*
`hpairExpl`/`hExplDens` fields, which would be false as stated. -/
theorem prod_and_mass_ge {Ω Sample : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype Sample] [Nonempty Sample]
    (P : Ω → Prop) (G : Sample → Prop) {a b : ℝ}
    (hP : a ≤ eventProb P) (hG : b ≤ eventProb G) :
    a + b - 1 ≤ eventProb (fun p : Ω × Sample => P p.1 ∧ G p.2) := by
  classical
  have hnot := eventProb_not_eq_one_sub (fun p : Ω × Sample => P p.1 ∧ G p.2)
  have hsub : eventProb (fun p : Ω × Sample => ¬ (P p.1 ∧ G p.2)) ≤
      eventProb (fun p : Ω × Sample => ¬ P p.1) + eventProb (fun p : Ω × Sample => ¬ G p.2) := by
    refine le_trans (eventProb_mono ?_) (eventProb_or_le _ _)
    intro p hp; rw [not_and_or] at hp; exact hp
  have h1 : eventProb (fun p : Ω × Sample => ¬ P p.1) = 1 - eventProb P := by
    rw [eventProb_prod_fst (fun o => ¬ P o), eventProb_not_eq_one_sub P]
  have h2 : eventProb (fun p : Ω × Sample => ¬ G p.2) = 1 - eventProb G := by
    rw [eventProb_prod_snd (fun s => ¬ G s), eventProb_not_eq_one_sub G]
  rw [h1, h2] at hsub
  linarith [hnot, hsub, hP, hG]

omit [Fintype Fˣ] in
/-- **Going-up-shaped Corollary 5.6 line-density transfer**.
For a globally heavy candidate `Q`
(`level + ε ≤ lowDegreeAgreementProb B Q`), a uniformly random
subfield-direction `F`-line clears the per-line agreement hitting rate `level`
on all but `1/(|K|ε²)` of the lines.  Uses the variance bound via
`cor56_agreementHittingRate_lower_density`.  This is the
probabilistic Cor 5.6 density, not a pointwise density bound. -/
theorem goingUp_cor56_lineDensity_ge {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {level ε : ℝ}
    (hε_pos : 0 < ε)
    (hheavy : level + ε ≤ lowDegreeAgreementProb (K := F) (n := m) B Q) :
    1 - 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) ≤
      eventProb (fun sample : (Fin m → K) × (Fin m → F) =>
        level ≤ agreementHittingRate (K := K) (F := F) B Q sample) := by
  refine le_trans (cor56_agreementHittingRate_lower_density (K := K) (F := F) B Q hε_pos) ?_
  apply eventProb_mono; intro sample hs; linarith [hheavy, hs]

omit [Fintype Fˣ] in
/-- **Lemma 8.3 linear consolidation from a heavy candidate**.  If some `Q₀ ∈ L` is globally
heavy (`τ + 2ε ≤ lowDegreeAgreementProb B Q₀`) and the Chebyshev budget holds, the
consolidation yields a candidate of global agreement `≥ τ`.  Uses only the
variance bound (via `eventProb_goodIndexedEvent_ge_of_mem_heavy` +
`lemma83_consolidation_of_coverMass`); no `toSample`/`hdom`/`hpairExpl`/`hExplDens`
field is needed. -/
theorem goingUp_consolidation_of_heavyCandidate {m : ℕ}
    (B : (Fin m → F) → F) (L : Finset (MvPolynomial (Fin m) F))
    {τ ε δ' : ℝ} {Q0 : MvPolynomial (Fin m) F} (hQ0 : Q0 ∈ L)
    (hε_pos : 0 < ε) (hδ'_pos : 0 < δ')
    (hCard : (L.card : ℝ) ≤ 4 / δ')
    (hheavy : τ + 2 * ε ≤ lowDegreeAgreementProb (K := F) (n := m) B Q0)
    (hBudget : (4 / δ') * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
      1 - lowDegreeAgreementProb (K := F) (n := m) B Q0 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) :
    ∃ Q : MvPolynomial (Fin m) F, Q ∈ L ∧ τ ≤ lowDegreeAgreementProb (K := F) (n := m) B Q := by
  have hmass := eventProb_goodIndexedEvent_ge_of_mem_heavy
    (K := K) (F := F) (m := m) B L hQ0 hε_pos (level := τ + ε) (by linarith [hheavy])
  exact lemma83_consolidation_of_coverMass
    (K := K) (F := F) (m := m) (ι := MvPolynomial (Fin m) F) B id L
    (M := 1 - lowDegreeAgreementProb (K := F) (n := m) B Q0 / ((Fintype.card K : ℝ) * ε ^ (2:ℕ)))
    (level := τ + ε) (τ := τ) (ε := ε) (δ' := δ')
    hε_pos hδ'_pos (by linarith) hCard hmass hBudget

-- ============================================================================
-- §6.2 going-up transport with a randomized carrier.
-- Moshkovitz–Raz, Section 8.
--
-- A deterministic carrier `toSample : 𝒮.Ω → Sample` with pointwise density fields
-- cannot satisfy the domination field `hdom` (`deterministic_hdom_impossible`).
-- The carrier is therefore enlarged to the product `Ω × Sample`,
-- Sample = (Fin k→K)×(Fin k→F) = the Cor 5.6 subfield-line sampler:
--   • `toSample := Prod.snd` is a randomized marginal (`hdom` holds with
--     equality, `hdom_randomizedCarrier`);
--   • the probabilistic Cor 5.6 content lives in one product cover-mass field
--     (`prod_and_mass_ge` + `goingUp_cor56_lineDensity_ge`).
-- The three theorems below implement this, using `lemma83_engine_of_consistency_cover`.
-- ============================================================================

/-- **§6.2 transport, part 1: product cover-mass from §6.1 cover ⊗ probabilistic
Cor 5.6**.  Couples the whole-subspace §6.1 cover on
`Ω` (mass `≥ 1−δcov`) with the Cor 5.6 per-line density of a fixed heavy candidate
`i0 ∈ Good` on the sampler factor (mass `≥ 1−1/(|K|ε²)`), giving the product cover
event mass `≥ 1−(δcov+1/(|K|ε²))`.  The `1/(|K|ε²)` loss is exactly the
probabilistic Cor 5.6 failure rate.  Proved via `prod_and_mass_ge` +
`goingUp_cor56_lineDensity_ge`. -/
theorem goingUp_productCover_of_cover_and_cor56
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    {k : ℕ} {ι : Type*} [DecidableEq ι]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F) (Good : Finset ι)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (consistentPair explainedPair : Ω → Prop)
    {δcov level ε : ℝ} {i0 : ι} (hi0 : i0 ∈ Good) (hε_pos : 0 < ε)
    (hCover : 1 - δcov ≤
      eventProb (fun ω : Ω => ¬ consistentPair ω ∨ explainedPair ω))
    (hheavy : level + ε ≤ lowDegreeAgreementProb (K := F) (n := k) B (Qlist i0)) :
    1 - (δcov + 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) ≤
      eventProb (fun p : Ω × ((Fin k → K) × (Fin k → F)) =>
        ¬ consistentPair p.1 ∨
          (explainedPair p.1 ∧
            ∃ i ∈ Good, level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) p.2)) := by
  classical
  have hcor56 := goingUp_cor56_lineDensity_ge (K := K) (F := F) B (Qlist i0) hε_pos hheavy
  have hcouple := prod_and_mass_ge (Ω := Ω) (Sample := (Fin k → K) × (Fin k → F))
    (P := fun ω : Ω => ¬ consistentPair ω ∨ explainedPair ω)
    (G := fun s => level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i0) s) hCover hcor56
  have harith : (1 - δcov) + (1 - 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) - 1 =
      1 - (δcov + 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) := by ring
  rw [harith] at hcouple
  refine le_trans hcouple (eventProb_mono ?_)
  rintro p ⟨hPor, hdens⟩
  rcases hPor with hnc | hexp
  · exact Or.inl hnc
  · exact Or.inr ⟨hexp, i0, hi0, hdens⟩

/-- **§6.2 transport, part 2: enlarged-carrier going-up consolidation** (the
randomized-carrier counterpart of `goingUp_of_lemma83Engine`).
Carrier `Ω × Sample` with `Sample = (Fin k→K)×(Fin k→F)` the Cor 5.6
sampler.  `toSample := Prod.snd` is a randomized marginal so `hdom` holds
with equality (`hdom_randomizedCarrier`).  Uses
`lemma83_engine_of_consistency_cover`. -/
theorem goingUp_consolidation_randomizedCarrier
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    {k : ℕ} {ι : Type*} [DecidableEq ι]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F) (Good : Finset ι)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (consistentPair explainedPair : Ω → Prop)
    {γ δcov δ' level τ ε : ℝ}
    (hγ : γ ≤ eventProb consistentPair)
    (hCoverProd : 1 - δcov ≤
      eventProb (fun p : Ω × ((Fin k → K) × (Fin k → F)) =>
        ¬ consistentPair p.1 ∨
          (explainedPair p.1 ∧
            ∃ i ∈ Good, level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) p.2)))
    (hδ'_pos : 0 < δ') (hCard : (Good.card : ℝ) ≤ 4 / δ')
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (hBudget : (4 / δ') * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) < γ - δcov) :
    ∃ i : ι, i ∈ Good ∧ τ ≤ lowDegreeAgreementProb B (Qlist i) := by
  classical
  refine PCP.MRLowDegree.lemma83_engine_of_consistency_cover
    (K := K) (F := F) (k := k) (ι := ι) B Qlist Good
    (fun p : Ω × ((Fin k → K) × (Fin k → F)) => consistentPair p.1)
    (fun p => explainedPair p.1 ∧
      ∃ i ∈ Good, level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) p.2)
    (γ := γ) (δcov := δcov) (δ' := δ') (level := level) (τ := τ) (ε := ε)
    ?_ hCoverProd hδ'_pos hCard hε_pos hε_le Prod.snd hdom_randomizedCarrier
    (fun i sample => level ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
    ?_ ?_ hBudget
  · rw [eventProb_prod_fst consistentPair]; exact hγ
  · intro p hp; obtain ⟨i, hiGood, hdens⟩ := hp.2.2; exact ⟨i, hiGood, hdens⟩
  · intro sample i _hi hd; exact hd

/-- **§6.2 transport, part 3: end-to-end going-up**.
From the §6.1 whole-subspace cover on `Ω` and a Cor 5.6 globally-heavy candidate
`i0 ∈ Good`, the randomized-carrier transport + probabilistic Cor 5.6 yield
a `Good` candidate of global agreement `≥ τ`.  This is the §6.2 transport
with the deterministic carrier replaced by the product `Ω × Sample`. -/
theorem goingUp_of_cover_and_heavyCandidate
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F]
    {k : ℕ} {ι : Type*} [DecidableEq ι]
    (B : (Fin k → F) → F) (Qlist : ι → MvPolynomial (Fin k) F) (Good : Finset ι)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (consistentPair explainedPair : Ω → Prop)
    {γ δcov δ' level τ ε : ℝ} {i0 : ι} (hi0 : i0 ∈ Good)
    (hγ : γ ≤ eventProb consistentPair)
    (hCover : 1 - δcov ≤ eventProb (fun ω : Ω => ¬ consistentPair ω ∨ explainedPair ω))
    (hheavy : level + ε ≤ lowDegreeAgreementProb (K := F) (n := k) B (Qlist i0))
    (hδ'_pos : 0 < δ') (hCard : (Good.card : ℝ) ≤ 4 / δ')
    (hε_pos : 0 < ε) (hε_le : ε ≤ level - τ)
    (hBudget : (4 / δ') * (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
      γ - (δcov + 1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)))) :
    ∃ i : ι, i ∈ Good ∧ τ ≤ lowDegreeAgreementProb B (Qlist i) :=
  goingUp_consolidation_randomizedCarrier B Qlist Good consistentPair explainedPair hγ
    (goingUp_productCover_of_cover_and_cor56 B Qlist Good consistentPair explainedPair hi0 hε_pos hCover hheavy)
    hδ'_pos hCard hε_pos hε_le hBudget

/--
**The §6.2 transport tuple for the going-up system.**

Bundles the transport fields of `exists_planeOracleGoingUpLinearDatum_of_geometry` in the
Lemma 6.3 shape: the Lemma 6.3 sampler `Samp` (paper:
the represented-hyperplane ensemble `S^k_{k-1}`), its per-candidate density,
the §6.2 conditional-density cover `hcoverPair` (generic in the Lemma 6.1 list
and the level; proved for the going-up system by
`goingUpSystem_coverPair_transport`), and the Cor 5.6 sampler variance `hvar`
(`cor56_representedHyperplane_agreement_variance`).
A deterministic `toSample`/`hdom` with pointwise `hExplDens` fields could not be
instantiated (`deterministic_hdom_impossible`; a pointwise `hExplDens` contradicts the
probabilistic Cor 5.6). -/
structure GoingUpTransport
    {k m d0 : ℕ}
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F)
    (𝒮 : PCP.SubspaceLDTSystem F (k + 1)) where
  /-- The §6.2 Lemma 6.3 sampler (paper: the represented-hyperplane ensemble
  `S^k_{k-1}`). -/
  Samp : Type
  [sampFintype : Fintype Samp]
  density : MvPolynomial (Fin (k + 1)) F → Samp → ℝ
  /-- §6.2 conditional-density transport, generic in the Lemma 6.1 list and
  level. -/
  hcoverPair : ∀ (L : Finset (MvPolynomial (Fin (k + 1)) F)) {level : ℝ}, 0 ≤ level →
    eventProb (fun ω : 𝒮.Ω =>
        𝒮.localVal ω = B (s.point (𝒮.pt ω)) ∧ ∃ Q ∈ L, 𝒮.subExplains Q ω) ≤
      eventProb (fun smp : Samp => ∃ Q ∈ L, level ≤ density Q smp) + level
  /-- Cor 5.6 for the sampler ensemble (degree-free, any candidate). -/
  hvar : ∀ Q : MvPolynomial (Fin (k + 1)) F,
    Probability.avg (fun smp : Samp =>
      (density Q smp - lowDegreeAgreementProb (K := F) (n := k + 1)
        (fun x : Fin (k + 1) → F => B (s.point x)) Q) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ)

attribute [instance] GoingUpTransport.sampFintype

/--
**Builder for the going-up transport tuple.**  Combines the §6.2 conditional-density
transport (`goingUpSystem_coverPair_transport`: Fubini over
`Σ h, (Fin k → F)`, witness from the system's own `subExplains_pt`) with the
variance bound `cor56_representedHyperplane_agreement_variance` (paper
Cor 5.6 at `S^k_{k-1}`). -/
noncomputable def goingUpTransport
    {k m d0 : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F) :
    GoingUpTransport (K := K) (d0 := d0) s B
      (goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial) where
  Samp := PlowDimRepresentedHyperplaneIndex K F k
  sampFintype := inferInstance
  density := fun Q h =>
    representedHyperplaneAgreementDensity (K := K) (F := F)
      (fun x : Fin (k + 1) → F => B (s.point x)) Q h
  hcoverPair := fun L {_level} hlevel =>
    goingUpSystem_coverPair_transport (K := K) (F := F) localPolynomial
      (fun x : Fin (k + 1) → F => B (s.point x)) L hlevel
  hvar := fun Q =>
    cor56_representedHyperplane_agreement_variance (K := K) (F := F) hk
      (fun x : Fin (k + 1) → F => B (s.point x)) Q

/--
**§8.3 assembly from the going-up geometry (Lemma 8.3).**

This is the §8.3 source theorem assembled from: the going-up system
(`goingUpHyperplaneSystem`), the §8.1 consistency identity
(`goingUpHyperplaneSystem_consistency_eq`), the system Schwartz–Zippel bound
(`goingUpHyperplaneSystem_hSZ`), the per-oracle Lemma 8.2 provider
(`goingUpLemma82ListProvider`) passed through `lemma82Provider_goingUp`, and the §6.2
transport tuple (`goingUpTransport`), all fed to
`exists_planeOracleGoingUpLinearDatum_of_geometry`.

Stated at `F : Type` (universe 0) because a concrete
`PCP.SubspaceLDTSystem F (k+1)` has a `Type`-level sample space `Σ h, (Fin k → F)`;
the surrounding Section 9 statements are `Type*`-polymorphic but every
instantiation is universe-0, so
`exists_planeOracleGoingUpLinearDatum_of_lemma82ListDecoding` is the universe-0
specialization of this theorem. -/
theorem exists_planeOracleGoingUpLinearDatum_of_geometryFamily
    {k m d0 : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    -- **§7.2/§7.3 carrier-determination datum**, passed
    -- to the §7.4 list construction inside `goingUpLemma82ListProvider`.
    (hSameCarrier : Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial)
    {γ : ℝ}
    (hmass : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
        mrLemma9Section8LocalAgreementAvg
          (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk s B A) localPolynomial)
    (hFregime : 2 * k * d0 + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ 2 * k * d0)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (hδ_hi : γ - mrLemma9GoingUpPreviousLoss K F k d0 < 1)
    (hmargin :
      2 * goingUpCoverRadius K F k d0 +
        Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤
        γ - mrLemma9GoingUpPreviousLoss K F k d0)
    -- **Subfield-size floor** `|K| ≥ 2⁴⁸`, which gives the cover budget `2 < |K|·ρ⁴`
    -- (`goingUpCoverBudget_of_cardK`).
    (hK : 281474976710656 ≤ Fintype.card K) :
    ∃ _ : PlaneOracleGoingUpLinearDatum.{_, _, u} (K := K) (F := F) s B A γ, True := by
  classical
  have hε₀_le_one : ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
    PCP.MRLowDegree.goingUpRegime_ratio_le_one (F := F) hFregime
  set δ : ℝ := γ - mrLemma9GoingUpPreviousLoss K F k d0 with hδ
  -- (1) the going-up hyperplane-vs-point system.
  set 𝒮 : PCP.SubspaceLDTSystem.{_, u} F (k + 1) :=
    goingUpHyperplaneSystem (K := K) (F := F) (k := k) localPolynomial with h𝒮
  -- (2) consistency identity + `hmass` lower bound:  δ ≤ 𝒮.consistency (B∘s.point).
  have hcons : δ ≤ 𝒮.consistency (fun x : Fin (k + 1) → F => B (s.point x)) := by
    rw [h𝒮, goingUpHyperplaneSystem_consistency_eq (K := K) (d0 := d0) hk s B A localPolynomial]
    exact hmass
  -- (3) the system Schwartz–Zippel bound.
  have hSZ : ∀ Q : MvPolynomial (Fin (k + 1)) F, Q.totalDegree ≤ 2 * k * d0 →
      eventProb (fun ω : 𝒮.Ω =>
        ¬ 𝒮.subExplains Q ω ∧
          MvPolynomial.eval (𝒮.pt ω) Q = 𝒮.localVal ω) ≤
        ((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    intro Q hQ
    rw [h𝒮]
    exact goingUpHyperplaneSystem_hSZ (K := K) localPolynomial hdeg Q hQ
  -- (4) the per-oracle Lemma 8.2 provider at the paper datum
  -- scale `Δ = 16·ρ`; the §7.3 low-degree regime `2(k·d0) < |F|`
  -- (for `hexpl`) is derived inside the provider from `hFq`.  The
  -- eq.(5) slack is discharged unconditionally from `hK`/`hFq` alone
  -- (`eq5_slack_le_sixteen_coverRadius`).
  have prov : ∀ (a : (Fin (k + 1) → F) → F) {η : ℝ}, 0 < η → η ≤ 𝒮.consistency a →
      0 < η ^ 2 - 3 * (16 * goingUpCoverRadius K F k d0) →
      Lemma82Decoder.Lemma82OracleInput.{_, u, u, u} (K := K) (F := F) (k := k) (2 * k * d0)
        (16 * goingUpCoverRadius K F k d0) a η :=
    PCP.MRLowDegree.Lemma82Provider.lemma82Provider_goingUp (K := K) (F := F) (k := k)
      (d0 := d0) hK hFq (fun a => 𝒮.consistency a)
      (fun a {η} hη hcons' hfeas =>
        goingUpLemma82ListProvider (K := K) (d0 := d0) hk localPolynomial hdeg
          hSameCarrier a hη hcons' hfeas hK hFq)
  -- (5) the §6.2 transport tuple: conditional-density
  -- cover + the Cor 5.6 sampler-variance bound.
  have htrans := goingUpTransport (K := K) (d0 := d0) hk s B localPolynomial
  exact exists_planeOracleGoingUpLinearDatum_of_geometry s B A 𝒮 hcons hFregime hd1 prov
    hSZ (by rw [← hδ]; exact hδ_hi) (by rw [← hδ]; exact hmargin) hK hFq
    htrans.Samp htrans.density htrans.hcoverPair htrans.hvar

/--
**Implicit source theorem inside paper Lemma 8.3.**

Paper source: §8.3.  After Lemma 8.2 supplies the
quadratic decoder curve `f(ρ) = ρ² - 3δ₀`, the paper says:

* "Apply lemma 6.1 on lemma 8.2" to obtain a short list
  `Q₁, …, Q_t` and the linear cover
  `Pr[¬C ∨ explained] ≥ 1 - θ₀` for the original hyperplane-point consistency
  event `C`;
* then apply Lemma 6.3, using Corollary 5.6, to consolidate this list.

The formalization names the first bullet because `goingUp_of_linearDatum` needs the
linear sample-space datum, not just the final existential polynomial.  This theorem
states that, from the concrete Section 9 inputs, such a
`PlaneOracleGoingUpLinearDatum` exists.  Its fields contain the Lemma 6.1 list, the linear
consistency mass, the cover event, and the distributional-oracle transport/density
certificate.

This is kept separate from `Lemma82OracleInput`: that datum is the
quadratic Lemma 8.2 pair-intersection experiment,
whereas this theorem produces the linear Lemma 8.3 datum that feeds Lemma 6.3.
The construction is the geometry-family assembly
`exists_planeOracleGoingUpLinearDatum_of_geometryFamily`.
-/
theorem exists_planeOracleGoingUpLinearDatum_of_lemma82ListDecoding
    {k m d0 : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (hSameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    {γ : ℝ}
    (hmass : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
        mrLemma9Section8LocalAgreementAvg
          (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk s B A) localPolynomial)
    (hFregime : 2 * k * d0 + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ 2 * k * d0)
    -- **§7.4 large-clique field regime**: the standing
    -- `1048576·(k+1)·d₀ ≤ |F|` (and `1 ≤ d₀`) that the chosen-frame
    -- `Lemma73Carrier.largeClique_to_polynomial` and the Lemma 7.3/7.4 list
    -- construction need to build `L` (distinct Lagrange node scalars,
    -- slice/direction cardinalities).
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (hδ_hi : γ - mrLemma9GoingUpPreviousLoss K F k d0 < 1)
    -- **§8.3 strict locality margin (paper θ-scale `θ₀ < δ` with margin).**
    -- `2ε₀ + √(51ε₀) ≤ δ`.  The weaker
    -- `6ε₀ ≤ (δ−ε₀)²` would be one `ε₀` too weak: at
    -- equality it forces every feasible cover loss `δcov ≥ ε₀+√(51ε₀)` to leave a
    -- non-positive cover mass `δ − δcov`.  With this margin the canonical cover
    -- loss `δcov := ε₀ + √(51ε₀)` gives `δ' = 2ε₀` and clears all Lemma 6.1 / 6.3
    -- numeric obligations (`exists_planeOracleGoingUpLinearDatum_of_geometry`).
    (hmargin :
      2 * goingUpCoverRadius K F k d0 +
        Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤
        γ - mrLemma9GoingUpPreviousLoss K F k d0)
    -- **Subfield-size floor** `|K| ≥ 2⁴⁸`, which gives the cover budget `2 < |K|·ρ⁴`
    -- (`goingUpCoverBudget_of_cardK`).
    (hK : 281474976710656 ≤ Fintype.card K) :
    ∃ _ : PlaneOracleGoingUpLinearDatum.{_, _, u} (K := K) (F := F) s B A γ, True := by
  classical
  -- The §8.3 source datum is produced by the `Type*`-polymorphic
  -- geometry assembly `exists_planeOracleGoingUpLinearDatum_of_geometryFamily`:
  -- the going-up `SubspaceLDTSystem` (`goingUpHyperplaneSystem`), its §8.1
  -- consistency identity (`goingUpHyperplaneSystem_consistency_eq`), and its
  -- system Schwartz–Zippel bound (`goingUpHyperplaneSystem_hSZ`), all
  -- fed through `exists_planeOracleGoingUpLinearDatum_of_geometry`.
  -- With `F : Type u`
  -- the geometry sample space `Σ h, (Fin k → F)`
  -- lives at `u`, which is exactly the `Pair` universe of the produced datum.
  exact exists_planeOracleGoingUpLinearDatum_of_geometryFamily hk s B A localPolynomial
    hdeg hSameCarrier hmass hFregime hd1 hFq hδ_hi hmargin hK

/--
Choice form of `exists_planeOracleGoingUpLinearDatum_of_lemma82ListDecoding`,
used in the proof of `planeOracleGoingUpBoundary`.
-/
noncomputable def planeOracleGoingUpLinearDatum_of_lemma82ListDecoding
    {k m d0 : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (hSameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    {γ : ℝ}
    (hmass : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
        mrLemma9Section8LocalAgreementAvg
          (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk s B A) localPolynomial)
    (hFregime : 2 * k * d0 + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ 2 * k * d0)
    -- **§7.4 large-clique field regime**: the standing
    -- `1048576·(k+1)·d₀ ≤ |F|` (and `1 ≤ d₀`) that the chosen-frame
    -- `Lemma73Carrier.largeClique_to_polynomial` and the Lemma 7.3/7.4 list
    -- construction need to build `L` (distinct Lagrange node scalars,
    -- slice/direction cardinalities).
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (hδ_hi : γ - mrLemma9GoingUpPreviousLoss K F k d0 < 1)
    -- **§8.3 strict locality margin (paper θ-scale `θ₀ < δ` with margin).**
    -- `2ε₀ + √(51ε₀) ≤ δ`; the weaker
    -- `6ε₀ ≤ (δ−ε₀)²` would be one `ε₀` too weak.
    (hmargin :
      2 * goingUpCoverRadius K F k d0 +
        Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤
        γ - mrLemma9GoingUpPreviousLoss K F k d0)
    -- **Subfield-size floor** `|K| ≥ 2⁴⁸`, which gives the cover budget `2 < |K|·ρ⁴`
    -- (`goingUpCoverBudget_of_cardK`).
    (hK : 281474976710656 ≤ Fintype.card K) :
    PlaneOracleGoingUpLinearDatum (K := K) (F := F) s B A γ :=
  Classical.choose
    (exists_planeOracleGoingUpLinearDatum_of_lemma82ListDecoding
      (K := K) (F := F) (k := k) (m := m) (d0 := d0) hk s B A
      localPolynomial hdeg hSameCarrier hmass hFregime hd1 hFq
      hδ_hi hmargin hK)

/--
**Section 8: construction of the linear Lemma 8.3 datum.**

This is the assembly of the linear consistency event,
the Lemma 6.1 cover obtained from the Lemma 8.2 decoder curve and §7.4
large-clique list, and the §6.3 transport/density fields.  It keeps the
quadratic `Lemma82OracleInput.consistentPair` mass separate from the linear
consistency source.
-/
def planeOracleGoingUpLinearDatum_of_boundaryInputs
    {k m d0 : ℕ} (hk : 2 ≤ k)
    (s : SubfieldAffineFlat K F (k + 1) m)
    (B : ManifoldAmbient F m → F) (A : PlowDimPlanePointOracle K F m d0)
    [Nonempty (PlowDimRepresentedHyperplaneIndex K F k)]
    (localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (hdeg : ∀ i, (localPolynomial i).totalDegree ≤ k * d0)
    (hSameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    {γ : ℝ}
    (hmass : γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
        mrLemma9Section8LocalAgreementAvg
          (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
            (K := K) (F := F) (d0 := d0) hk s B A) localPolynomial)
    (hFregime : 2 * k * d0 + 3 ≤ Fintype.card F)
    (hd1 : 1 ≤ 2 * k * d0)
    -- **§7.4 large-clique field regime**: the standing
    -- `1048576·(k+1)·d₀ ≤ |F|` (and `1 ≤ d₀`) that the chosen-frame
    -- `Lemma73Carrier.largeClique_to_polynomial` and the Lemma 7.3/7.4 list
    -- construction need to build `L` (distinct Lagrange node scalars,
    -- slice/direction cardinalities).
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    (hδ_hi : γ - mrLemma9GoingUpPreviousLoss K F k d0 < 1)
    -- **§8.3 strict locality margin (paper θ-scale `θ₀ < δ` with margin).**
    -- `2ε₀ + √(51ε₀) ≤ δ`; the weaker
    -- `6ε₀ ≤ (δ−ε₀)²` would be one `ε₀` too weak.
    (hmargin :
      2 * goingUpCoverRadius K F k d0 +
        Real.sqrt (51 * goingUpCoverRadius K F k d0) ≤
        γ - mrLemma9GoingUpPreviousLoss K F k d0)
    -- **Subfield-size floor** `|K| ≥ 2⁴⁸`, which gives the cover budget `2 < |K|·ρ⁴`
    -- (`goingUpCoverBudget_of_cardK`).
    (hK : 281474976710656 ≤ Fintype.card K) :
    PlaneOracleGoingUpLinearDatum (K := K) (F := F) s B A γ := by
  exact
    planeOracleGoingUpLinearDatum_of_lemma82ListDecoding
      (K := K) (F := F) (k := k) (m := m) (d0 := d0) hk s B A
      localPolynomial hdeg hSameCarrier hmass hFregime hd1 hFq
      hδ_hi hmargin hK

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
**§6.3 cover-mass field-size budget, monotone in the going-up dimension.**

The §8.3 consolidation cover-mass Chebyshev step needs the corollary-5.6 sampler
quality `2 < |K|·ε₀²` at the cover scale `ε₀² = 2kd₀/|F|`
(`hcoverBudget : 2 < |K|·(2kd₀/|F|)²`, the `1/Δ(ε₀) = |K|·ε₀²` lower bound of the
sampler whose variance is `1/|K| = 1/|H|` by Lemma 5.5/Corollary 5.6).  This budget
increases in `k` (the factor `k²`), so a single `k`-independent instance at the base
dimension `k = 2`, `hMD : |F|² < 8·|K|·d₀²`, implies it for every `k ≥ 2`.

`hMD` reads the paper's regime `m·d ≥ |F|^{1−o(1)}` together with the subfield budget
`|H| ≥ ω(m⁸)` at the cover scale.  It bounds `|F|` above in terms of `|K|`, so it fails
when `K = F`; `planeOracleGoingUpBoundary` therefore uses the
`|F|`-independent budget `goingUpCoverBudget_of_cardK` instead.
-/
theorem coverBudget_of_hMD
    {k d0 : ℕ}
    (hk : 2 ≤ k)
    (hF_pos : 0 < Fintype.card F)
    (hMD : (Fintype.card F) ^ 2 < 8 * Fintype.card K * d0 ^ 2) :
    (2 : ℝ) < (Fintype.card K : ℝ) *
        (((2 * k * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ 2 := by
  have hcFR : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hF_pos
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hMDR : (Fintype.card F : ℝ) ^ 2 <
      8 * (Fintype.card K : ℝ) * (d0 : ℝ) ^ 2 := by exact_mod_cast hMD
  have hcast : (((2 * k * d0 : ℕ) : ℝ)) = 2 * (k : ℝ) * (d0 : ℝ) := by push_cast; ring
  rw [hcast, div_pow, mul_div_assoc', lt_div_iff₀ (by positivity)]
  have hcKnn : (0 : ℝ) ≤ (Fintype.card K : ℝ) := by positivity
  have hd0nn : (0 : ℝ) ≤ (d0 : ℝ) := by positivity
  nlinarith [hMDR, hk2, hcKnn, hd0nn, sq_nonneg ((k : ℝ) - 2),
    mul_nonneg hcKnn (sq_nonneg (d0 : ℝ)),
    mul_nonneg hcKnn (mul_nonneg (sq_nonneg (d0 : ℝ)) (sq_nonneg ((k : ℝ) - 2)))]

omit [Fintype Fˣ] in
/--
The global Section 8 going-up step `PlaneOracleGoingUpBoundary`.

For one flat-indexed `(k+1)`-flat, the concrete represented hyperplane
restriction datum records the uniformity comparison
(`consistency_le_average`), and the going-up step gives `Claim1[k+1]` from
`Claim2[k]` on every restriction.

This goes through the linear form of Lemma 8.3,
`goingUp_of_linearDatum`, via the explicit `PlaneOracleGoingUpLinearDatum`.
That datum keeps the Lemma 6.3 consistency event separate from the
quadratic Lemma 8.2 eq.(5) pair-intersection event: identifying the `δ²` mass of the
latter with the `δ` mass of the former would be false.
-/
theorem planeOracleGoingUpBoundary
    {k d0 : ℕ} (hk : 2 ≤ k)
    -- **Paper field-size regime.** The standing
    -- Theorems 1/2 field-size bound `1048576·q·d₀ ≤ |F|` at the going-up dimension
    -- `q = k+1`, plus `1 ≤ d₀`.  Supplied from the global Lemma 9.1 assumptions.
    (hd0 : 1 ≤ d0)
    (hFq : 1048576 * (k + 1) * d0 ≤ Fintype.card F)
    -- **Subfield-size floor** `|K| ≥ 2⁴⁸`.  The `|F|`-independent cover budget
    -- `2 < |K|·ρ⁴` (`goingUpCoverBudget_of_cardK`) needs only this bound and no upper bound
    -- on `|F|` in terms of `|K|` (such a bound would fail when `K = F`).
    (hK : 281474976710656 ≤ Fintype.card K) :
    PlaneOracleGoingUpBoundary (K := K) (F := F) k d0 := by
  classical
  -- Canonical going-up assembler for the plane oracle, supplying the
  -- same-carrier consistency of the *concrete* going-up decoder family from the
  -- plane-table stability `hstable` (rather than assuming it for an arbitrary
  -- family, which is false).  `hstable` is passed into the
  -- `value`/`heval` plane-table well-definedness (Lemma 7.1).
  intro m _hk s B A hstable
  set surfaceNext :=
    plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A with hsurf
  set hRestrict :=
    plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
      (K := K) (F := F) (d0 := d0) hk s B A with hres
  -- `.Hyperplane` for this restriction datum is definitionally the represented
  -- hyperplane index type.
  intro hClaim2 γ hγ_pos hγ_le
  let := hRestrict.hyperplaneFintype
  by_cases hcard : Fintype.card hRestrict.Hyperplane = 0
  · have havg_zero :
        Probability.avg (fun h : hRestrict.Hyperplane =>
          (hRestrict.restrictedSurface h).consistency) = 0 := by
      unfold Probability.avg
      simp [hcard]
    have hsurface_nonpos : surfaceNext.consistency ≤ 0 := by
      simpa [havg_zero] using hRestrict.consistency_le_average
    have hγ_nonpos : γ ≤ 0 := hγ_le.trans hsurface_nonpos
    nlinarith
  · have hNonempty : Nonempty hRestrict.Hyperplane :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
    have : Nonempty hRestrict.Hyperplane := hNonempty
    have : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) := hNonempty
    -- Per-carrier going-up decoder (Claim 9.1.2 ambient
    -- per-hyperplane decoder): each carrier carries one Claim2 decoder
    -- (its representative chart's), re-expressed in every chart by the affine
    -- chart change.  Same-carrier consistency is therefore by construction.
    let localPolynomial : PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F :=
      goingUpCarrierFamily (K := K) (F := F) hk s B A hClaim2
    have hdegree :
        ∀ i, (localPolynomial i).totalDegree ≤ k * d0 :=
      goingUpCarrierFamily_totalDegree_le hk s B A hClaim2
    -- Paper Lemma 7.1 plane-table consistency, by construction (nothing to
    -- check: the family is the represented form of
    -- carrier-keyed polynomial views).
    have hSameCarrier :
        Section8.DistinctNonedge.sameCarrierConsistent
          (K := K) (F := F) (k := k) localPolynomial :=
      goingUpCarrierFamily_sameCarrierConsistent hk s B A hClaim2
    have hmass :
        γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
          Probability.avg (fun h : hRestrict.Hyperplane =>
            (hRestrict.restrictedSurface h).pointAgreement
              (localPolynomial h)) :=
      goingUpCarrierFamily_avg_mass hk s B A hstable hClaim2 hγ_le
    let loss := mrLemma9GoingUpPreviousLoss K F k d0
    let thetaNext := mrLemma9DimensionTheta K F (k + 1) d0
    by_cases hlower_pos : 0 < γ - loss
    · -- The going-up mass in the linear form of Lemma 8.3: `γ − loss` is at most
      -- the §8 local agreement average.
      have hmassLocal :
          γ - loss ≤ mrLemma9Section8LocalAgreementAvg hRestrict localPolynomial := by
        simpa [mrLemma9Section8LocalAgreementAvg, loss] using hmass
      -- **Paper field-size / δ-budget regime.**
      -- The going-up degree fit `hFregime` and `hd1` are pure field-size facts in
      -- the standing regime `1048576·(k+1)·d₀ ≤ |F|` (passed as `hFq`/`hd0`).
      have hFregime : 2 * k * d0 + 3 ≤ Fintype.card F :=
        PCP.MRLowDegree.goingUpRegime_card_bound (F := F) hd0 hFq
      have hd1 : 1 ≤ 2 * k * d0 := PCP.MRLowDegree.goingUpRegime_pos hk hd0
      have hδ_hi : γ - mrLemma9GoingUpPreviousLoss K F k d0 < 1 := by
        -- `γ ≤ consistency ≤ 1` and `loss = (8k−10)·θ_k > 0` (since `k ≥ 2` gives
        -- `8k−10 ≥ 6 > 0` and `θ_k > 0`), so `γ − loss < γ ≤ 1`.
        have hcons1 :
            (plowDimPlaneOracleFlatSurface (K := K) (F := F) (d0 := d0) s B A).consistency ≤ 1 :=
          eventProb_le_one _
        have hloss_pos : 0 < mrLemma9GoingUpPreviousLoss K F k d0 := by
          rw [mrLemma9GoingUpPreviousLoss]
          have hθ : 0 < mrLemma9DimensionTheta K F k d0 := mrLemma9DimensionTheta_pos K F k d0
          have hk6 : (6 : ℝ) ≤ 8 * (k : ℝ) - 10 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          nlinarith
        linarith [hγ_le, hcons1, hloss_pos]
      -- **Split the positive case at the §8.3 budget threshold `√(51ε₀) < δ−2ε₀`
      -- (at the datum scale `Δ = 16ε₀` the canonical cover-loss margin
      -- is `√(51ε₀)`).**
      -- The strict locality margin `2ε₀ + √(51ε₀) ≤ δ` is not a field-size fact (γ
      -- can be arbitrarily small in the positive case); it holds automatically on
      -- the large-δ side of the threshold, while the small-δ side closes with
      -- `P = 0` (the going-up target `δ − 2θ_{k+1} ≤ 0`), mirroring the
      -- `0 < γ − loss` negative case.
      by_cases hbud :
          Real.sqrt (51 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) <
            (γ - mrLemma9GoingUpPreviousLoss K F k d0) -
              2 * PCP.MRLowDegree.goingUpCoverRadius K F k d0
      · -- Large-δ case: the locality window and strict margin hold automatically.
        -- the strict locality margin `2ρ + √(51ρ) ≤ δ`, from the threshold.
        have hmargin :
            2 * PCP.MRLowDegree.goingUpCoverRadius K F k d0 +
              Real.sqrt (51 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) ≤
              γ - mrLemma9GoingUpPreviousLoss K F k d0 := by
          linarith [hbud]
        -- §6.3 cover-mass Chebyshev budget: `2 < |K|·ρ⁴` (`goingUpCoverBudget_of_cardK`)
        -- follows from the subfield floor `hK` alone, with no relation to `|F|`; it is
        -- discharged inside the datum construction, so only `hK` is passed here.
        let linearDatum : PlaneOracleGoingUpLinearDatum
            (K := K) (F := F) (k := k) (m := m) (d0 := d0) s B A γ :=
          planeOracleGoingUpLinearDatum_of_boundaryInputs
            (K := K) (F := F) (k := k) (d0 := d0) hk s B A
            localPolynomial hdegree hSameCarrier hmassLocal
            hFregime hd1 hFq hδ_hi hmargin hK
        simpa [surfaceNext, loss, thetaNext, mrLemma9GoingUpPreviousLoss] using
          goingUp_of_linearDatum
            (K := K) (F := F) (k := k) (d0 := d0) s B A linearDatum
      · -- Small-δ case: `δ ≤ 2ρ + √(51ρ) ≤ 2θ_{k+1}` (the fourth-root scale of θ
        -- dominates the cover radius `ρ`), so the going-up target is `≤ 0`
        -- and the conclusion holds with `P = 0` (mirroring the negative case).
        refine ⟨0, by simp, ?_⟩
        have hsmall :
            γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
              2 * PCP.MRLowDegree.goingUpCoverRadius K F k d0 +
                Real.sqrt (51 * PCP.MRLowDegree.goingUpCoverRadius K F k d0) := by
          have := not_lt.mp hbud; linarith
        have h2θ :
            γ - mrLemma9GoingUpPreviousLoss K F k d0 ≤
              2 * mrLemma9DimensionTheta K F (k + 1) d0 :=
          PCP.MRLowDegree.goingUpCoverRadius_delta_le_two_theta_of_small
            (K := K) (F := F) (k := k) (d0 := d0) hFq hsmall
        have htarget_nonpos : γ - (loss + 2 * thetaNext) ≤ 0 := by
          have hloss_eq : loss = mrLemma9GoingUpPreviousLoss K F k d0 := rfl
          rw [hloss_eq]; simp only [thetaNext]; linarith [h2θ]
        exact htarget_nonpos.trans (surfaceNext.pointAgreement_nonneg 0)
    · refine ⟨0, by simp, ?_⟩
      have hlower_nonpos : γ - loss ≤ 0 := le_of_not_gt hlower_pos
      have htheta_nonneg : 0 ≤ thetaNext :=
        mrLemma9DimensionTheta_nonneg K F (k + 1) d0
      have htarget_nonpos : γ - (loss + 2 * thetaNext) ≤ 0 := by
        nlinarith
      exact htarget_nonpos.trans (surfaceNext.pointAgreement_nonneg 0)

/-! ## Assembly: Lemma 9.1 from the base and the three step statements -/

omit [Fintype Fˣ] in
/--
Lemma 9.1 of the paper in the global flat-indexed
plane-oracle form, assembled from the dimension-two base and the three
universal Section 6/8 step statements.
-/
theorem planeOracleLemma91
    {d0 : ℕ} (hd0 : 1 ≤ d0)
    (hF : ∀ {q : ℕ}, 2 ≤ q → 1048576 * q * d0 ≤ Fintype.card F)
    -- **Subfield-size floor** `|K| ≥ 2⁴⁸`.
    (hK : 281474976710656 ≤ Fintype.card K)
    (hres : ∀ {q : ℕ}, 2 ≤ q →
      PlaneOracleSection6ListResidual (K := K) (F := F) q d0) :
    PlaneOracleLemma91 (K := K) (F := F) d0 :=
  planeOracleLemma91_of_boundaries
    (K := K) (F := F) (d0 := d0)
    (planeOracleClaim2At_two (K := K) (F := F) (d0 := d0))
    (fun hq => planeOracleClaim1ToClaim2ListBoundary_of_residual
      (K := K) (F := F) (d0 := d0) hq (hres hq))
    (fun hq => planeOracleClaim1ToClaim2SelectionBoundary
      (K := K) (F := F) (d0 := d0) hq)
    (fun hk => planeOracleGoingUpBoundary
      (K := K) (F := F) (d0 := d0) hk hd0
      (hF (by omega)) hK)

omit [Fintype Fˣ] in
/--
The geometric part of Lemma 6.1 for the flat-indexed plane oracle:
the bivariate Schwartz--Zippel point/plane *leak* bound.

Paper source: Lemma 6.1.  For one
flat-indexed surface `(s, B, A)` and its canonical raw heavy list, the
probability that the sampled plane accepts, the raw list explains the sampled
*point*, yet no raw candidate explains the whole sampled *plane*, is at most the
Schwartz--Zippel collision `ε₀ = sqrt(2(q-1)d/|F|)` plus the degenerate-direction mass
`Pr[y₁,y₂ dependent]`.  The proof reduces the leak to
`leak ≤ ε₀ + Pr[y₁,y₂ dependent]` via:

* the per-candidate Schwartz--Zippel bound
  `Section6.planeOracleFlatCanonicalCandidateNonbadLeak_le_candidateSzipCollision`
  (each nondependent candidate leak `≤ 2(q-1)d/|F|`), fed to
* the tight Plotkin union bound
  `Section6.eventProb_planeOracleFlatCanonicalRawPointPlaneNonbadLeak_le_szipLoss`
  (`|Raw| ≤ 2/θ_q`, so the nondegenerate leak `≤ (2/θ_q)·ε₀² ≤ ε₀`, with **no**
  degenerate term — the paper's `Pr[C ∧ P | ¬S] ≤ t·d'/|F| ≤ ε₀`).

The per-candidate bound uses the flat fiber/quotient construction
`Section6.planeOracleFlatNondegenerateCandidateLeakFiberSzipData_of_degree`
(the flat analogue of
`plowDimSection6FixedCoreNondegenerateAffinePlaneFiberQuotient_of_mem_canonicalRawList`,
re-parametrising the nondependent sample space as `Fiber × (Fin 2 → F)`).

The degenerate-direction mass `Pr[y₁,y₂ dependent] ≤ 2/|K|^{q-1}` is not absorbed into
`ε₀`: the paper charges it separately, inside the eighth-root `2/|H|` error summand of
Theorem 1, so the right-hand side keeps it as a separate term.
-/
theorem planeOracleFlatPointPlaneLeak_residual
    {q m d0 : ℕ}
    (hq : 2 ≤ q)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B A)
    (htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    eventProb (fun sample : PlowDimPlanePointSample K F q =>
        Section6.planeOracleFlatAccept
          (K := K) (F := F) (d0 := d0) s B A sample ∧
          Section6.planeOracleFlatRawPointExplained
            (K := K) (F := F) (d0 := d0) s B
            (Section6.planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
            sample ∧
          ¬ Section6.planeOracleFlatRawPlaneExplained
            (K := K) (F := F) (d0 := d0) s B A
            (Section6.planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
            sample) ≤
      plowDimSection6SzipLoss F q d0 +
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) := by
  classical
  -- The point/plane leak event is exactly the raw point/plane leak for the
  -- canonical list (`planeOracleFlatRawPointPlaneLeak`).
  have hleak_eq :
      (fun sample : PlowDimPlanePointSample K F q =>
        Section6.planeOracleFlatAccept
          (K := K) (F := F) (d0 := d0) s B A sample ∧
          Section6.planeOracleFlatRawPointExplained
            (K := K) (F := F) (d0 := d0) s B
            (Section6.planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
            sample ∧
          ¬ Section6.planeOracleFlatRawPlaneExplained
            (K := K) (F := F) (d0 := d0) s B A
            (Section6.planeOracleFlatCanonicalRawList
              (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
            sample) =
      Section6.planeOracleFlatRawPointPlaneLeak
        (K := K) (F := F) (d0 := d0) s B A
        (Section6.planeOracleFlatCanonicalRawList
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one) := by
    rfl
  rw [hleak_eq]
  -- The *nondegenerate* point/plane leak of the canonical list is at most `ε₀`, with no
  -- degenerate-direction term: the paper's Lemma 6.1 estimate `Pr[C ∧ P | ¬S] ≤ t·d'/|F| ≤ ε₀`,
  -- from the per-candidate Schwartz–Zippel bound and the Plotkin size bound.
  have hnonbad :
      eventProb (Section6.planeOracleFlatRawPointPlaneNonbadLeak
          (K := K) (F := F) (d0 := d0) s B A
          (Section6.planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)) ≤
        plowDimSection6SzipLoss F q d0 :=
    Section6.eventProb_planeOracleFlatCanonicalRawPointPlaneNonbadLeak_le_szipLoss
      (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one htheta_le_four
      (fun P hPmem =>
        Section6.planeOracleFlatCanonicalCandidateNonbadLeak_le_candidateSzipCollision
          (K := K) (F := F) (d0 := d0) hq s B A hstable hdegree_lt_one P hPmem)
  -- Split: leak ≤ nondegenerate leak + degenerate mass; `hnonbad` bounds the nondegenerate
  -- part by `ε₀`.
  have hsplit :
      eventProb (Section6.planeOracleFlatRawPointPlaneLeak
          (K := K) (F := F) (d0 := d0) s B A
          (Section6.planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)) ≤
        eventProb (Section6.planeOracleFlatRawPointPlaneNonbadLeak
          (K := K) (F := F) (d0 := d0) s B A
          (Section6.planeOracleFlatCanonicalRawList
            (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)) +
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
          manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) :=
    Section6.eventProb_planeOracleFlatRawPointPlaneLeak_le_nonbad_add_bad
      (K := K) (F := F) (d0 := d0) s B A
      (Section6.planeOracleFlatCanonicalRawList
        (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
  -- Lemma 6.1 bound, as in the paper: the represented-sampler leak is the nondegenerate leak
  -- `ε₀` plus the degenerate-direction mass `Pr[y₁,y₂ dependent]`, which the paper charges
  -- separately, inside the eighth-root `2/|H|` error summand.
  refine hsplit.trans ?_
  gcongr

omit [Fintype Fˣ] in
/--
Construct the Lemma 6.1/6.2 list-production residual for the flat-indexed plane
oracle in the paper field-size regime, from the Schwartz--Zippel
point/plane leak bound.

Paper source: Lemmas 6.1 and 6.2, with the
standing field-size assumption (`|K| ≥ 2⁴⁸`, `|F| ≥ 2²⁰·q·d₀`, `d₀ ≥ 1`) of
Theorem 1.  The regime fields (`hdegree_lt_one`, `htheta_le_four`) and the
patch-collision budget are discharged from the field bounds, and
`hRawFull` is reduced to the point/plane leak bound
`planeOracleFlatPointPlaneLeak_residual` via the flat lemma
`Section6.planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_pointPlaneLeak`.

The hypothesis `hPatchedStable` states that the patched Lemma 6.1 surface inherits
plane-table consistency from `(s, B, A)`; it is a paper step that this theorem takes as
an input.
-/
theorem planeOracleSection6ListResidual_of_regime
    {q d0 : ℕ} (hq : 2 ≤ q) (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * q * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {m : ℕ}
        (s : SubfieldAffineFlat K F q m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0)
        (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0)
            (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
            (Section6.planeOracleFlatCanonicalPatchedWord
              (K := K) (F := F) (d0 := d0) s B hdeg)
            (Section6.planeOracleFlatOracle
              (K := K) (F := F) (d0 := d0) s A)) :
    PlaneOracleSection6ListResidual (K := K) (F := F) q d0 := by
  classical
  have hdegree_lt_one :
      ∀ {m : ℕ} (_s : SubfieldAffineFlat K F q m),
        ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 := by
    intro m _s
    exact mrLemma9PlaneOracle_degree_lt_one_of_card_ge (F := F) hF
  have htheta_le_four : mrLemma9DimensionTheta K F q d0 ≤ 4 :=
    mrLemma9DimensionTheta_le_four_of_card_ge (K := K) (F := F) (q := q) (d0 := d0) hK hF
  -- The patch-collision budget `(2(q-1)d+1)/|F| ≤ sqrt(2(q-1)d/|F|)`, discharged
  -- from `1 ≤ (q-1)d₀` and the field-size lower bound.
  have hN1 : 1 ≤ (q - 1) * d0 := by
    have hq1 : 1 ≤ q - 1 := by omega
    calc 1 = 1 * 1 := by ring
      _ ≤ (q - 1) * d0 := Nat.mul_le_mul hq1 hd0
  have hcard : 2 * ((q - 1) * d0) + 3 ≤ Fintype.card F := by
    -- 2·((q-1)d₀)+3 ≤ 1048576·q·d₀ ≤ |F|, from 1 ≤ q·d₀ and q ≥ 2.
    have hqd : (q - 1) * d0 ≤ q * d0 := Nat.mul_le_mul (Nat.sub_le q 1) (le_refl d0)
    have hge : 1 ≤ q * d0 := by
      calc 1 = 1 * 1 := by ring
        _ ≤ q * d0 := Nat.mul_le_mul (by omega) hd0
    have hbig : 2 * (q * d0) + 3 ≤ 1048576 * q * d0 := by nlinarith [hge]
    omega
  have hpatch_collision :
      plowDimSection6PatchCollisionBudget F q d0 ≤
        plowDimSection6SzipLoss F q d0 :=
    @PCP.MRLowDegree.plowDimSection6PatchCollisionBudget_le_SzipLoss_of_card_ge
      F _ _ q d0 hN1 hcard
  refine
    { hdegree_lt_one := hdegree_lt_one
      htheta_le_four := htheta_le_four
      hPatchedStable := ?_
      hRawFull := ?_ }
  · intro m s B A _hdeg hstable
    exact hPatchedStable s B A _hdeg hstable
  · intro m s B A hstable hdeg hClaim1Patched
    -- The Lemma 6.1 raw full-explanation estimate carries the
    -- represented degenerate-direction mass `eventProb(manifoldDirectionPairBad)`
    -- as its extra `badLoss`; the residual bounds the leak by `ε₀ + that mass`.
    have hcore :
        1 - (plowDimSection6Claim1RawLoss K F q d0 +
            eventProb (fun sample : PlowDimPlanePointSample K F q =>
              manifoldDirectionPairBad (K := K) (F := F) (m := q) sample)) ≤
          eventProb (fun sample : PlowDimPlanePointSample K F q =>
            ¬ Section6.planeOracleFlatAccept
                (K := K) (F := F) (d0 := d0) s B A sample ∨
              ListSoundness.goodIndexedEvent
                (Section6.planeOracleFlatCanonicalRawList
                  (K := K) (F := F) (d0 := d0) s B hdeg).candidates
                (Section6.planeOracleFlatExplains
                  (K := K) (F := F) (d0 := d0) s A)
                sample) :=
      Section6.planeOracleFlatCanonical_raw_full_explained_from_modifiedClaim1_of_pointPlaneLeak
        (K := K) (F := F) (d0 := d0)
        hq s B A hdeg hClaim1Patched htheta_le_four hpatch_collision
        (planeOracleFlatPointPlaneLeak_residual
          (K := K) (F := F) (d0 := d0) hq s B A hstable htheta_le_four hdeg)
    -- Weaken `eventProb(bad)` to its closed-form bound `2/|K|^{q-1}`, the paper's
    -- `Pr[y₁,y₂ dependent] ≤ 2/|H|` charge.
    have hbad_le :
        eventProb (fun sample : PlowDimPlanePointSample K F q =>
            manifoldDirectionPairBad (K := K) (F := F) (m := q) sample) ≤
          2 / (Fintype.card K : ℝ) ^ (q - 1) :=
      eventProb_manifoldDirectionPairBad_le_two_div_pred
        (K := K) (F := F) (m := q) (by omega)
    refine le_trans ?_ hcore
    linarith [hbad_le]

omit [Fintype Fˣ] in
/--
Dimension-*bounded* Lemma 9.1: `Claim2[N]` for a fixed maximum
dimension `N`, assembled from the dimension-two base and the three
Section 6/8 step statements, under a *single* field-size bound `1048576·N·d₀ ≤ |F|`.

This matches the paper's regime: the field is large relative to the
ambient dimension `N` of the represented tester, so the per-`q` field bounds
needed by the induction (`1048576·q·d₀ ≤ |F|` for `2 ≤ q ≤ N`) all follow by
monotonicity from the single bound at `q = N` (Theorem 1).
-/
theorem planeOracleClaim2At_bounded_of_regime
    {d0 N : ℕ} (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : 1048576 * N * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m : ℕ}
          (s : SubfieldAffineFlat K F q m)
          (B : ManifoldAmbient F m → F)
          (A : PlowDimPlanePointOracle K F m d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B A →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B hdeg)
              (Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A)) :
    ∀ {q : ℕ}, 2 ≤ q → q ≤ N →
      PlaneOracleClaim2At (K := K) (F := F) q d0 := by
  -- per-dimension field bound: for q ≤ N, 1048576·q·d₀ ≤ 1048576·N·d₀ ≤ |F|
  have hFq : ∀ {q : ℕ}, q ≤ N → 1048576 * q * d0 ≤ Fintype.card F := by
    intro q hqN
    have : 1048576 * q * d0 ≤ 1048576 * N * d0 :=
      Nat.mul_le_mul_right d0 (Nat.mul_le_mul_left 1048576 hqN)
    omega
  intro q hq hqN
  exact
    planeOracleClaim1Claim2_bounded_of_steps
      (K := K) (F := F) (d0 := d0) (N := N)
      (planeOracleClaim2At_two (K := K) (F := F) (d0 := d0))
      (fun {q'} hq' hq'N =>
        Section9.claim91_1_of_listSelectionBoundaries
          (K := K) (F := F) (d0 := d0)
          (planeOracleClaim1ToClaim2ListBoundary_of_residual
            (K := K) (F := F) (d0 := d0) hq'
            (planeOracleSection6ListResidual_of_regime
              (K := K) (F := F) (d0 := d0) hq' hd0 hK (hFq hq'N)
              (hPatchedStable hq')))
          (planeOracleClaim1ToClaim2SelectionBoundary
            (K := K) (F := F) (d0 := d0) hq'))
      (fun {q'} hq' hq'N =>
        Section9.claim91_2_of_goingUpBoundary
          (K := K) (F := F) (d0 := d0) hq'
          (planeOracleGoingUpBoundary
            (K := K) (F := F) (d0 := d0) hq' hd0
            (hFq (by omega)) hK))
      hq hqN

omit [Fintype Fˣ] in
/--
Lemma 9.1 in the global flat-indexed plane-oracle form, assembled from
the dimension-two base and the three universal Section 6/8 step statements,
in the paper field-size regime.

The field-size hypotheses (`|K| ≥ 2⁴⁸`, `|F| ≥ 2²⁰·q·d₀` for every `q ≥ 2`,
`d₀ ≥ 1`) are the paper's standing assumptions for Lemma 9.1
(Theorem 1).  `hPatchedStable` is the plane-table-consistency
inheritance of the Lemma 6.1 patched surface, taken as a hypothesis.
-/
theorem planeOracleLemma91_unconditional
    {d0 : ℕ} (hd0 : 1 ≤ d0)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hF : ∀ {q : ℕ}, 2 ≤ q → 1048576 * q * d0 ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m : ℕ}
          (s : SubfieldAffineFlat K F q m)
          (B : ManifoldAmbient F m → F)
          (A : PlowDimPlanePointOracle K F m d0)
          (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0) s B A →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d0)
              (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d0) s B hdeg)
              (Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d0) s A)) :
    PlaneOracleLemma91 (K := K) (F := F) d0 :=
  planeOracleLemma91 (K := K) (F := F) (d0 := d0) hd0 (fun hq => hF hq) hK
    (fun hq => planeOracleSection6ListResidual_of_regime
      (K := K) (F := F) (d0 := d0) hq hd0 hK (hF hq) (hPatchedStable hq))

end Section9

end

end
end PCP.MRLowDegree
