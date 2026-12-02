import PCP.MRLowDegree.SpacePoint.Decoding.HighDegreePatching
import Codes.ReedMuller.LowDegreeExtractionAt
import Codes.ReedMuller.HeavyListExistence

/-!
# High-degree extraction from the Lemma 10.1 decoder

The first phase of Lemma 10.2 of Moshkovitz--Raz (MR), "Sub-Constant Error Low Degree Test
of Almost Linear Size", converts the Lemma 10.1 degree-`<= m*d0` decoder into a finite
high-degree list-decoding statement.
`PCP.MRLowDegree.SpacePoint.Decoding.HighDegreePatching` proves the patched-word
outside-heavy-list bound.  This file restates that bound as a thresholded extraction
statement for the list-decoding code, and proves the parameter arithmetic of Lemma 10.2.

The degree-consolidation step of Lemma 10.2, which prunes the degree-`<= m*d0` candidates
down to degree `<= d0`, is in `PCP.MRLowDegree.SpacePoint.Decoding.Final`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability Codes

noncomputable section

section DeltaFieldBudget

variable {F : Type*} [Fintype F]
variable {m d0 : ℕ}

/--
The Plotkin field-size hypothesis at a parameter `δ < 2` implies the finite
syntactic heavy-list existence hypothesis.
-/
theorem highDegree_div_card_lt_one_of_delta_field_budget
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hfield :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1 :=
  lt_of_le_of_lt hfield (by nlinarith [hδ_pos, hδ_lt_two])

end DeltaFieldBudget

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The canonical complete high-degree heavy list used in the first phase of
MR Lemma 10.2.
-/
def canonicalHighDegreeSpacePointHeavyList
    (B : ManifoldAmbient F m → F) (τ : ℝ)
    (hdegree_lt_one :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1) :
    LowDegreeHeavyList (K := F) (n := m) B (m * d0) τ :=
  lowDegreeHeavyListOfDegreeLtCard
    (K := F) (n := m) (d := m * d0) B τ hdegree_lt_one

/--
Thresholded high-degree extraction from MR Lemma 10.1.

If deterministic nonzero SpacePoint acceptance outside an arbitrary candidate
list is above the Lemma 10.1 decoding loss, the heavy threshold `τ`, and the
coordinate-power patching collision budget, then some omitted global
degree-`<= m*d0` polynomial has point agreement at least `τ`.
-/
theorem highDegreeSpacePointExtractionAt_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) {τ : ℝ}
    (H : LowDegreeHeavyList (K := F) (n := m) B (m * d0) τ)
    (hτ_nonneg : 0 ≤ τ) :
    LowDegreeExtractionAt
      (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
      B (manifoldNonzeroQuery (K := K) (F := F) (m := m))
      (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
      (m * d0) τ
      (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + τ +
        (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  exact
    LowDegreeExtractionAt.ofOutsideHeavyListBound
      (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
      (d := m * d0) H
      (by
        simpa using
          outside_highDegreeHeavyList_accept_prob_le_of_lemma10_1
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 B A H hτ_nonneg)

/--
Canonical finite high-degree extraction from Lemma 10.1.

When `m*d0 < |F|` in the usual Schwartz--Zippel sense, the complete
degree-`<= m*d0` heavy list is the finite set of all heavy global
Reed--Muller candidates, so the extraction theorem has no external list
parameter.
-/
theorem canonicalHighDegreeSpacePointExtractionAt_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) {τ : ℝ}
    (hdegree_lt_one :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hτ_nonneg : 0 ≤ τ) :
    LowDegreeExtractionAt
      (K := F) (Rand := ManifoldLDTNonzeroSample K F m) (n := m)
      B (manifoldNonzeroQuery (K := K) (F := F) (m := m))
      (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
      (m * d0) τ
      (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + τ +
        (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
  highDegreeSpacePointExtractionAt_of_lemma10_1
    (K := K) (F := F) (m := m) (d0 := d0)
    H10_1 hm hm3 B A
    (canonicalHighDegreeSpacePointHeavyList
      (F := F) (m := m) (d0 := d0) B τ hdegree_lt_one)
    hτ_nonneg

/--
Canonical high-degree outside-heavy-list bound from Lemma 10.1.
-/
theorem canonicalHighDegreeSpacePointOutsideHeavy_accept_bound_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) {τ : ℝ}
    (hdegree_lt_one :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hτ_nonneg : 0 ≤ τ) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B
            (canonicalHighDegreeSpacePointHeavyList
              (F := F) (m := m) (d0 := d0) B τ hdegree_lt_one).candidates R) ≤
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + τ +
        (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
  LowDegreeExtractionAt.outside_heavyList_prob_le
    (canonicalHighDegreeSpacePointExtractionAt_of_lemma10_1
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 B A hdegree_lt_one hτ_nonneg)
    (canonicalHighDegreeSpacePointHeavyList
      (F := F) (m := m) (d0 := d0) B τ hdegree_lt_one)

/--
The high-degree list-decoder certificate supplied by Lemma 10.1 and
the patched-word argument.

This is the degree-`<= m*d0` list phase before MR Lemma 10.2 performs
degree consolidation.  The list is canonical and complete, the outside-list
error is the Lemma 10.1 decoding loss plus the heavy threshold and patching
collision term, and the list-size bound is the Reed--Muller
Plotkin `2 / τ` bound.
-/
def canonicalHighDegreeSpacePointListDecoderCertificate_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) {τ : ℝ}
    (hdegree_lt_one :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hτ_pos : 0 < τ)
    (hfield :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ τ ^ (2 : ℕ) / 4) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTNonzeroSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (canonicalHighDegreeSpacePointHeavyList
          (F := F) (m := m) (d0 := d0) B τ hdegree_lt_one).candidates}
      F := by
  let H :=
    canonicalHighDegreeSpacePointHeavyList
      (F := F) (m := m) (d0 := d0) B τ hdegree_lt_one
  exact H.toListDecoderCertificate
    (manifoldNonzeroQuery (K := K) (F := F) (m := m))
    (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
    (listError :=
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 + τ +
        (((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ))
    (listSizeBudget := 2 / τ)
    (by
      simpa [H] using
        canonicalHighDegreeSpacePointOutsideHeavy_accept_bound_of_lemma10_1
          (K := K) (F := F) (m := m) (d0 := d0)
          H10_1 hm hm3 B A hdegree_lt_one (le_of_lt hτ_pos))
    (by
      simpa [H] using
        LowDegreeHeavyList.card_le_two_div_tau
          (K := F) (n := m) (d := m * d0) H hτ_pos hfield)

/--
Canonical high-degree heavy list at the paper parameter `δ`, with the
syntactic finite-list proof derived from the Plotkin field budget.
-/
def canonicalHighDegreeSpacePointHeavyListOfDelta
    (B : ManifoldAmbient F m → F) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hfield :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    LowDegreeHeavyList (K := F) (n := m) B (m * d0) δ :=
  canonicalHighDegreeSpacePointHeavyList (F := F) (m := m) (d0 := d0)
    B δ (highDegree_div_card_lt_one_of_delta_field_budget
      (F := F) (m := m) (d0 := d0) hδ_pos hδ_lt_two hfield)

/--
Paper-parameter high-degree list certificate with threshold `δ` and list-size
budget `2 / δ`.

The usual Plotkin field-size hypothesis `m*d0 / |F| <= δ^2 / 4`, together
with `δ < 2`, also supplies the syntactic finite-list existence hypothesis
`m*d0 / |F| < 1`.
-/
def canonicalHighDegreeSpacePointDeltaListDecoderCertificate_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hfield :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTNonzeroSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (canonicalHighDegreeSpacePointHeavyListOfDelta
          (F := F) (m := m) (d0 := d0) B hδ_pos hδ_lt_two hfield).candidates}
      F :=
  canonicalHighDegreeSpacePointListDecoderCertificate_of_lemma10_1
    (K := K) (F := F) (m := m) (d0 := d0)
    H10_1 hm hm3 B A
    (highDegree_div_card_lt_one_of_delta_field_budget
      (F := F) (m := m) (d0 := d0) hδ_pos hδ_lt_two hfield)
    hδ_pos hfield

/--
The high-degree heaviness threshold used in the paper's Lemma 10.2 list
production.  If `epsilon = 2^7 * Delta`, the list-decoding step uses
threshold `epsilon / 4`, giving the paper's list-size bound `2/(epsilon/4) =
8/epsilon`.
-/
def plowDimLemma10_2HighDegreeHeavyThreshold
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 / 4

/-- The degree-spotting threshold in MR Lemma 10.2:
`m*d0/|F| + 1/|F|`. -/
def plowDimLemma10_2DegreeSpottingThreshold
    (F : Type*) [Fintype F] (m d0 : ℕ) : ℝ :=
  ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
    1 / (Fintype.card F : ℝ)

/-- The `epsilon_0` term in MR Lemma 10.2:
`sqrt(m*d0/|F|)`. -/
def plowDimLemma10_2Epsilon0
    (F : Type*) [Fintype F] (m d0 : ℕ) : ℝ :=
  Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The displayed MR Theorem 21 lower bound is nonnegative. -/
theorem mrTheorem21DeltaLowerBound_nonneg
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) :
    0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
  unfold mrTheorem21DeltaLowerBound
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  have hKroot_nonneg :
      0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrEighthRoot_nonneg
  have hFroot_nonneg :
      0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  nlinarith

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- In positive dimension, the displayed MR Theorem 21 lower bound is positive. -/
theorem mrTheorem21DeltaLowerBound_pos_of_pos_dim
    (hm : 0 < m) :
    0 < mrTheorem21DeltaLowerBound K F m d0 := by
  have hcardK_pos : (0 : ℝ) < Fintype.card K := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast hm
  have hKroot_pos :
      0 < mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
    mrEighthRoot_pos (one_div_pos.mpr hcardK_pos)
  have hFroot_nonneg :
      0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  unfold mrTheorem21DeltaLowerBound
  nlinarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
In the nontrivial case of Lemma 10.2, where the final Subspace-vs-Point loss is
below one, the MR lower bound `mrTheorem21DeltaLowerBound` is below `2`.
-/
theorem mrTheorem21DeltaLowerBound_lt_two_of_subspaceLoss_lt_one
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    mrTheorem21DeltaLowerBound K F m d0 < 2 := by
  norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant] at hsmall
  linarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
In the nontrivial case `Delta < 2`, the displayed MR lower bound dominates
the high-degree square-root term `4 * sqrt(m*d0/|F|)`.
-/
theorem four_sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBound
    (hm : 0 < m)
    (hdelta_lt_two : mrTheorem21DeltaLowerBound K F m d0 < 2) :
    4 * Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      mrTheorem21DeltaLowerBound K F m d0 := by
  let a : ℝ := (m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))
  let u : ℝ := mrFourthRoot a
  let v : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  have hcast :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) = a := by
    dsimp [a]
    norm_num [Nat.cast_mul]
    ring
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact mrFourthRoot_nonneg
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    exact mrEighthRoot_nonneg
  have hu_pow : u ^ (4 : ℕ) = a := by
    dsimp [u]
    exact mrFourthRoot_pow_four ha_nonneg
  have hdelta_lower :
      4 * (m : ℝ) * u ≤ mrTheorem21DeltaLowerBound K F m d0 := by
    unfold mrTheorem21DeltaLowerBound
    dsimp [u, v, a]
    nlinarith [hv_nonneg]
  have hu_le_m : u ≤ (m : ℝ) := by
    have hsmall_u : 4 * (m : ℝ) * u < 2 :=
      lt_of_le_of_lt hdelta_lower hdelta_lt_two
    nlinarith [hm_one, hu_nonneg]
  have hright_nonneg : 0 ≤ (m : ℝ) * u := by
    positivity
  have hsqrt_le : Real.sqrt a ≤ (m : ℝ) * u := by
    have hu_sq_le_m_sq : u ^ (2 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) :=
      (sq_le_sq₀ hu_nonneg (by positivity : 0 ≤ (m : ℝ))).2 hu_le_m
    have hu_four_le :
        u ^ (4 : ℕ) ≤ ((m : ℝ) * u) ^ (2 : ℕ) := by
      calc
        u ^ (4 : ℕ) = u ^ (2 : ℕ) * u ^ (2 : ℕ) := by ring
        _ ≤ (m : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hu_sq_le_m_sq (sq_nonneg u)
        _ = ((m : ℝ) * u) ^ (2 : ℕ) := by ring
    have hsquare :
        (Real.sqrt a) ^ (2 : ℕ) ≤ ((m : ℝ) * u) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt ha_nonneg]
      exact hu_pow ▸ hu_four_le
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hright_nonneg).1 hsquare
  have hmain :
      4 * Real.sqrt a ≤ 4 * (m : ℝ) * u := by
    nlinarith [hsqrt_le]
  calc
    4 * Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
        = 4 * Real.sqrt a := by rw [hcast]
    _ ≤ 4 * (m : ℝ) * u := hmain
    _ ≤ mrTheorem21DeltaLowerBound K F m d0 := hdelta_lower

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
Coefficient-`1` version of
`four_sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBound`: in the
nontrivial case `Delta < 2`, the coefficient-`1` paper counterpart
`mrTheorem21DeltaLowerBoundPaper` of the displayed MR lower bound already dominates the
*unscaled* high-degree square-root term `sqrt(m*d0/|F|)`, with no factor `4`.

The hypotheses are identical to the padded theorem (in particular
`hdelta_lt_two` is still stated against the padded
`mrTheorem21DeltaLowerBound`, since that is the quantity controlled
by the field-size hypothesis of this lemma); only the conclusion is
tightened, matching the paper's own coefficient. -/
theorem sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBoundPaper
    (hm : 0 < m)
    (hdelta_lt_two : mrTheorem21DeltaLowerBound K F m d0 < 2) :
    Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      mrTheorem21DeltaLowerBoundPaper K F m d0 := by
  let a : ℝ := (m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))
  let u : ℝ := mrFourthRoot a
  let v : ℝ := mrEighthRoot (1 / (Fintype.card K : ℝ))
  have hcast :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) = a := by
    dsimp [a]
    norm_num [Nat.cast_mul]
    ring
  have hm_one_nat : 1 ≤ m := Nat.succ_le_of_lt hm
  have hm_one : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_one_nat
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have hu_nonneg : 0 ≤ u := by
    dsimp [u]
    exact mrFourthRoot_nonneg
  have hv_nonneg : 0 ≤ v := by
    dsimp [v]
    exact mrEighthRoot_nonneg
  have hu_pow : u ^ (4 : ℕ) = a := by
    dsimp [u]
    exact mrFourthRoot_pow_four ha_nonneg
  -- The `u ≤ m` bound uses the padded lower bound's hypothesis `Delta < 2`:
  -- `4*m*u ≤ mrTheorem21DeltaLowerBound K F m d0 < 2` forces `u` well below `1`.
  have hdelta_lower :
      4 * (m : ℝ) * u ≤ mrTheorem21DeltaLowerBound K F m d0 := by
    unfold mrTheorem21DeltaLowerBound
    dsimp [u, v, a]
    nlinarith [hv_nonneg]
  have hu_le_m : u ≤ (m : ℝ) := by
    have hsmall_u : 4 * (m : ℝ) * u < 2 :=
      lt_of_le_of_lt hdelta_lower hdelta_lt_two
    nlinarith [hm_one, hu_nonneg]
  have hright_nonneg : 0 ≤ (m : ℝ) * u := by
    positivity
  have hsqrt_le : Real.sqrt a ≤ (m : ℝ) * u := by
    have hu_sq_le_m_sq : u ^ (2 : ℕ) ≤ (m : ℝ) ^ (2 : ℕ) :=
      (sq_le_sq₀ hu_nonneg (by positivity : 0 ≤ (m : ℝ))).2 hu_le_m
    have hu_four_le :
        u ^ (4 : ℕ) ≤ ((m : ℝ) * u) ^ (2 : ℕ) := by
      calc
        u ^ (4 : ℕ) = u ^ (2 : ℕ) * u ^ (2 : ℕ) := by ring
        _ ≤ (m : ℝ) ^ (2 : ℕ) * u ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hu_sq_le_m_sq (sq_nonneg u)
        _ = ((m : ℝ) * u) ^ (2 : ℕ) := by ring
    have hsquare :
        (Real.sqrt a) ^ (2 : ℕ) ≤ ((m : ℝ) * u) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt ha_nonneg]
      exact hu_pow ▸ hu_four_le
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hright_nonneg).1 hsquare
  -- Coefficient-`1` step: unlike the padded theorem, no `4x` scaling is
  -- needed here since the paper bound already has `m*u` as a summand.
  have hpaper_lower :
      (m : ℝ) * u ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 := by
    unfold mrTheorem21DeltaLowerBoundPaper
    dsimp [u, v, a]
    nlinarith [hv_nonneg, hm_one]
  calc
    Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ))
        = Real.sqrt a := by rw [hcast]
    _ ≤ (m : ℝ) * u := hsqrt_le
    _ ≤ mrTheorem21DeltaLowerBoundPaper K F m d0 := hpaper_lower

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The Lemma 10.2 high-degree threshold is positive in positive dimension. -/
theorem plowDimLemma10_2HighDegreeHeavyThreshold_pos
    (hm : 0 < m) :
    0 < plowDimLemma10_2HighDegreeHeavyThreshold K F m d0 := by
  have hdelta_pos : 0 < mrTheorem21DeltaLowerBound K F m d0 := by
    exact mrTheorem21DeltaLowerBound_pos_of_pos_dim
      (K := K) (F := F) (m := m) (d0 := d0) hm
  unfold plowDimLemma10_2HighDegreeHeavyThreshold
  norm_num [mrPlanePointSoundnessConstant]
  nlinarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The paper threshold is below `2` in the nontrivial case of Lemma 10.2, where
the final Subspace-vs-Point decoding error is below `1`.
-/
theorem plowDimLemma10_2HighDegreeHeavyThreshold_lt_two_of_subspaceLoss_lt_one
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    plowDimLemma10_2HighDegreeHeavyThreshold K F m d0 < 2 := by
  have hdelta_nonneg :
      0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
    exact mrTheorem21DeltaLowerBound_nonneg K F m d0
  unfold plowDimLemma10_2HighDegreeHeavyThreshold
  norm_num [mrPlanePointSoundnessConstant, mrSubspacePointSoundnessConstant] at hsmall ⊢
  nlinarith

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The MR displayed lower bound is strong enough to build the complete
degree-`<= m*d0` Reed--Muller heavy list at the paper Lemma 10.2 threshold.
-/
theorem highDegree_div_card_le_paperThreshold_sq_div_four
    (hm : 0 < m)
    (hdelta_lt_two : mrTheorem21DeltaLowerBound K F m d0 < 2) :
    ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
      (plowDimLemma10_2HighDegreeHeavyThreshold K F m d0) ^ (2 : ℕ) / 4 := by
  have ha_nonneg :
      0 ≤ ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    positivity
  have hthreshold :
      4 * Real.sqrt (((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        plowDimLemma10_2HighDegreeHeavyThreshold K F m d0 := by
    have hdelta_ge :=
      four_sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBound
        (K := K) (F := F) (m := m) (d0 := d0) hm hdelta_lt_two
    have hdelta_nonneg :
        0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
      exact mrTheorem21DeltaLowerBound_nonneg K F m d0
    exact hdelta_ge.trans (by
      unfold plowDimLemma10_2HighDegreeHeavyThreshold
      norm_num [mrPlanePointSoundnessConstant]
      nlinarith)
  exact le_delta_sq_div_four_of_four_sqrt_le ha_nonneg hthreshold

omit [Field K] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
MR Lemma 10.2 parameter arithmetic: the denominator-free core
`m*d0/|F| + 1/|F| <= epsilon_0 * epsilon / 8`, where
`epsilon = 2^7 * Delta`.
-/
theorem plowDimLemma10_2DegreeSpottingThreshold_le_epsilon0_mul_epsilon_div_eight
    (hm : 0 < m) (hd0 : 0 < d0)
    (hdelta_lt_two : mrTheorem21DeltaLowerBound K F m d0 < 2) :
    plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
      plowDimLemma10_2Epsilon0 F m d0 *
        (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 8 := by
  let a : ℝ := ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let eps0 : ℝ := plowDimLemma10_2Epsilon0 F m d0
  have hcardF_pos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha_sq : eps0 ^ (2 : ℕ) = a := by
    dsimp [eps0, plowDimLemma10_2Epsilon0, a]
    rw [Real.sq_sqrt]
    positivity
  have heps0_nonneg : 0 ≤ eps0 := by
    dsimp [eps0, plowDimLemma10_2Epsilon0]
    exact Real.sqrt_nonneg _
  have hprod_pos : 0 < m * d0 := Nat.mul_pos hm hd0
  have hone_le_prod_nat : 1 ≤ m * d0 := Nat.succ_le_of_lt hprod_pos
  have hone_le_prod : (1 : ℝ) ≤ ((m * d0 : ℕ) : ℝ) := by
    exact_mod_cast hone_le_prod_nat
  have hinv_le_a : 1 / (Fintype.card F : ℝ) ≤ a := by
    dsimp [a]
    rw [div_le_div_iff₀ hcardF_pos hcardF_pos]
    nlinarith
  have hthreshold_le :
      plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤ 2 * a := by
    unfold plowDimLemma10_2DegreeSpottingThreshold
    dsimp [a] at hinv_le_a ⊢
    nlinarith
  have hdelta_ge :
      4 * eps0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
    dsimp [eps0, plowDimLemma10_2Epsilon0]
    exact four_sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBound
      (K := K) (F := F) (m := m) (d0 := d0) hm hdelta_lt_two
  have hscale :
      2 * eps0 ≤
        (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 8 := by
    norm_num [mrPlanePointSoundnessConstant]
    nlinarith
  have hmul :
      eps0 * (2 * eps0) ≤
        eps0 *
          ((mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 8) :=
    mul_le_mul_of_nonneg_left hscale heps0_nonneg
  calc
    plowDimLemma10_2DegreeSpottingThreshold F m d0
        ≤ 2 * a := hthreshold_le
    _ = eps0 * (2 * eps0) := by nlinarith [ha_sq]
    _ ≤ eps0 *
        ((mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 8) := hmul
    _ = eps0 *
        (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 8 := by
          ring

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- List-size form of the MR Lemma 10.2 parameter arithmetic. -/
theorem plowDimLemma10_2DegreeSpottingThreshold_le_epsilon0_div_of_list_bound
    (hm : 0 < m) (hd0 : 0 < d0)
    (hdelta_lt_two : mrTheorem21DeltaLowerBound K F m d0 < 2) {t : ℝ}
    (ht_pos : 0 < t)
    (ht_le :
      t ≤ 8 /
        (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0)) :
    plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
      plowDimLemma10_2Epsilon0 F m d0 / t := by
  let eps : ℝ :=
    mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0
  let eps0 : ℝ := plowDimLemma10_2Epsilon0 F m d0
  have heps0_nonneg : 0 ≤ eps0 := by
    dsimp [eps0, plowDimLemma10_2Epsilon0]
    exact Real.sqrt_nonneg _
  have heps_pos : 0 < eps := by
    have hτ_pos :=
      plowDimLemma10_2HighDegreeHeavyThreshold_pos
        (K := K) (F := F) (m := m) (d0 := d0) hm
    unfold plowDimLemma10_2HighDegreeHeavyThreshold at hτ_pos
    dsimp [eps]
    nlinarith
  have hscale : eps / 8 ≤ 1 / t := by
    rw [le_div_iff₀ ht_pos]
    have hmul := mul_le_mul_of_nonneg_right ht_le (le_of_lt (by positivity : 0 < eps / 8))
    have hright : (8 / eps) * (eps / 8) = 1 := by
      field_simp [ne_of_gt heps_pos]
    dsimp [eps] at hmul
    dsimp [eps] at hright
    nlinarith
  have hmul : eps0 * (eps / 8) ≤ eps0 * (1 / t) :=
    mul_le_mul_of_nonneg_left hscale heps0_nonneg
  have hcore :=
    plowDimLemma10_2DegreeSpottingThreshold_le_epsilon0_mul_epsilon_div_eight
      (K := K) (F := F) (m := m) (d0 := d0) hm hd0 hdelta_lt_two
  dsimp [eps, eps0] at hmul
  calc
    plowDimLemma10_2DegreeSpottingThreshold F m d0
        ≤ eps0 * eps / 8 := by
          dsimp [eps, eps0]
          exact hcore
    _ = eps0 * (eps / 8) := by ring
    _ ≤ eps0 * (1 / t) := hmul
    _ = eps0 / t := by ring

/--
The canonical high-degree heavy list at the paper Lemma 10.2 threshold.
-/
def canonicalHighDegreeSpacePointPaperHeavyList
    (B : ManifoldAmbient F m → F)
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    LowDegreeHeavyList (K := F) (n := m) B (m * d0)
      (plowDimLemma10_2HighDegreeHeavyThreshold K F m d0) :=
  canonicalHighDegreeSpacePointHeavyListOfDelta
    (F := F) (m := m) (d0 := d0) B
    (plowDimLemma10_2HighDegreeHeavyThreshold_pos
      (K := K) (F := F) (m := m) (d0 := d0) hm)
    (plowDimLemma10_2HighDegreeHeavyThreshold_lt_two_of_subspaceLoss_lt_one
      (K := K) (F := F) (m := m) (d0 := d0) hsmall)
    (highDegree_div_card_le_paperThreshold_sq_div_four
      (K := K) (F := F) (m := m) (d0 := d0) hm
      (mrTheorem21DeltaLowerBound_lt_two_of_subspaceLoss_lt_one
        (K := K) (F := F) (m := m) (d0 := d0) hsmall))

omit [Algebra K F] [Fintype Fˣ] in
/--
The paper-threshold high-degree list has the advertised `8/epsilon` size
budget, where `epsilon = 2^7 * Delta`.
-/
theorem canonicalHighDegreeSpacePointPaperHeavyList_card_le_eight_div_epsilon
    (B : ManifoldAmbient F m → F)
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    (((canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℕ) : ℝ) ≤
      8 /
        (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) := by
  let τ := plowDimLemma10_2HighDegreeHeavyThreshold K F m d0
  let H := canonicalHighDegreeSpacePointPaperHeavyList
    (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    exact plowDimLemma10_2HighDegreeHeavyThreshold_pos
      (K := K) (F := F) (m := m) (d0 := d0) hm
  have hfield :
      ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ τ ^ (2 : ℕ) / 4 := by
    dsimp [τ]
    exact highDegree_div_card_le_paperThreshold_sq_div_four
      (K := K) (F := F) (m := m) (d0 := d0) hm
      (mrTheorem21DeltaLowerBound_lt_two_of_subspaceLoss_lt_one
        (K := K) (F := F) (m := m) (d0 := d0) hsmall)
  have hcard : (H.candidates.card : ℝ) ≤ 2 / τ := by
    exact LowDegreeHeavyList.card_le_two_div_tau
      (K := F) (n := m) (d := m * d0) H hτ_pos hfield
  have hbudget :
      2 / τ =
        8 /
          (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) := by
    have hx_ne :
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 ≠ 0 := by
      unfold τ plowDimLemma10_2HighDegreeHeavyThreshold at hτ_pos
      norm_num [mrPlanePointSoundnessConstant] at hτ_pos
      nlinarith
    unfold τ plowDimLemma10_2HighDegreeHeavyThreshold
    field_simp [hx_ne]
    ring
  exact hcard.trans_eq hbudget

/--
Paper-threshold high-degree list certificate produced from Lemma 10.1.

This is the first phase of MR Lemma 10.2: from the
degree-`<= m*d0` decoder, obtain the complete finite high-degree list at
threshold `epsilon/4`, with list budget `8/epsilon`.
-/
def canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1) :
    ExternalIngredients.ListDecoderCertificate
      (ManifoldLDTNonzeroSample K F m)
      {P : MvPolynomial (Fin m) F //
        P ∈ (canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates}
      F :=
  canonicalHighDegreeSpacePointDeltaListDecoderCertificate_of_lemma10_1
    (K := K) (F := F) (m := m) (d0 := d0)
    H10_1 hm hm3 B A
    (plowDimLemma10_2HighDegreeHeavyThreshold_pos
      (K := K) (F := F) (m := m) (d0 := d0) hm)
    (plowDimLemma10_2HighDegreeHeavyThreshold_lt_two_of_subspaceLoss_lt_one
      (K := K) (F := F) (m := m) (d0 := d0) hsmall)
    (highDegree_div_card_le_paperThreshold_sq_div_four
      (K := K) (F := F) (m := m) (d0 := d0) hm
      (mrTheorem21DeltaLowerBound_lt_two_of_subspaceLoss_lt_one
        (K := K) (F := F) (m := m) (d0 := d0) hsmall))

end

end
end PCP.MRLowDegree
