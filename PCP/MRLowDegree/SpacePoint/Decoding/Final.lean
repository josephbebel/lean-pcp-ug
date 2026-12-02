import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import PCP.MRLowDegree.SpacePoint.Decoding.Acceptance
import PCP.MRLowDegree.SpacePoint.Decoding.HighDegreeExtraction
import PCP.MRLowDegree.SpacePoint.Decoding.PointwiseConsolidation
import PCP.MRLowDegree.DimensionInduction.FixedCoreAssembly
import PCP.LDT.Sampling
import Probability.Events.ProductConditioning
import Probability.Events.ThresholdDensity
import Codes.ReedMuller.Agreement

/-!
# Lemma 10.2 degree consolidation for the deterministic SpacePoint test

This module proves the degree-consolidation step, Lemma 10.2 of Moshkovitz--Raz (MR),
"Sub-Constant Error Low Degree Test of Almost Linear Size": from the Lemma 10.1 decoder at
degree `≤ m*d0` it produces a global polynomial of degree `≤ d0` with the target agreement.
It uses the canonical high-degree list of the high-degree extraction files, local view
explanation, pruning, the Chebyshev sampler step, and top-homogeneous degree collapse.  It also
proves the quartic field-size budget `formalMR21QuarticFieldBudget` (for MR Theorem 21) and
assembles Lemma 10.1 from fixed-core Lemma 9.1 geometric data.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller Codes PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller Codes PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller Codes


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The paper's Lemma 10.2 high-degree decoding error `epsilon = 2^7 * Delta`,
computed from the paper-tight `mrTheorem21DeltaLowerBoundPaper` (coefficient
`1`/`1`) rather than the padded `mrTheorem21DeltaLowerBound` (coefficient `8`/`4`). -/
def plowDimLemma10_2PaperEpsilon
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0

omit [Algebra K F] [Fintype Fˣ] in
/-- The list sampler parameter used after the paper high-degree list step. -/
def plowDimLemma10_2PaperDeltaList
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : ℝ :=
  plowDimLemma10_2PaperEpsilon K F m d0 / 2

omit [Algebra K F] [Fintype Fˣ] in
/--
The exact Lemma 6.3/Chebyshev sampler budget for the paper's Lemma 10.2
parameter choice.

The paper uses high-degree list size `t <= 8 / epsilon`, equivalently
`t <= 4 / deltaList` with `deltaList = epsilon / 2`, and then spends sampler
radius `epsilon / 2` in the pointwise consolidation step.  With the Corollary 5.8
variance theorem as formalized, this is the finite union-bound condition that
remains.
-/
def plowDimLemma10_2PaperChebyshevSamplerBudget
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : Prop :=
  (4 / plowDimLemma10_2PaperDeltaList K F m d0) *
      ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
        (plowDimLemma10_2PaperEpsilon K F m d0 / 2) ^ (2 : ℕ)) <
    plowDimLemma10_2PaperEpsilon K F m d0 / 2

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The paper-tight lower bound `mrTheorem21DeltaLowerBoundPaper` is strictly
positive whenever `m ≥ 1`: the eighth-root subfield term is positive since `K`
is a nonempty finite field, and the fourth-root degree term is nonnegative.
-/
private theorem mrTheorem21DeltaLowerBoundPaper_pos
    (hm : 0 < m) :
    0 < mrTheorem21DeltaLowerBoundPaper K F m d0 := by
  unfold mrTheorem21DeltaLowerBoundPaper
  have hcardK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hK_pos : (0 : ℝ) < 1 / (Fintype.card K : ℝ) := div_pos one_pos hcardK_pos
  have hE_pos : 0 < mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_pos hK_pos
  have hG_nonneg :
      0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
    mrFourthRoot_nonneg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  nlinarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The padded lower bound is at most `8` times the paper-tight lower bound:
`m*(8E+4G) ≤ m*(8E+8G) = 8*m*(E+G)` since `G ≥ 0`.  This needs no field-size
or dimension hypothesis, only nonnegativity of the root terms. -/
private theorem mrTheorem21DeltaLowerBound_le_eight_mul_mrTheorem21DeltaLowerBoundPaper :
    mrTheorem21DeltaLowerBound K F m d0 ≤ 8 * mrTheorem21DeltaLowerBoundPaper K F m d0 := by
  unfold mrTheorem21DeltaLowerBound mrTheorem21DeltaLowerBoundPaper
  have hE : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hG : 0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) := mrFourthRoot_nonneg
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  nlinarith

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The padded lower bound is at least `4` times the paper-tight lower bound:
`m*(8E+4G) ≥ m*(4E+4G) = 4*m*(E+G)` since `E ≥ 0`.  Combined with the `≤ 8`
sibling above, the padded bound is always between `4` and `8` times the
paper-tight one; this needs no field-size or dimension hypothesis, only
nonnegativity of the root terms. -/
private theorem mrTheorem21DeltaLowerBound_ge_four_mul_mrTheorem21DeltaLowerBoundPaper :
    4 * mrTheorem21DeltaLowerBoundPaper K F m d0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
  unfold mrTheorem21DeltaLowerBound mrTheorem21DeltaLowerBoundPaper
  have hE : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) := mrEighthRoot_nonneg
  have hG : 0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) := mrFourthRoot_nonneg
  have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
  nlinarith

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
Quartic field-size form of the paper Lemma 10.2 Chebyshev sampler budget.

After substituting `deltaList = epsilon / 2` and sampler radius
`epsilon / 2`, the finite union bound is equivalent up to simplification to
`64 * (1/|K| + 1/|F|) < epsilon^4`.
-/
theorem plowDimLemma10_2PaperChebyshevSamplerBudget_of_quarticFieldBudget
    (hm : 0 < m)
    (hfield :
      64 * (1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) <
        (plowDimLemma10_2PaperEpsilon K F m d0) ^ (4 : ℕ)) :
    plowDimLemma10_2PaperChebyshevSamplerBudget K F m d0 := by
  let eps : ℝ := plowDimLemma10_2PaperEpsilon K F m d0
  have heps_pos : 0 < eps := by
    have hδ_pos := mrTheorem21DeltaLowerBoundPaper_pos (K := K) (F := F) (m := m) (d0 := d0) hm
    dsimp [eps, plowDimLemma10_2PaperEpsilon, mrPlanePointSoundnessConstant]
    nlinarith
  let Aterm : ℝ := 1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)
  have hfield' : 64 * Aterm < eps ^ (4 : ℕ) := by
    dsimp [Aterm, eps]
    exact hfield
  have hbudget_eq :
      (4 / (eps / 2)) * (Aterm / (eps / 2) ^ (2 : ℕ)) =
        32 * Aterm / eps ^ (3 : ℕ) := by
    field_simp [ne_of_gt heps_pos]
    ring
  have htarget : 32 * Aterm / eps ^ (3 : ℕ) < eps / 2 := by
    rw [div_lt_iff₀ (pow_pos heps_pos 3)]
    have hright : eps / 2 * eps ^ (3 : ℕ) = eps ^ (4 : ℕ) / 2 := by
      ring
    rw [hright]
    nlinarith
  dsimp [plowDimLemma10_2PaperChebyshevSamplerBudget,
    plowDimLemma10_2PaperDeltaList, eps, Aterm] at hbudget_eq htarget ⊢
  exact hbudget_eq.trans_lt htarget

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
Quartic finite-field side condition `64 (1/|K| + 1/|F|) < ε⁴` used in the formal proof of MR
Theorem 21, with `ε = plowDimLemma10_2PaperEpsilon`.

The printed constants give the lower bound `mrTheorem21DeltaLowerBound`.  The Lemma 6.3 plus
Chebyshev sampler proof used in this file additionally needs this quartic field-size budget.
Naming it separates the sampler arithmetic from the printed constants;
`formalMR21QuarticFieldBudget_of_pos` below shows it always holds for nonempty `K`, `F` and
`m, d₀ ≥ 1`.
-/
def formalMR21QuarticFieldBudget
    (K F : Type*) [Fintype K] [Fintype F] (m d0 : ℕ) : Prop :=
  64 * (1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) <
    (plowDimLemma10_2PaperEpsilon K F m d0) ^ (4 : ℕ)

/-- Pure real arithmetic: `(a+b)^4 ≥ a^4 + b^4` for nonnegative `a, b`
(`(a+b)^4 - a^4 - b^4 = 4a³b + 6a²b² + 4ab³ ≥ 0`). -/
private theorem add_pow_four_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (4 : ℕ) + b ^ (4 : ℕ) ≤ (a + b) ^ (4 : ℕ) := by
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb,
    mul_nonneg (mul_nonneg ha hb) (mul_nonneg ha hb),
    mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb)]

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The quartic sampler field budget `formalMR21QuarticFieldBudget` holds for all
finite fields, requiring only `m ≥ 1`, `d₀ ≥ 1`, and nonempty `K, F`.

The budget is `64·(1/|K| + 1/|F|) < ε⁴` with the paper-tight
`ε = 2^7·m·((1/|K|)^{1/8} + (m·d₀/|F|)^{1/4})`.  Dropping `m ≥ 1` from `ε`,
then `ε ≥ 128·(1/|K|)^{1/8} + 128·(m·d₀/|F|)^{1/4}`, so
`ε⁴ ≥ 128⁴·(1/|K|)^{1/2} + 128⁴·(m·d₀/|F|) ≥ 128⁴·(1/|K|) + 128⁴·(1/|F|)`
(using `(1/|K|)^{1/2} ≥ 1/|K|` on `[0,1]` and `m·d₀/|F| ≥ 1/|F|`).  The
leading constant `128⁴ = 2^28` dwarfs the `64` coefficient, so no
field-largeness side condition is needed, and the `hfield` hypothesis of the MR Theorem 21
statements always holds. -/
theorem formalMR21QuarticFieldBudget_of_pos
    {K F : Type*} [Fintype K] [Fintype F] {m d0 : ℕ}
    (hKcard : 0 < Fintype.card K) (hFcard : 0 < Fintype.card F)
    (hm : 1 ≤ m) (hd0 : 1 ≤ d0) :
    formalMR21QuarticFieldBudget K F m d0 := by
  unfold formalMR21QuarticFieldBudget plowDimLemma10_2PaperEpsilon
    mrTheorem21DeltaLowerBoundPaper mrPlanePointSoundnessConstant
  set cK : ℝ := (Fintype.card K : ℝ) with hcK
  set cF : ℝ := (Fintype.card F : ℝ) with hcF
  have hcK_pos : 0 < cK := by rw [hcK]; exact_mod_cast hKcard
  have hcF_pos : 0 < cF := by rw [hcF]; exact_mod_cast hFcard
  have h1leK : (1 : ℝ) ≤ cK := by rw [hcK]; exact_mod_cast hKcard
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd0R : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0
  have hinvK_pos : (0 : ℝ) < 1 / cK := by positivity
  have hinvF_pos : (0 : ℝ) < 1 / cF := by positivity
  have hinvK_le_one : 1 / cK ≤ 1 := by rw [div_le_one hcK_pos]; exact h1leK
  set E : ℝ := mrEighthRoot (1 / cK) with hE
  set G : ℝ := mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / cF)) with hG
  have hE_nonneg : 0 ≤ E := mrEighthRoot_nonneg
  have hG_nonneg : 0 ≤ G := mrFourthRoot_nonneg
  -- `E^8 = 1/|K|`, hence `E^4 = √(1/|K|) ≥ 1/|K|` on `[0,1]`.
  have hE8 : E ^ (8 : ℕ) = 1 / cK := by
    rw [hE]; exact mrEighthRoot_pow_eight (le_of_lt hinvK_pos)
  have hE4_sq : (E ^ (4 : ℕ)) ^ (2 : ℕ) = 1 / cK := by
    rw [← hE8]; ring
  have hE4_nonneg : 0 ≤ E ^ (4 : ℕ) := by positivity
  have hE4_le_one : E ^ (4 : ℕ) ≤ 1 := by
    nlinarith [hE4_sq, hE4_nonneg, hinvK_le_one]
  have hE4 : 1 / cK ≤ E ^ (4 : ℕ) := by
    nlinarith [hE4_sq, hE4_nonneg, hE4_le_one]
  -- `G^4 = m·d₀/|F| ≥ 1/|F|`.
  have hG4 : G ^ (4 : ℕ) = (m : ℝ) * ((d0 : ℝ) / cF) := by
    rw [hG]; exact mrFourthRoot_pow_four (by positivity)
  have hG4ge : 1 / cF ≤ G ^ (4 : ℕ) := by
    rw [hG4]
    have hmd : (1 : ℝ) ≤ (m : ℝ) * (d0 : ℝ) := by nlinarith [hmR, hd0R]
    have hrw : (m : ℝ) * ((d0 : ℝ) / cF) = ((m : ℝ) * (d0 : ℝ)) * (1 / cF) := by ring
    rw [hrw]
    nlinarith [mul_le_mul_of_nonneg_right hmd (le_of_lt hinvF_pos)]
  -- `ε ≥ 128·E + 128·G` (dropping the `m ≥ 1` factor; paper-tight coefficients).
  have hεge : 128 * E + 128 * G ≤ 128 * ((m : ℝ) * (E + G)) := by
    have hcast : 128 * ((m : ℝ) * (E + G)) = (128 * E + 128 * G) * (m : ℝ) := by
      ring
    rw [hcast]
    nlinarith [mul_le_mul_of_nonneg_left hmR (by positivity : (0 : ℝ) ≤ 128 * E + 128 * G)]
  -- `ε^4 ≥ (128E)^4 + (128G)^4 = 128^4·E^4 + 128^4·G^4`.
  have hsplit : (128 * E) ^ (4 : ℕ) + (128 * G) ^ (4 : ℕ) ≤ (128 * E + 128 * G) ^ (4 : ℕ) :=
    add_pow_four_ge (by positivity) (by positivity)
  have hε4ge : 128 ^ 4 * E ^ (4 : ℕ) + 128 ^ 4 * G ^ (4 : ℕ) ≤
      (128 * ((m : ℝ) * (E + G))) ^ (4 : ℕ) := by
    have hstep : (128 * E + 128 * G) ^ (4 : ℕ) ≤
        (128 * ((m : ℝ) * (E + G))) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hεge 4
    have hexp : (128 * E) ^ (4 : ℕ) + (128 * G) ^ (4 : ℕ) =
        128 ^ 4 * E ^ (4 : ℕ) + 128 ^ 4 * G ^ (4 : ℕ) := by ring
    linarith [hexp ▸ hsplit, hstep]
  have hKterm : 64 * (1 / cK) < 128 ^ 4 * E ^ (4 : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left hE4 (by norm_num : (0 : ℝ) ≤ 128 ^ 4), hinvK_pos]
  have hFterm : 64 * (1 / cF) < 128 ^ 4 * G ^ (4 : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left hG4ge (by norm_num : (0 : ℝ) ≤ 128 ^ 4), hinvF_pos]
  linarith [hKterm, hFterm, hε4ge]

omit [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The quartic field-size condition `formalMR21QuarticFieldBudget` implies the Chebyshev sampler
budget `plowDimLemma10_2PaperChebyshevSamplerBudget` used in MR Lemma 10.2.
-/
theorem plowDimLemma10_2PaperChebyshevSamplerBudget_of_formalMR21QuarticFieldBudget
    (hm : 0 < m)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    plowDimLemma10_2PaperChebyshevSamplerBudget K F m d0 :=
  plowDimLemma10_2PaperChebyshevSamplerBudget_of_quarticFieldBudget
    (K := K) (F := F) (m := m) (d0 := d0) hm hfield

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Coordinates of the full manifold sampler as a local SpacePoint view and a
trivariate parameter.  This is the finite Fubini change of variables behind
the local consistency averages in MR Lemma 10.2.
-/
def manifoldLDTSampleViewParamEquiv :
    ManifoldLDTSample K F m ≃ ManifoldLDTView K F m × (Fin 3 → F) where
  toFun R := (manifoldView (K := K) (F := F) (m := m) R,
    manifoldParam (K := K) (F := F) (m := m) R)
  invFun p := (p.2 0, (p.1.1, p.1.2.1, p.1.2.2, p.2 1, p.2 2))
  left_inv := by
    intro R
    ext i <;> rfl
  right_inv := by
    intro p
    cases p with
    | mk view a =>
      cases view with
      | mk z dirs =>
        cases dirs with
        | mk y₁ y₂ =>
          dsimp [manifoldView, manifoldParam]
          congr
          funext i
          fin_cases i <;> simp [manifoldParam, ManifoldLDTRest.t₁, ManifoldLDTRest.t₂]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The average local consistency mass over SpacePoint views is exactly the
ordinary full manifold-vs-point acceptance probability for the chosen
deterministic representation oracle.
-/
theorem avg_spacePointLemma10_2ViewConsistencyMass_eq_manifoldLDTAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    Probability.avg (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2ViewConsistencyMass
          (K := K) (F := F) (m := m) (d0 := d0) B A view) =
      eventProb (fun R : ManifoldLDTSample K F m =>
        manifoldLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) := by
  classical
  let e := manifoldLDTSampleViewParamEquiv (K := K) (F := F) (m := m)
  let E : ManifoldLDTView K F m × (Fin 3 → F) → Prop := fun p =>
    MvPolynomial.eval p.2 (A.toLowDegreeManifoldLDTOracle p.1) =
      B (spacePointLinearCombination (K := K) (F := F)
        p.1.1 p.1.2.1 p.1.2.2 p.2)
  have haccept :
      eventProb (fun R : ManifoldLDTSample K F m =>
          manifoldLDTAccepts (K := K) (F := F) (m := m) B
            A.toLowDegreeManifoldLDTOracle R) =
        eventProb (fun p : ManifoldLDTView K F m × (Fin 3 → F) => E p) := by
    refine eventProb_equiv e
      (fun R : ManifoldLDTSample K F m =>
        manifoldLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R)
      (fun p : ManifoldLDTView K F m × (Fin 3 → F) => E p) ?_
    intro R
    simp [e, E, manifoldLDTSampleViewParamEquiv, manifoldLDTAccepts,
      manifoldOracleValue, manifoldQuery, manifoldParam, manifoldView,
      spacePointLinearCombination, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
      ManifoldLDTRest.y₂]
  rw [haccept]
  rw [eventProb_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro view
  unfold spacePointLemma10_2ViewConsistencyMass eventProb
  rfl

omit [DecidableEq F] in
/--
Conditioning the manifold sampler on the paper's nonzero-`t₀` event changes
the average local consistency mass by at most the zero-coordinate atom.
-/
theorem eventProb_manifoldNonzeroLDTAccepts_le_avg_viewConsistencyMass_add_inv_card
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2ViewConsistencyMass
          (K := K) (F := F) (m := m) (d0 := d0) B A view) +
        1 / (Fintype.card F : ℝ) := by
  classical
  let E : ManifoldLDTSample K F m → Prop := fun R =>
    manifoldLDTAccepts (K := K) (F := F) (m := m) B
      A.toLowDegreeManifoldLDTOracle R
  have hnonzero :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
            A.toLowDegreeManifoldLDTOracle R) =
        eventProb (fun R : {R : ManifoldLDTSample K F m // R.1 ≠ 0} =>
          E R.1) := by
    symm
    refine eventProb_equiv
      (manifoldNonzeroEquivFullNonzero (K := K) (F := F) (m := m)).symm
      (fun R : {R : ManifoldLDTSample K F m // R.1 ≠ 0} => E R.1)
      (fun R : ManifoldLDTNonzeroSample K F m =>
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R) ?_
    intro R
    simp [E, manifoldNonzeroEquivFullNonzero, manifoldNonzeroLDTAccepts,
      manifoldNonzeroOracleValue, manifoldNonzeroQuery, manifoldNonzeroView,
      manifoldNonzeroParam, manifoldNonzeroToFull, manifoldLDTAccepts,
      manifoldOracleValue]
  have hcond :
      eventProb (fun R : {R : ManifoldLDTSample K F m // R.1 ≠ 0} =>
          E R.1) ≤
        eventProb E + 1 / (Fintype.card F : ℝ) :=
    eventProb_nonzero_subtype_event_le_prod_event_add_inv_card
      (A := F) (B := ManifoldLDTRest K F m) E
  have hfull :
      eventProb E =
        Probability.avg (fun view : ManifoldLDTView K F m =>
          spacePointLemma10_2ViewConsistencyMass
            (K := K) (F := F) (m := m) (d0 := d0) B A view) := by
    rw [avg_spacePointLemma10_2ViewConsistencyMass_eq_manifoldLDTAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A]
  linarith

omit [DecidableEq F] in
/--
The deterministic nonzero SpacePoint accept mass, after subtracting the
mass of automatically accepted dependent samples and the zero-`t₀` conditioning atom, is
bounded by the average local view consistency.  This is the quantitative step from
Lemma 10.1's nonzero sampler to the full-view consistency premise used in
MR Lemma 10.2.
-/
theorem deterministicNonzeroAccepts_sub_dependent_sub_inv_card_le_avg_viewConsistencyMass
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂) -
        1 / (Fintype.card F : ℝ) ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2ViewConsistencyMass
          (K := K) (F := F) (m := m) (d0 := d0) B A view) := by
  have hmanifold :=
    DeterministicSpacePointOracle.eventProb_deterministicSpacePointNonzeroAccepts_sub_dependent_le_manifold
      (K := K) (F := F) (m := m) B A
  have hcond :=
    eventProb_manifoldNonzeroLDTAccepts_le_avg_viewConsistencyMass_add_inv_card
      (K := K) (F := F) (m := m) (d0 := d0) B A
  linarith

omit [DecidableEq F] in
/--
The view-consistency average has a large explicit slack over the final
Lemma 10.2 target agreement.  The target subtracts the full
`3 * 2^7 * Δ` SpacePoint loss, while passing from deterministic SpacePoint
acceptance to the view average costs only the dependent-sample term and the
`t₀ = 0` atom, both absorbed by `4 * Δ` under the paper parameter lower bound.
-/
theorem avg_viewConsistencyMass_ge_targetAgreement_add_paperSlack
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A +
        (mrSubspacePointSoundnessConstant - 4) *
          mrTheorem21DeltaLowerBound K F m d0 ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2ViewConsistencyMass
          (K := K) (F := F) (m := m) (d0 := d0) B A view) := by
  classical
  let := Classical.decEq K
  let δ := mrTheorem21DeltaLowerBound K F m d0
  let det : ℝ :=
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
  let dep : ℝ :=
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      spacePointDependent (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂)
  let invF : ℝ := 1 / (Fintype.card F : ℝ)
  let avgCons : ℝ :=
    Probability.avg (fun view : ManifoldLDTView K F m =>
      spacePointLemma10_2ViewConsistencyMass
        (K := K) (F := F) (m := m) (d0 := d0) B A view)
  have hbase : det - dep - invF ≤ avgCons := by
    dsimp [det, dep, invF, avgCons]
    exact
      deterministicNonzeroAccepts_sub_dependent_sub_inv_card_le_avg_viewConsistencyMass
        (K := K) (F := F) (m := m) (d0 := d0) B A
  have hdep : dep ≤ 3 * δ := by
    have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
    dsimp [dep, δ]
    exact
      (DeterministicSpacePointOracle.eventProb_manifoldNonzero_spacePointDependent_le_manifoldDegenerateSpanSurrogate
        (K := K) (F := F) (m := m)).trans
        ((eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
          (K := K) (F := F) (m := m) hm).trans
          (manifoldSpanSurrogatePredBudget_le_three_delta_of_mrTheorem21DeltaLowerBound
            (K := K) (F := F) (m := m) (d := d0) hm3 (le_refl _)))
  have hinv : invF ≤ δ := by
    have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
    dsimp [invF, δ]
    exact
      inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hm (le_refl _)
  dsimp [plowDimLemma10_2TargetAgreement, det, dep, invF, avgCons, δ]
  norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant]
  linarith

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Local view consistency masses are probabilities, hence at most one. -/
theorem spacePointLemma10_2ViewConsistencyMass_le_one
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (view : ManifoldLDTView K F m) :
    spacePointLemma10_2ViewConsistencyMass
      (K := K) (F := F) (m := m) (d0 := d0) B A view ≤ 1 := by
  unfold spacePointLemma10_2ViewConsistencyMass
  exact eventProb_le_one _

/-- A view is level-consistent when its local SpacePoint acceptance density is at least `level`. -/
def spacePointLemma10_2LevelConsistent
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (level : ℝ) (view : ManifoldLDTView K F m) : Prop :=
  level ≤ spacePointLemma10_2ViewConsistencyMass
    (K := K) (F := F) (m := m) (d0 := d0) B A view

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the average local consistency is at least `ε`, then views with consistency
at least `ε / 2` have mass at least `ε / 2`.  This is the finite averaging
step used when selecting the consistent-view level in MR Lemma 10.2.
-/
theorem eventProb_levelConsistent_half_ge_half_of_avg_consistency_ge
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    {ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (havg :
      ε ≤ Probability.avg (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2ViewConsistencyMass
          (K := K) (F := F) (m := m) (d0 := d0) B A view)) :
    ε / 2 ≤ eventProb (fun view : ManifoldLDTView K F m =>
      spacePointLemma10_2LevelConsistent
        (K := K) (F := F) (m := m) (d0 := d0) B A (ε / 2) view) := by
  exact eventProb_half_threshold_ge_half_of_avg_ge
    (Ω := ManifoldLDTView K F m)
    (f := fun view : ManifoldLDTView K F m =>
      spacePointLemma10_2ViewConsistencyMass
        (K := K) (F := F) (m := m) (d0 := d0) B A view)
    hε_nonneg havg
    (spacePointLemma10_2ViewConsistencyMass_le_one
      (K := K) (F := F) (m := m) (d0 := d0) B A)

/--
Thresholded local explanation for Lemma 10.2: a global high-degree candidate
exactly matches the local view polynomial, and the view itself is
level-consistent.
-/
def spacePointLemma10_2ThresholdExplains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (level : ℝ) (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) : Prop :=
  spacePointLemma10_2ViewExplains
      (K := K) (F := F) (m := m) (d0 := d0) A P view ∧
    spacePointLemma10_2LevelConsistent
      (K := K) (F := F) (m := m) (d0 := d0) B A level view

/-- Local SpacePoint acceptance inside one fixed manifold view. -/
def spacePointLemma10_2LocalAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (view : ManifoldLDTView K F m) (a : Fin 3 → F) : Prop :=
  MvPolynomial.eval a (A.toLowDegreeManifoldLDTOracle view) =
    B (spacePointLinearCombination (K := K) (F := F)
      view.1 view.2.1 view.2.2 a)

/-- A fixed global candidate matches the point prover at one local view point. -/
def spacePointLemma10_2LocalCandidateMatches
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) (a : Fin 3 → F) : Prop :=
  B (spacePointLinearCombination (K := K) (F := F)
      view.1 view.2.1 view.2.2 a) =
    MvPolynomial.eval
      (spacePointLinearCombination (K := K) (F := F)
        view.1 view.2.1 view.2.2 a) P

/--
The local accepting query point is outside a fixed global candidate list.
This is the view-fiber analogue of `outsideLowDegreeList`.
-/
def spacePointLemma10_2LocalOutsideList
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F))
    (view : ManifoldLDTView K F m) (a : Fin 3 → F) : Prop :=
  spacePointLemma10_2LocalAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
    ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
      ¬ spacePointLemma10_2LocalCandidateMatches
        (K := K) (F := F) (m := m) B P view a

omit [Fintype K] [Fintype Fˣ] in
/--
If a degree-`≤ m*d0` global candidate does not exactly explain a view, then
its local restriction can agree with the oracle polynomial on at most the
paper's spotting threshold `m*d0/|F| + 1/|F|` of the trivariate parameters.
-/
theorem spacePointLemma10_2_localRestrictionCollisionMass_le_spottingThreshold
    (hm : 0 < m)
    (A : DeterministicSpacePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m)
    (hPdeg : P.totalDegree ≤ m * d0)
    (hnot :
      ¬ spacePointLemma10_2ViewExplains
        (K := K) (F := F) (m := m) (d0 := d0) A P view) :
    eventProb (fun a : Fin 3 → F =>
        MvPolynomial.eval a (A.toLowDegreeManifoldLDTOracle view) =
          MvPolynomial.eval a
            (manifoldRestrictionPolynomial (F := F)
              view.1 view.2.1 view.2.2 P)) ≤
      plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
  classical
  have hd0_le : d0 ≤ m * d0 := by
    exact Nat.le_mul_of_pos_left d0 hm
  have hAdeg :
      (A.toLowDegreeManifoldLDTOracle view).totalDegree ≤ m * d0 :=
    (A.toLowDegreeManifoldLDTOracle.degree_le view).trans hd0_le
  have hRdeg :
      (manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 P).totalDegree ≤
        m * d0 :=
    (manifoldRestrictionPolynomial_totalDegree_le
      (K := K) (F := F) view.1 view.2.1 view.2.2 P).trans hPdeg
  rcases
      agreement_eventProb_le_or_polynomial_eq
        (K := F) (n := 3) (d := m * d0)
        (P := A.toLowDegreeManifoldLDTOracle view)
        (Q := manifoldRestrictionPolynomial (F := F)
          view.1 view.2.1 view.2.2 P)
        hAdeg hRdeg with hle | heq
  · have hspot_nonneg :
        0 ≤ (1 / (Fintype.card F : ℝ) : ℝ) := by
      positivity
    unfold plowDimLemma10_2DegreeSpottingThreshold
    linarith
  · exact False.elim (hnot (by simpa [spacePointLemma10_2ViewExplains] using heq.symm))

omit [Fintype K] [Fintype Fˣ] in
/--
If an unexplained candidate is also hit by an accepting local query, then the
oracle and the candidate restriction collide at that trivariate parameter.
-/
theorem spacePointLemma10_2_localAcceptsCandidateMass_le_spottingThreshold
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m)
    (hPdeg : P.totalDegree ≤ m * d0)
    (hnot :
      ¬ spacePointLemma10_2ViewExplains
        (K := K) (F := F) (m := m) (d0 := d0) A P view) :
    eventProb (fun a : Fin 3 → F =>
        spacePointLemma10_2LocalAccepts
            (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
          spacePointLemma10_2LocalCandidateMatches
            (K := K) (F := F) (m := m) B P view a) ≤
      plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
  have hsubset :
      ∀ a : Fin 3 → F,
        spacePointLemma10_2LocalAccepts
            (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
          spacePointLemma10_2LocalCandidateMatches
            (K := K) (F := F) (m := m) B P view a →
        MvPolynomial.eval a (A.toLowDegreeManifoldLDTOracle view) =
          MvPolynomial.eval a
            (manifoldRestrictionPolynomial (F := F)
              view.1 view.2.1 view.2.2 P) := by
    intro a ha
    have hglobal :
        MvPolynomial.eval
            (spacePointLinearCombination (K := K) (F := F)
              view.1 view.2.1 view.2.2 a) P =
          MvPolynomial.eval a
            (manifoldRestrictionPolynomial (F := F)
              view.1 view.2.1 view.2.2 P) := by
      rw [eval_manifoldRestrictionPolynomial]
      congr 1
    exact ha.1.trans (ha.2.trans hglobal)
  exact (eventProb_mono hsubset).trans
    (spacePointLemma10_2_localRestrictionCollisionMass_le_spottingThreshold
      (K := K) (F := F) (m := m) (d0 := d0) hm A P view hPdeg hnot)

omit [Fintype K] [Fintype Fˣ] in
/--
Union bound over an unexplained finite high-degree list inside one fixed
view.  This is the local `E2`/collision budget in the Section 6 proof of
MR Lemma 10.2.
-/
theorem spacePointLemma10_2_localAcceptsAnyUnexplainedCandidateMass_le_card_mul
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F))
    (view : ManifoldLDTView K F m)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    (hunexplained :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
        ¬ spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A P view) :
    eventProb (fun a : Fin 3 → F =>
        ∃ P : MvPolynomial (Fin m) F,
          P ∈ Good ∧
            spacePointLemma10_2LocalAccepts
                (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
              spacePointLemma10_2LocalCandidateMatches
                (K := K) (F := F) (m := m) B P view a) ≤
      (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
  classical
  let GoodIdx := {P : MvPolynomial (Fin m) F // P ∈ Good}
  let E : GoodIdx → (Fin 3 → F) → Prop := fun P a =>
    spacePointLemma10_2LocalAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
      spacePointLemma10_2LocalCandidateMatches
        (K := K) (F := F) (m := m) B P.1 view a
  have hsubset :
      ∀ a : Fin 3 → F,
        (∃ P : MvPolynomial (Fin m) F,
          P ∈ Good ∧
            spacePointLemma10_2LocalAccepts
                (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
              spacePointLemma10_2LocalCandidateMatches
                (K := K) (F := F) (m := m) B P view a) →
        ∃ P : GoodIdx, E P a := by
    intro a ha
    rcases ha with ⟨P, hP, hlocal, hmatch⟩
    exact ⟨⟨P, hP⟩, hlocal, hmatch⟩
  have hexists :
      eventProb (fun a : Fin 3 → F => ∃ P : GoodIdx, E P a) ≤
        ∑ P : GoodIdx, eventProb (E P) :=
    eventProb_exists_le_sum E
  have hsum :
      (∑ P : GoodIdx, eventProb (E P)) ≤
        (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    calc
      (∑ P : GoodIdx, eventProb (E P)) ≤
          ∑ _P : GoodIdx, plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
            apply Finset.sum_le_sum
            intro P _hP
            exact
              spacePointLemma10_2_localAcceptsCandidateMass_le_spottingThreshold
                (K := K) (F := F) (m := m) (d0 := d0) hm B A P.1 view
                (hdegree P.1 P.2) (hunexplained P.1 P.2)
      _ = (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
            simp [GoodIdx, nsmul_eq_mul]
  exact (eventProb_mono hsubset).trans (hexists.trans hsum)

omit [Fintype K] [Fintype Fˣ] in
/--
On a level-consistent view that no high-degree candidate exactly explains,
the local accepting outside-list mass is at least the consistency level minus
the finite polynomial-collision budget.
-/
theorem spacePointLemma10_2_localOutsideListMass_ge_level_sub_collisionBudget
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F))
    (level : ℝ)
    (view : ManifoldLDTView K F m)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    (hlevel :
      spacePointLemma10_2LevelConsistent
        (K := K) (F := F) (m := m) (d0 := d0) B A level view)
    (hunexplained :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
        ¬ spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A P view) :
    level - (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
      eventProb (fun a : Fin 3 → F =>
        spacePointLemma10_2LocalOutsideList
          (K := K) (F := F) (m := m) (d0 := d0) B A Good view a) := by
  let LocalAccept : (Fin 3 → F) → Prop := fun a =>
    spacePointLemma10_2LocalAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A view a
  let MatchesAny : (Fin 3 → F) → Prop := fun a =>
    ∃ P : MvPolynomial (Fin m) F,
      P ∈ Good ∧
        spacePointLemma10_2LocalAccepts
            (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
          spacePointLemma10_2LocalCandidateMatches
            (K := K) (F := F) (m := m) B P view a
  let Outside : (Fin 3 → F) → Prop := fun a =>
    spacePointLemma10_2LocalOutsideList
      (K := K) (F := F) (m := m) (d0 := d0) B A Good view a
  have hcover :
      ∀ a : Fin 3 → F, LocalAccept a → Outside a ∨ MatchesAny a := by
    intro a ha
    by_cases hout :
        ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
          ¬ spacePointLemma10_2LocalCandidateMatches
            (K := K) (F := F) (m := m) B P view a
    · exact Or.inl ⟨ha, hout⟩
    · push Not at hout
      rcases hout with ⟨P, hP, hmatch⟩
      exact Or.inr ⟨P, hP, ha, hmatch⟩
  have hlocal_le :
      eventProb LocalAccept ≤ eventProb Outside + eventProb MatchesAny := by
    have hmono :=
      eventProb_mono (fun a ha => hcover a ha)
    exact hmono.trans (eventProb_or_le Outside MatchesAny)
  have hmatches :
      eventProb MatchesAny ≤
        (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    dsimp [MatchesAny]
    exact
      spacePointLemma10_2_localAcceptsAnyUnexplainedCandidateMass_le_card_mul
        (K := K) (F := F) (m := m) (d0 := d0) hm B A Good view hdegree hunexplained
  have hlevel' : level ≤ eventProb LocalAccept := by
    simpa [spacePointLemma10_2LevelConsistent,
      spacePointLemma10_2ViewConsistencyMass, LocalAccept,
      spacePointLemma10_2LocalAccepts] using hlevel
  nlinarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
The average over views of the local accepting outside-list mass is exactly
the full manifold-LDT accepting outside-list probability for the same local
oracle and global candidate list.
-/
theorem avg_spacePointLemma10_2LocalOutsideList_eq_manifoldLDTOutsideListAcceptProb
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F)) :
    Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          spacePointLemma10_2LocalOutsideList
            (K := K) (F := F) (m := m) (d0 := d0) B A Good view a)) =
      manifoldLDTOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toLowDegreeManifoldLDTOracle Good := by
  classical
  let e := manifoldLDTSampleViewParamEquiv (K := K) (F := F) (m := m)
  let E : ManifoldLDTView K F m × (Fin 3 → F) → Prop := fun p =>
    spacePointLemma10_2LocalOutsideList
      (K := K) (F := F) (m := m) (d0 := d0) B A Good p.1 p.2
  have hfull :
      manifoldLDTOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A.toLowDegreeManifoldLDTOracle Good =
        eventProb (fun p : ManifoldLDTView K F m × (Fin 3 → F) => E p) := by
    refine eventProb_equiv e
      (fun R : ManifoldLDTSample K F m =>
        manifoldLDTAccepts (K := K) (F := F) (m := m) B
          A.toLowDegreeManifoldLDTOracle R ∧
          manifoldLDTOutsideList (K := K) (F := F) (m := m) B Good R)
      (fun p : ManifoldLDTView K F m × (Fin 3 → F) => E p) ?_
    intro R
    simp [e, E, manifoldLDTSampleViewParamEquiv,
      manifoldLDTAccepts, manifoldOracleValue,
      manifoldLDTOutsideList, manifoldQuery, manifoldParam, manifoldView,
      spacePointLemma10_2LocalOutsideList, spacePointLemma10_2LocalAccepts,
      spacePointLemma10_2LocalCandidateMatches, spacePointLinearCombination,
      ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
      ManifoldLDTRest.t₁, ManifoldLDTRest.t₂]
  rw [hfull]
  rw [eventProb_prod_eq_avg_right]

/--
Full-sampler local outside-list mass is bounded by the nonzero sampler
outside-list mass plus the forbidden `t₀ = 0` atom.
-/
theorem avg_spacePointLemma10_2LocalOutsideList_le_nonzeroOutside_add_inv_card
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F)) :
    Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          spacePointLemma10_2LocalOutsideList
            (K := K) (F := F) (m := m) (d0 := d0) B A Good view a)) ≤
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toLowDegreeManifoldLDTOracle Good +
        1 / (Fintype.card F : ℝ) := by
  rw [avg_spacePointLemma10_2LocalOutsideList_eq_manifoldLDTOutsideListAcceptProb
    (K := K) (F := F) (m := m) (d0 := d0) B A Good]
  exact manifoldLDTOutsideListAcceptProb_le_nonzero_add_inv_card
    (K := K) (F := F) (m := m) (d₀ := d0)
    B A.toLowDegreeManifoldLDTOracle Good

/--
The nonzero manifold outside-list mass for the canonical high-degree list is
bounded by the canonical Lemma 10.1 list-decoder error.  This connects the
local view-fiber proof to the `ListDecoderCertificate` generated from
Lemma 10.1.
-/
theorem manifoldNonzeroOutsideCanonicalListAcceptProb_le_paperListError
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    let H :=
      canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toLowDegreeManifoldLDTOracle H.candidates ≤
      (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 B A hsmall).listError := by
  classical
  intro H
  let C :=
    canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 B A hsmall
  have hsubset :
      ∀ R : ManifoldLDTNonzeroSample K F m,
        manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B
            A.toLowDegreeManifoldLDTOracle R ∧
          manifoldNonzeroOutsideList (K := K) (F := F) (m := m) B H.candidates R →
        C.accepts R ∧
          ListSoundness.missesAll C.observed C.candidateValue R := by
    intro R hR
    have hdet :
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R := by
      rw [DeterministicSpacePointOracle.deterministicSpacePointNonzeroAccepts_iff_dependent_or_manifoldNonzeroLDTAccepts
        (K := K) (F := F) (m := m) B A R]
      exact Or.inr hR.1
    refine ⟨?_, ?_⟩
    · simpa [C, canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1,
        canonicalHighDegreeSpacePointDeltaListDecoderCertificate_of_lemma10_1,
        canonicalHighDegreeSpacePointListDecoderCertificate_of_lemma10_1,
        LowDegreeHeavyList.toListDecoderCertificate] using hdet
    · intro P
      have hout := hR.2 P.1 P.2
      simpa [C, H, canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1,
        canonicalHighDegreeSpacePointDeltaListDecoderCertificate_of_lemma10_1,
        canonicalHighDegreeSpacePointListDecoderCertificate_of_lemma10_1,
        LowDegreeHeavyList.toListDecoderCertificate, manifoldNonzeroOutsideList,
        outsideLowDegreeList] using hout
  unfold manifoldNonzeroOutsideListAcceptProb
  exact (eventProb_mono hsubset).trans C.outsideListBound

/--
Consequently, the averaged local accepting outside-list mass for the canonical
paper list is bounded by the Lemma 10.1 list error plus the full-to-nonzero
conditioning atom.
-/
theorem avg_spacePointLemma10_2LocalOutsideCanonicalList_le_paperListError_add_inv_card
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    let H :=
      canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
    Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          spacePointLemma10_2LocalOutsideList
            (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates view a)) ≤
      (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 B A hsmall).listError +
        1 / (Fintype.card F : ℝ) := by
  intro H
  have hfull :=
    avg_spacePointLemma10_2LocalOutsideList_le_nonzeroOutside_add_inv_card
      (K := K) (F := F) (m := m) (d0 := d0) B A H.candidates
  have hnonzero :=
    manifoldNonzeroOutsideCanonicalListAcceptProb_le_paperListError
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 hsmall B A
  dsimp [H] at hnonzero
  linarith

omit [Fintype Fˣ] in
/--
Pointwise exact-explanation failure is bounded by outside-list mass plus the
polynomial-collision budget.  This is the finite version of the MR Lemma 10.2
step that turns pointwise candidate matches into exact agreement on the sampled
three-dimensional subspace.
-/
theorem avg_spacePointLemma10_2PointwiseExactExplanationFailure_le_outside_add_collision
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F))
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0) :
    Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          spacePointLemma10_2LocalAccepts
              (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
            ¬ ListSoundness.goodIndexedEvent Good
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A)
              view)) ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          spacePointLemma10_2LocalOutsideList
            (K := K) (F := F) (m := m) (d0 := d0) B A Good view a)) +
        (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
  classical
  let Outside : ManifoldLDTView K F m → (Fin 3 → F) → Prop := fun view a =>
    spacePointLemma10_2LocalOutsideList
      (K := K) (F := F) (m := m) (d0 := d0) B A Good view a
  let Bad : ManifoldLDTView K F m → (Fin 3 → F) → Prop := fun view a =>
    spacePointLemma10_2LocalAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
      ¬ ListSoundness.goodIndexedEvent Good
        (spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A)
        view
  have hpoint :
      ∀ view : ManifoldLDTView K F m,
        eventProb (Bad view) ≤
          eventProb (Outside view) +
            (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    intro view
    by_cases hExplained :
        ListSoundness.goodIndexedEvent Good
          (spacePointLemma10_2ViewExplains
            (K := K) (F := F) (m := m) (d0 := d0) A)
          view
    · have hfalse :
          (fun a : Fin 3 → F => Bad view a) =
            fun _a : Fin 3 → F => False := by
        funext a
        simp [Bad, hExplained]
      change eventProb (fun a : Fin 3 → F => Bad view a) ≤
        eventProb (Outside view) +
          (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0
      rw [hfalse, eventProb_false]
      have hout_nonneg : 0 ≤ eventProb (Outside view) := eventProb_nonneg _
      have hcollision_nonneg :
          0 ≤ (Good.card : ℝ) *
            plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
        have hthreshold_nonneg :
            0 ≤ plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
          unfold plowDimLemma10_2DegreeSpottingThreshold
          positivity
        exact mul_nonneg (Nat.cast_nonneg Good.card) hthreshold_nonneg
      linarith
    · let LocalAccept : (Fin 3 → F) → Prop := fun a =>
        spacePointLemma10_2LocalAccepts
          (K := K) (F := F) (m := m) (d0 := d0) B A view a
      let MatchesAny : (Fin 3 → F) → Prop := fun a =>
        ∃ P : MvPolynomial (Fin m) F,
          P ∈ Good ∧
            spacePointLemma10_2LocalAccepts
                (K := K) (F := F) (m := m) (d0 := d0) B A view a ∧
              spacePointLemma10_2LocalCandidateMatches
                (K := K) (F := F) (m := m) B P view a
      have hunexplained :
          ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
            ¬ spacePointLemma10_2ViewExplains
              (K := K) (F := F) (m := m) (d0 := d0) A P view := by
        intro P hP hPexplains
        exact hExplained ⟨P, hP, hPexplains⟩
      have hcover : ∀ a : Fin 3 → F, Bad view a → Outside view a ∨ MatchesAny a := by
        intro a ha
        by_cases hout : Outside view a
        · exact Or.inl hout
        · have hmatch : ∃ P : MvPolynomial (Fin m) F,
              P ∈ Good ∧
                spacePointLemma10_2LocalCandidateMatches
                  (K := K) (F := F) (m := m) B P view a := by
            by_contra hnone
            apply hout
            refine ⟨ha.1, ?_⟩
            intro P hP hPmatch
            exact hnone ⟨P, hP, hPmatch⟩
          rcases hmatch with ⟨P, hP, hPmatch⟩
          exact Or.inr ⟨P, hP, ha.1, hPmatch⟩
      have hbad_le :
          eventProb (Bad view) ≤ eventProb (fun a : Fin 3 → F => Outside view a ∨ MatchesAny a) :=
        eventProb_mono hcover
      have hor :
          eventProb (fun a : Fin 3 → F => Outside view a ∨ MatchesAny a) ≤
            eventProb (Outside view) + eventProb MatchesAny :=
        eventProb_or_le (Outside view) MatchesAny
      have hmatches :
          eventProb MatchesAny ≤
            (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
        dsimp [MatchesAny]
        exact
          spacePointLemma10_2_localAcceptsAnyUnexplainedCandidateMass_le_card_mul
            (K := K) (F := F) (m := m) (d0 := d0)
            hm B A Good view hdegree hunexplained
      linarith
  have havg_le :
      Probability.avg (fun view : ManifoldLDTView K F m => eventProb (Bad view)) ≤
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (Outside view) +
            (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0) :=
    Probability.avg_le_avg' hpoint
  have hright :
      Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (Outside view) +
            (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0) =
        Probability.avg (fun view : ManifoldLDTView K F m => eventProb (Outside view)) +
          (Good.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    rw [avg_add_const]
  dsimp [Bad, Outside] at havg_le hright ⊢
  rwa [hright] at havg_le

/--
Pointwise exact-explanation lower bound for the canonical Lemma 10.2 list.
This is the pointwise form used in the paper, in place of a view-level
`¬ Consistent ∨ explained` statement.
-/
theorem avg_spacePointLemma10_2PointwiseExactExplanationCanonical_ge
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    let H :=
      canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
    1 -
        ((canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
          (K := K) (F := F) (m := m) (d0 := d0)
          H10_1 hm hm3 B A hsmall).listError +
          1 / (Fintype.card F : ℝ) +
          (H.candidates.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0) ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          ¬ spacePointLemma10_2LocalAccepts
              (K := K) (F := F) (m := m) (d0 := d0) B A view a ∨
            ListSoundness.goodIndexedEvent H.candidates
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A)
              view)) := by
  classical
  intro H
  let Bad : ManifoldLDTView K F m × (Fin 3 → F) → Prop := fun sample =>
    spacePointLemma10_2LocalAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A sample.1 sample.2 ∧
      ¬ ListSoundness.goodIndexedEvent H.candidates
        (spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A)
        sample.1
  let GoodPoint : ManifoldLDTView K F m × (Fin 3 → F) → Prop := fun sample =>
    ¬ spacePointLemma10_2LocalAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A sample.1 sample.2 ∨
      ListSoundness.goodIndexedEvent H.candidates
        (spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A)
        sample.1
  have hbad_avg :
      Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F => Bad (view, a))) ≤
        (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
          (K := K) (F := F) (m := m) (d0 := d0)
          H10_1 hm hm3 B A hsmall).listError +
          1 / (Fintype.card F : ℝ) +
          (H.candidates.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    have hfailure :=
      avg_spacePointLemma10_2PointwiseExactExplanationFailure_le_outside_add_collision
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A H.candidates
        (fun P hP => H.degree_mem P hP)
    have havg :=
      avg_spacePointLemma10_2LocalOutsideCanonicalList_le_paperListError_add_inv_card
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 hsmall B A
    dsimp [H] at havg
    dsimp [Bad] at hfailure ⊢
    linarith
  have hbad_prod :
      eventProb Bad ≤
        (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
          (K := K) (F := F) (m := m) (d0 := d0)
          H10_1 hm hm3 B A hsmall).listError +
          1 / (Fintype.card F : ℝ) +
          (H.candidates.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    rw [eventProb_prod_eq_avg_right]
    exact hbad_avg
  have hgood_eq : eventProb GoodPoint = 1 - eventProb Bad := by
    have hnot : (fun sample : ManifoldLDTView K F m × (Fin 3 → F) =>
        ¬ Bad sample) = GoodPoint := by
      funext sample
      by_cases haccept :
          spacePointLemma10_2LocalAccepts
            (K := K) (F := F) (m := m) (d0 := d0) B A sample.1 sample.2
      · by_cases hgood :
            ListSoundness.goodIndexedEvent H.candidates
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A)
              sample.1 <;>
          simp [Bad, GoodPoint, haccept, hgood]
      · simp [Bad, GoodPoint, haccept]
    rw [← hnot]
    exact eventProb_not_eq_one_sub Bad
  have hgood_avg :
      eventProb GoodPoint =
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F => GoodPoint (view, a))) := by
    rw [eventProb_prod_eq_avg_right]
  rw [← hgood_avg, hgood_eq]
  linarith

omit [Fintype Fˣ] in
/--
The pointwise explanation loss produced by the canonical Lemma 10.1
high-degree list in the proof of Lemma 10.2: the Lemma 10.1 outside-list error,
the nonzero/full-sampler `1 / |F|` loss, and the collision budget for local
candidate matching.
-/
def plowDimLemma10_2PointwiseExactLoss
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) : ℝ :=
  (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
    (K := K) (F := F) (m := m) (d0 := d0)
    H10_1 hm hm3 B A hsmall).listError +
    1 / (Fintype.card F : ℝ) +
    (((canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0)
      B hm hsmall).candidates.card : ℕ) : ℝ) *
      plowDimLemma10_2DegreeSpottingThreshold F m d0

omit [Fintype Fˣ] in
/--
Level-consistent views that are not explained by the candidate list force
local accepting outside-list mass.  This is the quantitative Section 6
averaging step before the paper chooses concrete `level`, `rad`, and
`δPrune` parameters.
-/
theorem eventProb_levelConsistent_notExplained_mul_rad_le_avg_localOutsideList
    (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (Good : Finset (MvPolynomial (Fin m) F))
    (level rad : ℝ)
    (hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0)
    (hrad_le :
      rad ≤ level - (Good.card : ℝ) *
        plowDimLemma10_2DegreeSpottingThreshold F m d0) :
    eventProb (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2LevelConsistent
            (K := K) (F := F) (m := m) (d0 := d0) B A level view ∧
          ¬ ListSoundness.goodIndexedEvent Good
            (spacePointLemma10_2ThresholdExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A level)
            view) * rad ≤
      Probability.avg (fun view : ManifoldLDTView K F m =>
        eventProb (fun a : Fin 3 → F =>
          spacePointLemma10_2LocalOutsideList
            (K := K) (F := F) (m := m) (d0 := d0) B A Good view a)) := by
  let Bad : ManifoldLDTView K F m → Prop := fun view =>
    spacePointLemma10_2LevelConsistent
        (K := K) (F := F) (m := m) (d0 := d0) B A level view ∧
      ¬ ListSoundness.goodIndexedEvent Good
        (spacePointLemma10_2ThresholdExplains
          (K := K) (F := F) (m := m) (d0 := d0) B A level)
        view
  let Z : ManifoldLDTView K F m → ℝ := fun view =>
    eventProb (fun a : Fin 3 → F =>
      spacePointLemma10_2LocalOutsideList
        (K := K) (F := F) (m := m) (d0 := d0) B A Good view a)
  have hpoint : ∀ view : ManifoldLDTView K F m, Bad view → rad ≤ Z view := by
    intro view hbad
    have hunexplained :
        ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
          ¬ spacePointLemma10_2ViewExplains
            (K := K) (F := F) (m := m) (d0 := d0) A P view := by
      intro P hP hview
      exact hbad.2 ⟨P, hP, hview, hbad.1⟩
    have hlocal :=
      spacePointLemma10_2_localOutsideListMass_ge_level_sub_collisionBudget
        (K := K) (F := F) (m := m) (d0 := d0)
        hm B A Good level view hdegree hbad.1 hunexplained
    exact hrad_le.trans hlocal
  have hnonneg : ∀ view : ManifoldLDTView K F m, 0 ≤ Z view := by
    intro view
    exact eventProb_nonneg _
  simpa [Bad, Z] using
    eventProb_mul_le_avg_of_event_imp_le
      (Ω := ManifoldLDTView K F m) Bad Z hnonneg hpoint

/--
Canonical-list form of the previous lemma combined with the Lemma 10.1
outside-list certificate.  This is the main inequality behind the paper's
parameter selection in Lemma 10.2.
-/
theorem eventProb_levelConsistent_notExplained_canonical_mul_rad_le_paperListError_add_inv_card
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (level rad : ℝ)
    (hrad_le :
      rad ≤ level -
        (((canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℕ) : ℝ) *
          plowDimLemma10_2DegreeSpottingThreshold F m d0) :
    eventProb (fun view : ManifoldLDTView K F m =>
        spacePointLemma10_2LevelConsistent
            (K := K) (F := F) (m := m) (d0 := d0) B A level view ∧
          ¬ ListSoundness.goodIndexedEvent
            (canonicalHighDegreeSpacePointPaperHeavyList
              (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
            (spacePointLemma10_2ThresholdExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A level)
            view) * rad ≤
      (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 B A hsmall).listError +
        1 / (Fintype.card F : ℝ) := by
  let H :=
    canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  have hdegree :
      ∀ P : MvPolynomial (Fin m) F, P ∈ H.candidates → P.totalDegree ≤ m * d0 := by
    intro P hP
    exact H.degree_mem P hP
  have hmass :=
    eventProb_levelConsistent_notExplained_mul_rad_le_avg_localOutsideList
      (K := K) (F := F) (m := m) (d0 := d0)
      hm B A H.candidates level rad hdegree (by simpa [H] using hrad_le)
  have havg :=
    avg_spacePointLemma10_2LocalOutsideCanonicalList_le_paperListError_add_inv_card
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 hsmall B A
  dsimp [H] at havg
  exact hmass.trans havg

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Thresholded explanation has the low local restriction degree required by the
top-homogeneous pruning theorem.
-/
theorem spacePointRestrictionDegreeLE_of_spacePointLemma10_2ThresholdExplains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (level : ℝ) (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m)
    (hExplains :
      spacePointLemma10_2ThresholdExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A level P view) :
    spacePointRestrictionDegreeLE (K := K) (F := F) P view d0 :=
  spacePointRestrictionDegreeLE_of_spacePointLemma10_2ViewExplains
    (K := K) (F := F) (m := m) (d0 := d0) A P view hExplains.1

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Thresholded explanation forces the candidate's view density to be at least the
threshold level.
-/
theorem level_le_spacePointLemma10_2ViewDensity_of_thresholdExplains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (level : ℝ) (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m)
    (hExplains :
      spacePointLemma10_2ThresholdExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A level P view) :
    level ≤ spacePointLemma10_2ViewDensity
      (K := K) (F := F) (m := m) B P view := by
  have hcons_le_density :=
    spacePointLemma10_2ViewConsistencyMass_le_density_of_explains
      (K := K) (F := F) (m := m) (d0 := d0) B A P view hExplains.1
  exact hExplains.2.trans hcons_le_density

omit [Algebra K F] [Fintype Fˣ] in
/--
The canonical high-degree paper list has the pruning budget needed by
MR Lemma 10.2.

The proof combines the Plotkin `8/epsilon` list-size bound with the paper's
top-homogeneous spotting threshold
`m*d0/|F| + 1/|F| <= epsilon_0 / t`.
-/
theorem canonicalHighDegreeSpacePointPaperHeavyList_pruneBudget_le_epsilon0
    (hm : 0 < m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F) :
    ((canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℝ) *
        plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
      plowDimLemma10_2Epsilon0 F m d0 := by
  classical
  let H :=
    canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  let t : ℝ := H.candidates.card
  by_cases hzero : H.candidates.card = 0
  · have heps0_nonneg : 0 ≤ plowDimLemma10_2Epsilon0 F m d0 := by
      unfold plowDimLemma10_2Epsilon0
      positivity
    simpa [H, t, hzero] using heps0_nonneg
  · have ht_pos : 0 < t := by
      dsimp [t]
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
    have ht_le :
        t ≤ 8 /
          (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) := by
      dsimp [t, H]
      simpa using
        canonicalHighDegreeSpacePointPaperHeavyList_card_le_eight_div_epsilon
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
    have hspot :
        plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
          plowDimLemma10_2Epsilon0 F m d0 / t :=
      plowDimLemma10_2DegreeSpottingThreshold_le_epsilon0_div_of_list_bound
        (K := K) (F := F) (m := m) (d0 := d0) hm hd0
        (mrTheorem21DeltaLowerBound_lt_two_of_subspaceLoss_lt_one
          (K := K) (F := F) (m := m) (d0 := d0) hsmall)
        ht_pos ht_le
    calc
      ((canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℝ) *
          plowDimLemma10_2DegreeSpottingThreshold F m d0
          = t * plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
            rfl
      _ ≤ t * (plowDimLemma10_2Epsilon0 F m d0 / t) :=
          mul_le_mul_of_nonneg_left hspot ht_nonneg
      _ = plowDimLemma10_2Epsilon0 F m d0 := by
          field_simp [ne_of_gt ht_pos]

/--
The canonical pointwise list-production and pruning losses fit inside
`21/2` times the paper-tight `plowDimLemma10_2PaperEpsilon`.

The paper-tight epsilon uses the `1`/`1` delta coefficients, while the list
error is expressed with the padded delta scale.  The inequalities
`mrTheorem21DeltaLowerBound ≤ 8 * mrTheorem21DeltaLowerBoundPaper` and
`mrTheorem21DeltaLowerBound ≥ 4 * mrTheorem21DeltaLowerBoundPaper` therefore
force the conservative `21/2` loss constant.  This margin is used later
to show `loss + eps ≤ slack`, with the paper slack bounded below by
`(380/128) * 4 * eps = 11.875 * eps`; a
rounder constant like `11` would give `loss + eps ≤ 12 * eps`, which is
not `≤ 11.875 * eps`, so the margin has to stay under `10.875`. -/
theorem plowDimLemma10_2PointwiseExactLoss_add_epsilon0_le_twentyOneHalves_paperEpsilon
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    plowDimLemma10_2PointwiseExactLoss
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 hsmall B A +
      plowDimLemma10_2Epsilon0 F m d0 ≤
        (21 / 2) * plowDimLemma10_2PaperEpsilon K F m d0 := by
  classical
  let δ : ℝ := mrTheorem21DeltaLowerBound K F m d0
  let E : ℝ := mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0
  let epsTight : ℝ := plowDimLemma10_2PaperEpsilon K F m d0
  let eps0 : ℝ := plowDimLemma10_2Epsilon0 F m d0
  let a : ℝ := ((m * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ)
  let invF : ℝ := 1 / (Fintype.card F : ℝ)
  let H :=
    canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    exact mrTheorem21DeltaLowerBound_nonneg K F m d0
  have hδ_small : δ < 1 := by
    dsimp [δ]
    have hsmall' := hsmall
    norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant] at hsmall'
    have hnonneg := hδ_nonneg
    dsimp [δ] at hnonneg
    nlinarith
  have hinvF_le_delta : invF ≤ δ := by
    dsimp [invF, δ]
    exact
      inv_card_largeField_le_delta_of_mrTheorem21DeltaLowerBound_le
        (K := K) (F := F) (m := m) (d := d0) hm (le_refl _)
  have heps0_le_delta_div_four : eps0 ≤ δ / 4 := by
    have h :=
      four_sqrt_highDegree_div_card_le_mrTheorem21DeltaLowerBound
        (K := K) (F := F) (m := m) (d0 := d0) hm
        (by
          dsimp [δ] at hδ_small
          linarith)
    have h' : 4 * eps0 ≤ δ := by
      simpa [eps0, plowDimLemma10_2Epsilon0, δ] using h
    linarith
  have heps0_nonneg : 0 ≤ eps0 := by
    dsimp [eps0, plowDimLemma10_2Epsilon0]
    exact Real.sqrt_nonneg _
  have ha_eq : eps0 ^ (2 : ℕ) = a := by
    dsimp [eps0, a, plowDimLemma10_2Epsilon0]
    rw [Real.sq_sqrt]
    positivity
  have heps0_le_one : eps0 ≤ 1 := by
    nlinarith [heps0_le_delta_div_four, hδ_small]
  have ha_le_eps0 : a ≤ eps0 := by
    nlinarith [ha_eq, heps0_nonneg, heps0_le_one]
  have hcollision_eq :
      ((((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) = a + invF := by
    dsimp [a, invF]
    norm_num [Nat.cast_add, Nat.cast_mul]
    ring
  have hlistError_eq :
      (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 B A hsmall).listError =
        E + E / 4 +
          ((((m * d0) + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    dsimp [E,
      canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1,
      canonicalHighDegreeSpacePointDeltaListDecoderCertificate_of_lemma10_1,
      canonicalHighDegreeSpacePointListDecoderCertificate_of_lemma10_1,
      LowDegreeHeavyList.toListDecoderCertificate,
      plowDimLemma10_2HighDegreeHeavyThreshold]
  have hspot :
      (H.candidates.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤
        eps0 := by
    dsimp [H, eps0]
    simpa [plowDimLemma10_2DegreeSpottingThreshold] using
      canonicalHighDegreeSpacePointPaperHeavyList_pruneBudget_le_epsilon0
        (K := K) (F := F) (m := m) (d0 := d0) hm hd0 hsmall B
  have hloss_bound :
      plowDimLemma10_2PointwiseExactLoss
          (K := K) (F := F) (m := m) (d0 := d0)
          H10_1 hm hm3 hsmall B A +
        eps0 ≤ E + E / 4 + (a + invF) + invF + eps0 + eps0 := by
    dsimp [plowDimLemma10_2PointwiseExactLoss, H]
    rw [hlistError_eq, hcollision_eq]
    linarith
  have hE_eq : E = 128 * δ := by
    dsimp [E, δ]
  have hδ_le_eight_paper :
      δ ≤ 8 * mrTheorem21DeltaLowerBoundPaper K F m d0 := by
    dsimp [δ]
    exact
      mrTheorem21DeltaLowerBound_le_eight_mul_mrTheorem21DeltaLowerBoundPaper
        (K := K) (F := F) (m := m) (d0 := d0)
  have hepsTight_eq : epsTight = 128 * mrTheorem21DeltaLowerBoundPaper K F m d0 := by
    dsimp [epsTight, plowDimLemma10_2PaperEpsilon]
  have hδ_le_epsTight_div_sixteen : δ ≤ epsTight / 16 := by
    rw [hepsTight_eq]
    linarith [hδ_le_eight_paper]
  have hE_le_eight_epsTight : E ≤ 8 * epsTight := by
    rw [hE_eq]
    linarith [hδ_le_epsTight_div_sixteen]
  calc
    plowDimLemma10_2PointwiseExactLoss
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 hsmall B A +
      plowDimLemma10_2Epsilon0 F m d0
        = plowDimLemma10_2PointwiseExactLoss
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 hsmall B A + eps0 := by rfl
    _ ≤ E + E / 4 + (a + invF) + invF + eps0 + eps0 := hloss_bound
    _ ≤ (21 / 2) * epsTight := by
      nlinarith [hE_le_eight_epsTight, hδ_le_epsTight_div_sixteen,
        hinvF_le_delta, heps0_le_delta_div_four, ha_le_eps0, hδ_nonneg]
    _ = (21 / 2) * plowDimLemma10_2PaperEpsilon K F m d0 := by rfl

omit [Algebra K F] [Fintype Fˣ] in
/--
The useful sublist pruned from the canonical high-degree paper list satisfies
the `4 / δList` size budget used by the sampler step, with
`δList = epsilon / 2` and `epsilon = 2^7 * Delta`.
-/
theorem canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_deltaList
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop) :
    (((usefulSublist
        (canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
        Explains
        (plowDimLemma10_2DegreeSpottingThreshold F m d0)).card : ℕ) : ℝ) ≤
      4 /
        ((mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 2) := by
  classical
  let H :=
    canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  let θ := plowDimLemma10_2DegreeSpottingThreshold F m d0
  let eps : ℝ := mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0
  have hsub_nat :
      (usefulSublist H.candidates Explains θ).card ≤ H.candidates.card := by
    exact Finset.card_le_card (by
      intro P hP
      exact (mem_usefulSublist_iff.1 hP).1)
  have hsub : ((usefulSublist H.candidates Explains θ).card : ℝ) ≤
      (H.candidates.card : ℝ) := by
    exact_mod_cast hsub_nat
  have hH :
      (H.candidates.card : ℝ) ≤ 8 / eps := by
    dsimp [H, eps]
    simpa using
      canonicalHighDegreeSpacePointPaperHeavyList_card_le_eight_div_epsilon
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  have heps_pos : 0 < eps := by
    have hτ :=
      plowDimLemma10_2HighDegreeHeavyThreshold_pos
        (K := K) (F := F) (m := m) (d0 := d0) hm
    unfold plowDimLemma10_2HighDegreeHeavyThreshold at hτ
    dsimp [eps]
    nlinarith
  have hbudget : 8 / eps = 4 / (eps / 2) := by
    field_simp [ne_of_gt heps_pos]
    ring
  calc
    (((usefulSublist
        (canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
        Explains
        (plowDimLemma10_2DegreeSpottingThreshold F m d0)).card : ℕ) : ℝ)
        = ((usefulSublist H.candidates Explains θ).card : ℝ) := by
          rfl
    _ ≤ (H.candidates.card : ℝ) := hsub
    _ ≤ 8 / eps := hH
    _ = 4 / (eps / 2) := hbudget

omit [Algebra K F] [Fintype Fˣ] in
/--
The `4/δList` list-size budget continues to hold at the paper-tight sampler
parameter `plowDimLemma10_2PaperDeltaList` (built from
`mrTheorem21DeltaLowerBoundPaper`), since the tight threshold is *smaller*
than the padded one used by
`canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_deltaList`
(padded `eps ≤ 8 * ` tight `eps`), so `4 / (padded/2) ≤ 4 / (tight/2)`: a
smaller denominator only makes the RHS budget looser. -/
theorem canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_paperDeltaList
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop) :
    (((usefulSublist
        (canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
        Explains
        (plowDimLemma10_2DegreeSpottingThreshold F m d0)).card : ℕ) : ℝ) ≤
      4 / plowDimLemma10_2PaperDeltaList K F m d0 := by
  have hcard := canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_deltaList
    (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B Explains
  have hδ_pos := mrTheorem21DeltaLowerBoundPaper_pos (K := K) (F := F) (m := m) (d0 := d0) hm
  have heps_pos : 0 < plowDimLemma10_2PaperEpsilon K F m d0 := by
    dsimp [plowDimLemma10_2PaperEpsilon, mrPlanePointSoundnessConstant]
    nlinarith
  have hle_padded :
      plowDimLemma10_2PaperEpsilon K F m d0 ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 := by
    dsimp [plowDimLemma10_2PaperEpsilon]
    have hpaper_le :=
      mrTheorem21DeltaLowerBoundPaper_le (K := K) (F := F) (m := m) (d := d0)
    unfold mrPlanePointSoundnessConstant
    nlinarith [hpaper_le]
  have hbridge :
      4 / ((mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) / 2) ≤
        4 / (plowDimLemma10_2PaperEpsilon K F m d0 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hle_padded]
  have := hcard.trans hbridge
  dsimp [plowDimLemma10_2PaperDeltaList]
  exact this

/--
MR Lemma 10.2 following the paper's pointwise argument, with the final numeric
parameter inequalities left as hypotheses.  This theorem combines the canonical
high-degree list from Lemma 10.1, pointwise exact-explanation production,
pruning, sampler consolidation, and the top-homogeneous degree collapse.
-/
theorem plowDim_lemma10_2_pointwiseDegreeConsolidation_of_parameterBounds
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (level rad γ : ℝ)
    (hrad_pos : 0 < rad)
    (hlevel_nonneg : 0 ≤ level)
    (hgamma :
      γ ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          ((canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 B A hsmall).listError +
            1 / (Fintype.card F : ℝ) +
            (((canonicalHighDegreeSpacePointPaperHeavyList
              (K := K) (F := F) (m := m) (d0 := d0)
              B hm hsmall).candidates.card : ℕ) : ℝ) *
              plowDimLemma10_2DegreeSpottingThreshold F m d0) -
          plowDimLemma10_2Epsilon0 F m d0 -
          level)
    (hrad_target :
      rad ≤ level - plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A)
    (hsampler_budget :
      (4 / plowDimLemma10_2PaperDeltaList K F m d0) *
          ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
            rad ^ (2 : ℕ)) <
        γ) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  classical
  let H :=
    canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  let Accept : ManifoldLDTView K F m → (Fin 3 → F) → Prop := fun view a =>
    spacePointLemma10_2LocalAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A view a
  let Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop :=
    spacePointLemma10_2ViewExplains
      (K := K) (F := F) (m := m) (d0 := d0) A
  let density : MvPolynomial (Fin m) F → ManifoldLDTView K F m → ℝ :=
    spacePointLemma10_2ViewDensity (K := K) (F := F) (m := m) B
  let target : ℝ :=
    plowDimLemma10_2TargetAgreement
      (K := K) (F := F) (m := m) (d0 := d0) B A
  let slack : ℝ :=
    (mrSubspacePointSoundnessConstant - 4) *
      mrTheorem21DeltaLowerBound K F m d0
  let δPrune : ℝ :=
    (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 B A hsmall).listError +
      1 / (Fintype.card F : ℝ) +
      (H.candidates.card : ℝ) * plowDimLemma10_2DegreeSpottingThreshold F m d0
  have hselected :
      ∃ P : MvPolynomial (Fin m) F,
        P ∈ usefulSublist H.candidates Explains
            ((m * d0 : ℝ) / (Fintype.card F : ℝ) +
              1 / (Fintype.card F : ℝ)) ∧
          P ∈ H.candidates ∧ P.totalDegree ≤ d0 ∧ target ≤ lowDegreeAgreementProb B P := by
    exact
      spacePoint_pointwise_pruned_degreeConsolidation_selects_lowDegree_candidate
        (K := K) (F := F) (Candidate := MvPolynomial (Fin m) F)
        (m := m) (d0 := d0)
        H.candidates Accept Explains density (fun P => lowDegreeAgreementProb B P)
        (fun P => P)
        (δPrune := δPrune) (ε := plowDimLemma10_2Epsilon0 F m d0)
        (level := level) (τ := target) (rad := rad) (γ := γ)
        (δList := plowDimLemma10_2PaperDeltaList K F m d0)
        (H := (Fintype.card K : ℝ)) (Fbudget := (Fintype.card F : ℝ))
        (μ := target + slack)
        (by
          intro P hP
          exact H.degree_mem P hP)
        (by
          intro P _hP view hExplains
          exact
            spacePointRestrictionDegreeLE_of_spacePointLemma10_2ViewExplains
              (K := K) (F := F) (m := m) (d0 := d0) A P view hExplains)
        (by
          simpa [H, plowDimLemma10_2DegreeSpottingThreshold] using
            canonicalHighDegreeSpacePointPaperHeavyList_pruneBudget_le_epsilon0
              (K := K) (F := F) (m := m) (d0 := d0) hm hd0 hsmall B)
        (by
          dsimp [δPrune, H, Accept, Explains]
          simpa [H] using
            avg_spacePointLemma10_2PointwiseExactExplanationCanonical_ge
              (K := K) (F := F) (m := m) (d0 := d0)
              H10_1 hm hm3 hsmall B A)
        (by
          dsimp [target, slack, Accept]
          simpa [spacePointLemma10_2ViewConsistencyMass,
            spacePointLemma10_2LocalAccepts] using
            avg_viewConsistencyMass_ge_targetAgreement_add_paperSlack
              (K := K) (F := F) (m := m) (d0 := d0) hm3 B A)
        (by
          dsimp [target, slack, δPrune, H] at hgamma ⊢
          simpa [H] using hgamma)
        hlevel_nonneg
        (by
          intro P view _hP hExplains
          have hcons_le_density :=
            spacePointLemma10_2ViewConsistencyMass_le_density_of_explains
              (K := K) (F := F) (m := m) (d0 := d0) B A P view hExplains
          dsimp [Accept, density]
          simpa [spacePointLemma10_2ViewConsistencyMass,
            spacePointLemma10_2LocalAccepts] using hcons_le_density)
        hrad_pos
        (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))
        (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F))
        (by simpa [target] using hrad_target)
        (by
          dsimp [Explains]
          simpa [H, plowDimLemma10_2DegreeSpottingThreshold] using
            canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_paperDeltaList
              (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B
              (spacePointLemma10_2ViewExplains
                (K := K) (F := F) (m := m) (d0 := d0) A))
        (by simpa using hsampler_budget)
        (by
          intro P _hP
          dsimp [density]
          exact
            spacePointLemma10_2ViewDensity_variance_le_inv_cardK_add_inv_cardF
              (K := K) (F := F) (m := m) B P)
  rcases hselected with ⟨P, _hUseful, _hGood, hdeg, hagree⟩
  exact ⟨P, hdeg, by simpa [target] using hagree⟩

/--
Pointwise form of Lemma 10.2 with the sampler supplied as a
per-candidate deviation theorem.  This follows the proof of MR Lemma
10.2 more literally than the variance/radius version above:

* Lemma 10.1 gives the canonical high-degree list and pointwise
  exact-explanation loss.
* Lemma 6.2 prunes low-use candidates, losing `epsilon0`.
* Lemma 6.3 uses a sampler deviation bound for the useful list to find a
  globally heavy candidate.
* Lemma 6.4/top-homogeneous spotting collapses its degree from `≤ m*d0` to
  `≤ d0`.
-/
theorem plowDim_lemma10_2_pointwiseDeviationDegreeConsolidation_of_parameterBounds
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (epsSampler η : ℝ)
    (hlevel_nonneg :
      0 ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          (plowDimLemma10_2PointwiseExactLoss
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 hsmall B A +
            plowDimLemma10_2Epsilon0 F m d0) -
          epsSampler)
    (hagreement_budget :
      plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          (plowDimLemma10_2PointwiseExactLoss
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 hsmall B A +
            plowDimLemma10_2Epsilon0 F m d0) -
          2 * epsSampler)
    (hη_nonneg : 0 ≤ η)
    (hDeviationBudget :
      (4 / plowDimLemma10_2PaperDeltaList K F m d0) * η < epsSampler)
    (hDeviation :
      let H :=
        canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
      let Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop :=
        spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A
      ∀ P : MvPolynomial (Fin m) F,
        P ∈ usefulSublist H.candidates Explains
          (plowDimLemma10_2DegreeSpottingThreshold F m d0) →
          eventProb (fun view : ManifoldLDTView K F m =>
            lowDegreeAgreementProb B P + epsSampler ≤
              spacePointLemma10_2ViewDensity
                (K := K) (F := F) (m := m) B P view) ≤ η) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  classical
  let H :=
    canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
  let Accept : ManifoldLDTView K F m → (Fin 3 → F) → Prop := fun view a =>
    spacePointLemma10_2LocalAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A view a
  let Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop :=
    spacePointLemma10_2ViewExplains
      (K := K) (F := F) (m := m) (d0 := d0) A
  let Useful : Finset (MvPolynomial (Fin m) F) :=
    usefulSublist H.candidates Explains
      (plowDimLemma10_2DegreeSpottingThreshold F m d0)
  let density : MvPolynomial (Fin m) F → ManifoldLDTView K F m → ℝ :=
    spacePointLemma10_2ViewDensity (K := K) (F := F) (m := m) B
  let target : ℝ :=
    plowDimLemma10_2TargetAgreement
      (K := K) (F := F) (m := m) (d0 := d0) B A
  let slack : ℝ :=
    (mrSubspacePointSoundnessConstant - 4) *
      mrTheorem21DeltaLowerBound K F m d0
  let exactLoss : ℝ :=
    plowDimLemma10_2PointwiseExactLoss
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 hsmall B A
  let eps0 : ℝ := plowDimLemma10_2Epsilon0 F m d0
  have hFullH :
      1 - exactLoss ≤
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F =>
            ¬ Accept view a ∨ ListSoundness.goodIndexedEvent H.candidates Explains view)) := by
    dsimp [exactLoss, Accept, Explains, H]
    simpa [plowDimLemma10_2PointwiseExactLoss] using
      avg_spacePointLemma10_2PointwiseExactExplanationCanonical_ge
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 hsmall B A
  have hθ_nonneg :
      0 ≤ plowDimLemma10_2DegreeSpottingThreshold F m d0 := by
    unfold plowDimLemma10_2DegreeSpottingThreshold
    positivity
  have hPruneBudget :
      (H.candidates.card : ℝ) *
          plowDimLemma10_2DegreeSpottingThreshold F m d0 ≤ eps0 := by
    dsimp [H, eps0]
    simpa [plowDimLemma10_2DegreeSpottingThreshold] using
      canonicalHighDegreeSpacePointPaperHeavyList_pruneBudget_le_epsilon0
        (K := K) (F := F) (m := m) (d0 := d0) hm hd0 hsmall B
  have hPrunedFullRaw :=
    (usefulSublist_pointwise_pruning_consolidation
      (Ω := ManifoldLDTView K F m) (X := Fin 3 → F)
      H.candidates Accept Explains
      hθ_nonneg hPruneBudget hFullH).2
  have hPrunedFull :
      1 - (exactLoss + eps0) ≤
        Probability.avg (fun view : ManifoldLDTView K F m =>
          eventProb (fun a : Fin 3 → F =>
            ¬ Accept view a ∨ ListSoundness.goodIndexedEvent Useful Explains view)) := by
    dsimp [Useful, eps0] at hPrunedFullRaw ⊢
    linarith
  have hAcceptAvg :
      target + slack ≤
        Probability.avg (fun view : ManifoldLDTView K F m => eventProb (Accept view)) := by
    dsimp [target, slack, Accept]
    simpa [spacePointLemma10_2ViewConsistencyMass,
      spacePointLemma10_2LocalAccepts] using
      avg_viewConsistencyMass_ge_targetAgreement_add_paperSlack
        (K := K) (F := F) (m := m) (d0 := d0) hm3 B A
  have hCard :
      (Useful.card : ℝ) ≤ 4 / plowDimLemma10_2PaperDeltaList K F m d0 := by
    dsimp [Useful, Explains]
    simpa [H, plowDimLemma10_2DegreeSpottingThreshold] using
      canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_paperDeltaList
        (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B
        (spacePointLemma10_2ViewExplains
          (K := K) (F := F) (m := m) (d0 := d0) A)
  have hselected :
      ∃ P : MvPolynomial (Fin m) F,
        P ∈ Useful ∧ P.totalDegree ≤ d0 ∧
          target + slack - (exactLoss + eps0) - 2 * epsSampler ≤
            lowDegreeAgreementProb B P := by
    exact
      spacePoint_pointwise_deviation_degreeConsolidation_selects_lowDegree_candidate
        (K := K) (F := F) (Candidate := MvPolynomial (Fin m) F)
        (m := m) (d0 := d0)
        Useful Accept Explains density (fun P => lowDegreeAgreementProb B P)
        (fun P => P)
        (δ := exactLoss + eps0) (eps := epsSampler) (η := η)
        (L := 4 / plowDimLemma10_2PaperDeltaList K F m d0)
        (μ := target + slack)
        (by
          intro P hP
          have hPH : P ∈ H.candidates := (mem_usefulSublist_iff.1 hP).1
          exact H.degree_mem P hPH)
        (by
          intro P _hP view hExplains
          exact
            spacePointRestrictionDegreeLE_of_spacePointLemma10_2ViewExplains
              (K := K) (F := F) (m := m) (d0 := d0) A P view hExplains)
        (by
          intro P hP
          have hUse := (mem_usefulSublist_iff.1 hP).2
          simpa [Useful, Explains, plowDimLemma10_2DegreeSpottingThreshold] using hUse)
        hPrunedFull
        hAcceptAvg
        (by
          dsimp [target, slack, exactLoss, eps0] at hlevel_nonneg ⊢
          simpa [plowDimLemma10_2PointwiseExactLoss] using hlevel_nonneg)
        (by
          intro P view _hP hExplains
          have hcons_le_density :=
            spacePointLemma10_2ViewConsistencyMass_le_density_of_explains
              (K := K) (F := F) (m := m) (d0 := d0) B A P view hExplains
          dsimp [Accept, density]
          simpa [spacePointLemma10_2ViewConsistencyMass,
            spacePointLemma10_2LocalAccepts] using hcons_le_density)
        hη_nonneg
        hCard
        hDeviationBudget
        (by
          intro P hP
          dsimp [density]
          simpa [H, Explains, Useful, plowDimLemma10_2DegreeSpottingThreshold] using
            hDeviation P hP)
  rcases hselected with ⟨P, _hP, hdeg, hheavy⟩
  refine ⟨P, hdeg, ?_⟩
  have htarget_budget :
      target ≤ target + slack - (exactLoss + eps0) - 2 * epsSampler := by
    dsimp [target, slack, exactLoss, eps0] at hagreement_budget ⊢
    simpa [plowDimLemma10_2PointwiseExactLoss] using hagreement_budget
  exact htarget_budget.trans hheavy

/--
Chebyshev-instantiated form of the pointwise Lemma 10.2 argument.  This discharges
the per-candidate sampler deviation hypothesis from the
SpacePoint view-density variance estimate.  The remaining numeric hypothesis
is exactly the union-bound budget
`(4 / δList) * ((1/|K| + 1/|F|) / epsSampler^2) < epsSampler`.
-/
theorem plowDim_lemma10_2_pointwiseChebyshevDegreeConsolidation_of_parameterBounds
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (epsSampler : ℝ)
    (hepsSampler_pos : 0 < epsSampler)
    (hlevel_nonneg :
      0 ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          (plowDimLemma10_2PointwiseExactLoss
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 hsmall B A +
            plowDimLemma10_2Epsilon0 F m d0) -
          epsSampler)
    (hagreement_budget :
      plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          (plowDimLemma10_2PointwiseExactLoss
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 hsmall B A +
            plowDimLemma10_2Epsilon0 F m d0) -
          2 * epsSampler)
    (hChebyshevBudget :
      (4 / plowDimLemma10_2PaperDeltaList K F m d0) *
          ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
            epsSampler ^ (2 : ℕ)) <
        epsSampler) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  classical
  let η : ℝ :=
    (1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
      epsSampler ^ (2 : ℕ)
  have hη_nonneg : 0 ≤ η := by
    dsimp [η]
    positivity
  exact
    plowDim_lemma10_2_pointwiseDeviationDegreeConsolidation_of_parameterBounds
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 hd0 hsmall B A epsSampler η
      hlevel_nonneg hagreement_budget hη_nonneg
      (by simpa [η] using hChebyshevBudget)
      (by
        dsimp
        intro P _hP
        have hmono :
            eventProb (fun view : ManifoldLDTView K F m =>
                lowDegreeAgreementProb B P + epsSampler ≤
                  spacePointLemma10_2ViewDensity
                    (K := K) (F := F) (m := m) B P view) ≤
              eventProb (fun view : ManifoldLDTView K F m =>
                epsSampler ≤
                  |spacePointLemma10_2ViewDensity
                      (K := K) (F := F) (m := m) B P view -
                    lowDegreeAgreementProb B P|) := by
          apply eventProb_mono
          intro view hview
          have hdiff :
              epsSampler ≤
                spacePointLemma10_2ViewDensity
                    (K := K) (F := F) (m := m) B P view -
                  lowDegreeAgreementProb B P := by
            linarith
          exact hdiff.trans (le_abs_self _)
        exact hmono.trans
          (sampledDensity_deviation_le_of_variance_bound
            (Ω := ManifoldLDTView K F m)
            (density := spacePointLemma10_2ViewDensity
              (K := K) (F := F) (m := m) B P)
            (globalDensity := lowDegreeAgreementProb B P)
            (ε := epsSampler)
            (κ := 1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ))
            hepsSampler_pos
            (spacePointLemma10_2ViewDensity_variance_le_inv_cardK_add_inv_cardF
              (K := K) (F := F) (m := m) B P)))

/--
Paper-parameter specialization of the pointwise Chebyshev form of Lemma 10.2.

The constants follow the paper's parameterization: `epsilon = 2^7 *
Delta_paper`, `deltaList = epsilon / 2`, and pointwise exact/pruning loss at
most `21/2 * epsilon`.  The slack uses the padded
`mrTheorem21DeltaLowerBound`, with the sandwich
`4 * paper ≤ padded ≤ 8 * paper`; the remaining input is the explicit sampler
union-bound budget from the Chebyshev formalization.
-/
theorem plowDim_lemma10_2_pointwiseChebyshevDegreeConsolidation_of_paperEpsilonHalf
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m) (hd0 : 0 < d0)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (htarget_pos :
      0 < plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A)
    (hChebyshevBudget :
      (4 / plowDimLemma10_2PaperDeltaList K F m d0) *
          ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
            (plowDimLemma10_2PaperEpsilon K F m d0 / 2) ^ (2 : ℕ)) <
        plowDimLemma10_2PaperEpsilon K F m d0 / 2) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  classical
  let δ : ℝ := mrTheorem21DeltaLowerBound K F m d0
  let δpaper : ℝ := mrTheorem21DeltaLowerBoundPaper K F m d0
  let eps : ℝ := plowDimLemma10_2PaperEpsilon K F m d0
  let target : ℝ :=
    plowDimLemma10_2TargetAgreement
      (K := K) (F := F) (m := m) (d0 := d0) B A
  let slack : ℝ :=
    (mrSubspacePointSoundnessConstant - 4) *
      mrTheorem21DeltaLowerBound K F m d0
  let loss : ℝ :=
    plowDimLemma10_2PointwiseExactLoss
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 hsmall B A +
      plowDimLemma10_2Epsilon0 F m d0
  have hδ_nonneg : 0 ≤ δ := by
    dsimp [δ]
    exact mrTheorem21DeltaLowerBound_nonneg K F m d0
  have heps_eq : eps = 128 * δpaper := by
    dsimp [eps, δpaper, plowDimLemma10_2PaperEpsilon]
  have hδ_le_eight_paper : δ ≤ 8 * δpaper := by
    dsimp [δ, δpaper]
    exact
      mrTheorem21DeltaLowerBound_le_eight_mul_mrTheorem21DeltaLowerBoundPaper
        (K := K) (F := F) (m := m) (d0 := d0)
  have hδ_ge_four_paper : 4 * δpaper ≤ δ := by
    dsimp [δ, δpaper]
    exact
      mrTheorem21DeltaLowerBound_ge_four_mul_mrTheorem21DeltaLowerBoundPaper
        (K := K) (F := F) (m := m) (d0 := d0)
  have hslack_eq : slack = 380 * δ := by
    dsimp [slack, δ]
    norm_num [mrSubspacePointSoundnessConstant, mrPlanePointSoundnessConstant]
  have hloss :
      loss ≤ (21 / 2) * eps := by
    dsimp [loss, eps]
    simpa [eps] using
      plowDimLemma10_2PointwiseExactLoss_add_epsilon0_le_twentyOneHalves_paperEpsilon
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 hd0 hsmall B A
  have hδpaper_pos : 0 < δpaper := by
    dsimp [δpaper]
    exact mrTheorem21DeltaLowerBoundPaper_pos (K := K) (F := F) (m := m) (d0 := d0) hm
  have heps_pos : 0 < eps := by
    dsimp [eps, plowDimLemma10_2PaperEpsilon, mrPlanePointSoundnessConstant]
    have := hδpaper_pos
    dsimp [δpaper] at this
    nlinarith
  have hSampler_pos : 0 < eps / 2 := by
    nlinarith
  -- Slack lower bound: `slack = 380δ ≥ 380*4*δpaper = 1520δpaper = 11.875 * eps`.
  have hslack_ge : (95 / 8 : ℝ) * eps ≤ slack := by
    rw [hslack_eq, heps_eq]
    nlinarith [hδ_ge_four_paper]
  have hlevel_nonneg :
      0 ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          loss -
          eps / 2 := by
    dsimp [target, slack] at htarget_pos hslack_ge
    nlinarith [htarget_pos.le, heps_pos, hslack_ge, hloss]
  have hagreement_budget :
      plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
        plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A +
          (mrSubspacePointSoundnessConstant - 4) *
            mrTheorem21DeltaLowerBound K F m d0 -
          loss -
          2 * (eps / 2) := by
    dsimp [target, slack] at hslack_ge
    nlinarith [heps_pos, hslack_ge, hloss]
  exact
    plowDim_lemma10_2_pointwiseChebyshevDegreeConsolidation_of_parameterBounds
      (K := K) (F := F) (m := m) (d0 := d0)
      H10_1 hm hm3 hd0 hsmall B A
      (eps / 2) hSampler_pos
      (by
        dsimp [loss, eps] at hlevel_nonneg ⊢
        simpa [eps] using hlevel_nonneg)
      (by
        dsimp [loss, eps] at hagreement_budget ⊢
        simpa [eps] using hagreement_budget)
      (by simpa [eps] using hChebyshevBudget)

/--
MR Lemma 10.2 from Lemma 10.1, following the paper's Section 6 argument
with the sampler arithmetic made explicit.

This is the pointwise version of the degree-consolidation step:
the high-degree list is the canonical paper list at threshold `epsilon / 4`,
the pointwise exact/pruning losses are bounded by `3 epsilon / 2`, the
top-homogeneous pruning collapses degree `≤ m*d0` to degree `≤ d0`, and the
remaining sampler hypothesis is exactly
`plowDimLemma10_2PaperChebyshevSamplerBudget`.
-/
theorem plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_paperSamplerBudget
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hSampler :
      plowDimLemma10_2PaperChebyshevSamplerBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  by_cases htarget :
      plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A ≤ 0
  · refine ⟨0, by simp, ?_⟩
    have hagree_nonneg :
        0 ≤ lowDegreeAgreementProb B (0 : MvPolynomial (Fin m) F) :=
      eventProb_nonneg _
    dsimp [plowDimLemma10_2TargetAgreement] at htarget
    linarith [htarget]
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  have hsmall : mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1 :=
    by
      have hprob :
          eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤ 1 :=
        eventProb_le_one _
      have htarget_pos :
          0 < plowDimLemma10_2TargetAgreement
            (K := K) (F := F) (m := m) (d0 := d0) B A :=
        lt_of_not_ge htarget
      dsimp [plowDimLemma10_2TargetAgreement] at htarget_pos
      linarith
  have htarget_pos :
      0 < plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A :=
    lt_of_not_ge htarget
  rcases H10_1 hm3 B A with ⟨P0, hP0deg, hP0decode⟩
  by_cases hP0_low : P0.totalDegree ≤ d0
  · refine ⟨P0, hP0_low, ?_⟩
    have hdelta_nonneg :
        0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
      exact mrTheorem21DeltaLowerBound_nonneg K F m d0
    linarith
  have hd0_pos : 0 < d0 := by
    by_contra hnot
    have hd0_zero : d0 = 0 := Nat.eq_zero_of_not_pos hnot
    have hlow : P0.totalDegree ≤ d0 := by
      simpa [hd0_zero] using hP0deg
    exact hP0_low hlow
  rcases
      plowDim_lemma10_2_pointwiseChebyshevDegreeConsolidation_of_paperEpsilonHalf
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 hd0_pos hsmall B A htarget_pos
        (by
          simpa [plowDimLemma10_2PaperChebyshevSamplerBudget] using hSampler) with
    ⟨P, hPdeg, hPagree⟩
  exact ⟨P, hPdeg, by simpa [plowDimLemma10_2TargetAgreement] using hPagree⟩

/--
MR Lemma 10.2 from Lemma 10.1 under the quartic field-size condition
`formalMR21QuarticFieldBudget`.

This is the theorem above with the Chebyshev sampler side condition derived
from `formalMR21QuarticFieldBudget`; the Lemma 10.1 decoder remains a hypothesis.
-/
theorem plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_formalMR21QuarticFieldBudget
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (hfield : formalMR21QuarticFieldBudget K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm3
  exact
    plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_paperSamplerBudget
      (K := K) (F := F) (m := m) (d0 := d0) H10_1 hm3 B A
      (plowDimLemma10_2PaperChebyshevSamplerBudget_of_formalMR21QuarticFieldBudget
        (K := K) (F := F) (m := m) (d0 := d0) hm hfield)

section GeometricLemma9Assembly

/-- The list, selection, and restriction data, with the going-up proof indexed by the
restriction actually used in the induction step. -/
structure Lemma9GeometricStepData
    (Section6 DegreeCollapse Selection Restriction : Sort*)
    (GoingUp : Restriction → Prop) where
  section6 : Section6
  degreeCollapse : DegreeCollapse
  selection : Selection
  restriction : Restriction
  goingUp : GoingUp restriction

/--
Geometric fixed-core data for one MR Lemma 9.1 induction step.

This bundles the named paper ingredients: Section 6 list
production, Lemma 6.5 degree collapse, Lemma 6.3 pointwise selection,
hyperplane-restriction self-similarity, and Section 8 going-up data.
-/
abbrev PlowDimLemma9FixedCoreGeometricStepData
    (View Point : Type*) [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :=
  let surface := plowDimLemma9FixedCorePatchedSurface
    (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
  Lemma9GeometricStepData
    (Claim1 K F surface d0 →
      MRLemma9Section6ListProductionData K F (PlowDimPlanePointSample K F (k + 1)) surface d0)
    (DegreeCollapse K F surface d0)
    (MRLemma9PointwiseSelectionData K F View Point surface d0)
    (PlowDimFixedCoreHyperplaneRestrictionGeometry (K := K) (F := F) (d0 := d0) hk B A c)
    (fun restriction => GoingUpFor (k := k) K F surface d0
      (PlowDimFixedCoreHyperplaneRestrictionGeometry.toHyperplaneRestrictions
        (K := K) (F := F) (d0 := d0) restriction))

/--
Uniform fixed-core geometric step data in dimension `k + 1`: a
`PlowDimLemma9FixedCoreGeometricStepData` for every point oracle, SpacePoint oracle and core.

This is the data that the MR/Raz--Safra geometry has to supply.  Given this family,
the SpacePoint and Figure 8 decoding theorems below follow under the quartic field budget.
-/
structure PlowDimLemma9FixedCoreGeometricStepFamily
    (View Point : Type*) [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k) where
  data :
    ∀ (B : ManifoldAmbient F (k + 1) → F)
      (A : DeterministicSpacePointOracle K F (k + 1) d0)
      (c : PlanePointFixedCore F),
      PlowDimLemma9FixedCoreGeometricStepData
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk B A c

/--
MR Lemma 9.1 plane-point decoding from named fixed-core geometric data.

The proof first assembles `FlatGeometry` from the fixed-core geometric data, then
applies the Claim 2 consequence
`plowDim_lemma9_1_planePoint_highDegree_decoding_positive_of_flatGeometry`.  The
nonpositive-residual case is finite bookkeeping.
-/
theorem plowDim_lemma9_1_planePoint_highDegree_decoding_of_geometricStepData
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (data :
      PlowDimLemma9FixedCoreGeometricStepData
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk B A c) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ (k + 1) * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F (k + 1) d0) ≤
            lowDegreeAgreementProb B P := by
  by_cases hweak :
      eventProb (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) sample) ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F (k + 1) d0
  · exact
      exists_decoder_of_eventProb_le_error
        (F := F) (m := k + 1) B
        (fun sample : PlowDimPlanePointSample K F (k + 1) =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) sample)
        (D := (k + 1) * d0) hweak
  · have hm3 : 3 ≤ k + 1 := Nat.succ_le_succ hk
    exact
      plowDim_lemma9_1_planePoint_highDegree_decoding_positive_of_flatGeometry
        (K := K) (F := F) (m := k + 1) (d0 := d0) hm3 B A c
        (fixedCorePatched_stepFlatGeometry_of_geometricContractsForRestriction
          (K := K) (F := F) (View := View) (Point := Point)
          (k := k) (d0 := d0) hk B A c
          data.section6 data.degreeCollapse data.selection data.restriction data.goingUp)
        (lt_of_not_ge hweak)

/--
MR Lemma 10.1 high-degree SpacePoint decoding assembled from named
fixed-core geometric data for every chosen core.
-/
theorem plowDim_lemma10_1_spacePointNonzero_highDegree_decoding_of_geometricStepData
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (data : ∀ c : PlanePointFixedCore F,
      PlowDimLemma9FixedCoreGeometricStepData
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk B A c) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ (k + 1) * d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F (k + 1) =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := k + 1) B A R) -
          (mrPlanePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F (k + 1) d0) ≤
            lowDegreeAgreementProb B P := by
  rcases
      exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A with
    ⟨c, hc⟩
  rcases
      plowDim_lemma9_1_planePoint_highDegree_decoding_of_geometricStepData
        (K := K) (F := F) (d0 := d0) hk B A c (data c) with
    ⟨P, hPdeg, hPdecode⟩
  exact ⟨P, hPdeg, by linarith⟩

/--
The Lemma 10.1 decoder `PlowDimLemma10_1SpacePointDecoder` from named fixed-core geometric
data.  This is the hypothesis of the Lemma 10.2 theorem under the quartic field budget below.
-/
theorem plowDim_lemma10_1_spacePointNonzero_highDegree_decoder_of_geometricStepData
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (data : ∀ (B : ManifoldAmbient F (k + 1) → F)
        (A : DeterministicSpacePointOracle K F (k + 1) d0)
        (c : PlanePointFixedCore F),
      PlowDimLemma9FixedCoreGeometricStepData
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk B A c) :
    PlowDimLemma10_1SpacePointDecoder K F (k + 1) d0 := by
  intro _ B A
  exact
    plowDim_lemma10_1_spacePointNonzero_highDegree_decoding_of_geometricStepData
      (K := K) (F := F) (d0 := d0) hk B A (fun c => data B A c)

/--
The Lemma 10.1 decoder `PlowDimLemma10_1SpacePointDecoder` from a uniform geometric-step family.
-/
theorem PlowDimLemma9FixedCoreGeometricStepFamily.toLemma10_1Decoder
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (family :
      PlowDimLemma9FixedCoreGeometricStepFamily
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk) :
    PlowDimLemma10_1SpacePointDecoder K F (k + 1) d0 :=
  plowDim_lemma10_1_spacePointNonzero_highDegree_decoder_of_geometricStepData
    (K := K) (F := F) (d0 := d0) hk family.data

/--
Deterministic SpacePoint decoding under the quartic field budget, from named Lemma 9.1/Lemma
10.1 geometric data.

Explicit Lemma 9.1
geometry gives Lemma 10.1, and the quartic field budget supplies
the Lemma 10.2 sampler side condition.
-/
theorem deterministicSpacePointNonzero_decoding_of_formalMR21QuarticFieldBudget_of_geometricStepData
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (data : ∀ (B : ManifoldAmbient F (k + 1) → F)
        (A : DeterministicSpacePointOracle K F (k + 1) d0)
        (c : PlanePointFixedCore F),
      PlowDimLemma9FixedCoreGeometricStepData
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk B A c)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (hfield : formalMR21QuarticFieldBudget K F (k + 1) d0) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F (k + 1) =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := k + 1) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F (k + 1) d0) ≤
            lowDegreeAgreementProb B P := by
  have hm3 : 3 ≤ k + 1 := Nat.succ_le_succ hk
  exact
    plowDim_lemma10_2_degreeConsolidation_of_lemma10_1_of_formalMR21QuarticFieldBudget
      (K := K) (F := F) (m := k + 1) (d0 := d0)
      (plowDim_lemma10_1_spacePointNonzero_highDegree_decoder_of_geometricStepData
        (K := K) (F := F) (d0 := d0) hk data)
      hm3 B A hfield

/--
Deterministic SpacePoint decoding under the quartic field budget, from a uniform geometric-step
family.
-/
theorem PlowDimLemma9FixedCoreGeometricStepFamily.deterministicSpacePointNonzero_decoding
    {View Point : Type*} [Fintype View] [Nonempty View]
    [Fintype Point] [Nonempty Point]
    {k : ℕ} (hk : 2 ≤ k)
    (family :
      PlowDimLemma9FixedCoreGeometricStepFamily
        (K := K) (F := F) (d0 := d0) View Point (k := k) hk)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (hfield : formalMR21QuarticFieldBudget K F (k + 1) d0) :
    ∃ P : MvPolynomial (Fin (k + 1)) F,
      P.totalDegree ≤ d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F (k + 1) =>
            deterministicSpacePointNonzeroAccepts
              (K := K) (F := F) (m := k + 1) B A R) -
          (mrSubspacePointSoundnessConstant *
            mrTheorem21DeltaLowerBound K F (k + 1) d0) ≤
            lowDegreeAgreementProb B P :=
  deterministicSpacePointNonzero_decoding_of_formalMR21QuarticFieldBudget_of_geometricStepData
    (K := K) (F := F) (d0 := d0) hk family.data B A hfield

end GeometricLemma9Assembly

/--
The remaining local-explanation and parameter-choice data for MR Lemma
10.2 after the canonical high-degree list has been produced.

This is the paper's nontrivial Section 6/list-production content:
most level-consistent SpacePoint views are explained by the canonical
degree-`≤ m*d0` list, the inconsistent views have small mass, and the chosen
radius/list parameters leave enough positive sampler mass.
-/
structure PlowDimLemma10_2CanonicalExplanationData
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) where
  δPrune : ℝ
  β : ℝ
  level : ℝ
  rad : ℝ
  γ : ℝ
  rad_pos : 0 < rad
  full :
    1 - δPrune ≤
      eventProb (fun view : ManifoldLDTView K F m =>
        ¬ spacePointLemma10_2LevelConsistent
            (K := K) (F := F) (m := m) (d0 := d0) B A level view ∨
          ListSoundness.goodIndexedEvent
            (canonicalHighDegreeSpacePointPaperHeavyList
              (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
            (spacePointLemma10_2ThresholdExplains
              (K := K) (F := F) (m := m) (d0 := d0) B A level)
            view)
  inconsistent :
    eventProb (fun view : ManifoldLDTView K F m =>
      ¬ spacePointLemma10_2LevelConsistent
          (K := K) (F := F) (m := m) (d0 := d0) B A level view) ≤ β
  gamma_le :
    γ ≤ 1 - δPrune - plowDimLemma10_2Epsilon0 F m d0 - β
  rad_le :
    rad ≤ level - plowDimLemma10_2TargetAgreement
      (K := K) (F := F) (m := m) (d0 := d0) B A
  sampler_budget :
    (4 / plowDimLemma10_2PaperDeltaList K F m d0) *
        ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
          rad ^ (2 : ℕ)) <
      γ

/--
Build the Lemma 10.2 canonical explanation record once the paper's numeric
parameters have been selected.  The nontrivial field is `full`: it follows
from the proved local outside-list lower bound, the canonical Lemma 10.1
outside-list certificate, and the radius/`δPrune` budget.
-/
def plowDim_lemma10_2_canonicalExplanationData_of_parameterBounds
    (H10_1 : PlowDimLemma10_1SpacePointDecoder K F m d0)
    (hm : 0 < m) (hm3 : 3 ≤ m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (δPrune β level rad γ : ℝ)
    (hrad_pos : 0 < rad)
    (hrad_collision :
      rad ≤ level -
        (((canonicalHighDegreeSpacePointPaperHeavyList
          (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates.card : ℕ) : ℝ) *
          plowDimLemma10_2DegreeSpottingThreshold F m d0)
    (hδPrune :
      ((canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
        (K := K) (F := F) (m := m) (d0 := d0)
        H10_1 hm hm3 B A hsmall).listError +
          1 / (Fintype.card F : ℝ)) / rad ≤ δPrune)
    (hinconsistent :
      eventProb (fun view : ManifoldLDTView K F m =>
        ¬ spacePointLemma10_2LevelConsistent
            (K := K) (F := F) (m := m) (d0 := d0) B A level view) ≤ β)
    (hgamma :
      γ ≤ 1 - δPrune - plowDimLemma10_2Epsilon0 F m d0 - β)
    (hrad_target :
      rad ≤ level - plowDimLemma10_2TargetAgreement
        (K := K) (F := F) (m := m) (d0 := d0) B A)
    (hsampler_budget :
      (4 / plowDimLemma10_2PaperDeltaList K F m d0) *
          ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
            rad ^ (2 : ℕ)) <
        γ) :
    PlowDimLemma10_2CanonicalExplanationData
      (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B A where
  δPrune := δPrune
  β := β
  level := level
  rad := rad
  γ := γ
  rad_pos := hrad_pos
  full := by
    let H :=
      canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall
    let Bad : ManifoldLDTView K F m → Prop := fun view =>
      spacePointLemma10_2LevelConsistent
          (K := K) (F := F) (m := m) (d0 := d0) B A level view ∧
        ¬ ListSoundness.goodIndexedEvent H.candidates
          (spacePointLemma10_2ThresholdExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A level)
          view
    let GoodEvent : ManifoldLDTView K F m → Prop := fun view =>
      ¬ spacePointLemma10_2LevelConsistent
          (K := K) (F := F) (m := m) (d0 := d0) B A level view ∨
        ListSoundness.goodIndexedEvent H.candidates
          (spacePointLemma10_2ThresholdExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A level)
          view
    have hmul :
        eventProb Bad * rad ≤
          (canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
            (K := K) (F := F) (m := m) (d0 := d0)
            H10_1 hm hm3 B A hsmall).listError +
            1 / (Fintype.card F : ℝ) := by
      dsimp [Bad, H]
      simpa [H] using
        eventProb_levelConsistent_notExplained_canonical_mul_rad_le_paperListError_add_inv_card
          (K := K) (F := F) (m := m) (d0 := d0)
          H10_1 hm hm3 hsmall B A level rad hrad_collision
    have hbad_le :
        eventProb Bad ≤ δPrune := by
      have hbad_div :
          eventProb Bad ≤
            ((canonicalHighDegreeSpacePointPaperListDecoderCertificate_of_lemma10_1
              (K := K) (F := F) (m := m) (d0 := d0)
              H10_1 hm hm3 B A hsmall).listError +
              1 / (Fintype.card F : ℝ)) / rad := by
        rw [le_div_iff₀ hrad_pos]
        exact hmul
      exact hbad_div.trans hδPrune
    have hgood_eq : eventProb GoodEvent = 1 - eventProb Bad := by
      have hnot :
          (fun view : ManifoldLDTView K F m => ¬ Bad view) = GoodEvent := by
        funext view
        by_cases hlevel :
            spacePointLemma10_2LevelConsistent
              (K := K) (F := F) (m := m) (d0 := d0) B A level view
        · by_cases hgood :
              ListSoundness.goodIndexedEvent H.candidates
                (spacePointLemma10_2ThresholdExplains
                  (K := K) (F := F) (m := m) (d0 := d0) B A level)
                view <;>
            simp [Bad, GoodEvent, hlevel, hgood]
        · simp [Bad, GoodEvent, hlevel]
      rw [← hnot]
      exact eventProb_not_eq_one_sub Bad
    change 1 - δPrune ≤ eventProb GoodEvent
    rw [hgood_eq]
    linarith
  inconsistent := hinconsistent
  gamma_le := hgamma
  rad_le := hrad_target
  sampler_budget := hsampler_budget

/--
Construct the `PlowDimLemma10_2ListPruningData` record from the precise
canonical-list local-explanation theorem.  All fields here are finite
bookkeeping: degree bounds from the canonical high-degree list, local degree
from exact view explanation, pruning/cardinality budgets from the paper
parameter lemmas above, and density lower bounds from local consistency.
-/
def plowDim_lemma10_2_listPruningData_of_canonicalExplanationData
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (hd0 : 0 < d0)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (data : PlowDimLemma10_2CanonicalExplanationData
      (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B A) :
    PlowDimLemma10_2ListPruningData B A where
  Good :=
    (canonicalHighDegreeSpacePointPaperHeavyList
      (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).candidates
  Consistent :=
    spacePointLemma10_2LevelConsistent
      (K := K) (F := F) (m := m) (d0 := d0) B A data.level
  Explains :=
    spacePointLemma10_2ThresholdExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A data.level
  density := spacePointLemma10_2ViewDensity (K := K) (F := F) (m := m) B
  δPrune := data.δPrune
  εPrune := plowDimLemma10_2Epsilon0 F m d0
  β := data.β
  level := data.level
  rad := data.rad
  γ := data.γ
  δList := plowDimLemma10_2PaperDeltaList K F m d0
  degree_bound := by
    intro P hP
    exact
      (canonicalHighDegreeSpacePointPaperHeavyList
        (K := K) (F := F) (m := m) (d0 := d0) B hm hsmall).degree_mem P hP
  explains_low := by
    intro P _hP view hExplains
    exact
      spacePointRestrictionDegreeLE_of_spacePointLemma10_2ThresholdExplains
        (K := K) (F := F) (m := m) (d0 := d0)
        B A data.level P view hExplains
  pruneBudget := by
    simpa [plowDimLemma10_2DegreeSpottingThreshold] using
      canonicalHighDegreeSpacePointPaperHeavyList_pruneBudget_le_epsilon0
        (K := K) (F := F) (m := m) (d0 := d0) hm hd0 hsmall B
  full := data.full
  inconsistent := data.inconsistent
  gamma_le := data.gamma_le
  explains_level := by
    intro P view _hP hExplains
    exact
      level_le_spacePointLemma10_2ViewDensity_of_thresholdExplains
        (K := K) (F := F) (m := m) (d0 := d0)
        B A data.level P view hExplains
  density_eq := by
    intro P view _hP
    rfl
  rad_pos := data.rad_pos
  rad_le := data.rad_le
  card_bound := by
    simpa [plowDimLemma10_2DegreeSpottingThreshold] using
      canonicalHighDegreeSpacePointPaperUsefulSublist_card_le_four_div_paperDeltaList
        (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B
        (spacePointLemma10_2ThresholdExplains
          (K := K) (F := F) (m := m) (d0 := d0) B A data.level)
  sampler_budget := data.sampler_budget

/--
Full high-degree-list data for MR Lemma 10.2 from the canonical
explanation theorem.

This assembles the two phases of the paper's proof: canonical
high-degree list production/pruning from Lemma 10.1 and the Section 6 local
explanation theorem, followed by the Corollary 5.8/Chebyshev sampler variance
phase from `plowDim_lemma10_2_samplerData`.
-/
theorem plowDim_lemma10_2_highDegreeListData_of_canonicalExplanationData
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (hd0 : 0 < d0)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (data : PlowDimLemma10_2CanonicalExplanationData
      (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B A) :
    Nonempty (PlowDimLemma10_2HighDegreeListData B A) := by
  let phase :=
    plowDim_lemma10_2_listPruningData_of_canonicalExplanationData
      (K := K) (F := F) (m := m) (d0 := d0)
      hm hsmall hd0 B A data
  rcases plowDim_lemma10_2_samplerData
      (K := K) (F := F) (m := m) (d0 := d0) B A phase with
    ⟨sampler⟩
  exact ⟨PlowDimLemma10_2HighDegreeListData.ofPhases phase sampler⟩

/--
Low-degree Lemma 10.2 decoder from the canonical explanation theorem.

Given the canonical explanation data, the finite pruning, sampler, and
top-homogeneous degree-collapse arguments produce a global degree-`<= d0`
polynomial with the target agreement.
-/
theorem plowDim_lemma10_2_lowDegreeDecoder_of_canonicalExplanationData
    (hm : 0 < m)
    (hsmall :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 < 1)
    (hd0 : 0 < d0)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (data : PlowDimLemma10_2CanonicalExplanationData
      (K := K) (F := F) (m := m) (d0 := d0) hm hsmall B A) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  rcases
      plowDim_lemma10_2_highDegreeListData_of_canonicalExplanationData
        (K := K) (F := F) (m := m) (d0 := d0)
        hm hsmall hd0 B A data with
    ⟨fullData⟩
  exact fullData.exists_lowDegree_decoder

end

end
end PCP.MRLowDegree
