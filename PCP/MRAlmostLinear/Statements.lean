import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import PCP.Verifier.AsymptoticScale
import Probability.Events.FiniteField
import Probability.Events.Basic
import PCP.Verifier.ThreeSAT
import PCP.MRLowDegree.FourthRoot
import PCP.MRAlmostLinear.Algorithms
import PCP.MRAlmostLinear.Curve.Balancing
import PCP.MRAlmostLinear.Reader.LargeAnswer
import PCP.MRAlmostLinear.PowerSubstitution
import PCP.MRAlmostLinear.Reader.Soundness
import PCP.MRAlmostLinear.PointCertificate
import PCP.MRAlmostLinear.SharpHeavyListBound
import PCP.MRLowDegree.Section9.Lemma9
import PCP.Verifier.Query
import Probability.Average.Product

/-!
# Lemmas of the Moshkovitz–Raz almost-linear PCP for the concrete testers and readers

This file states the lemmas of Moshkovitz–Raz (MR), *Sub-constant error probabilistically
checkable proof of almost-linear size* ("the paper" below), for the concrete testers and
readers of `PCP.MRAlmostLinear.Algorithms`: Lemma 3.5 (large-answer tester), Lemma 4.3
(large-answer reader), Lemma 5.3 (small-dimension reader), Lemma 6.2 (final tester),
Lemma 7.1 (balancing curves) and Lemma 7.3 (balanced curve reader), together with the
parameter arithmetic they need and direct applications of the finite proof kernels in the
neighbouring modules.  The decoding step uses the low-degree test of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size* ("the low-degree-test paper"),
formalized in `PCP.MRLowDegree`.

Theorem 2 itself is not stated; see the note at the end of the file.
-/

namespace PCP.MRAlmostLinear
open PCP.MRLowDegree
section
open DHK DHK.ReedMuller

open scoped BigOperators
open Probability

noncomputable section

/-- The sublinear logarithmic scale `(log n)^(1 - α)` from Theorem 2. -/
def theorem2Scale (α : ℝ) (n : ℕ) : ℝ :=
  PCP.logPowerScale (1 - α) n

/-- The stretched-exponential exponent `(log n)^α` from Theorem 2. -/
def theorem2ErrorScale (α : ℝ) (n : ℕ) : ℝ :=
  PCP.logPowerScale α n

/--
The quantitative semantic envelope of Theorem 2 of the paper.

The verifier family is explicitly seven-query and checks satisfiability of
sized 3SAT instances.  The quantitative fields encode the theorem's
`log n + O((log n)^(1-α))`, `n * 2^O((log n)^(1-α))`,
`O((log n)^(1-α))`, and `2^-Ω((log n)^α)` bounds.

**Warning:** this structure records only *extensional* behaviour and asymptotic
size inequalities. It does **not** require `verifier n` to arise from an actual
polynomial-time construction, nor does it require `verifier n` to be the
Section 8 low-degree-reader construction specifically. Consequently
`Nonempty Theorem2VerifierFamily` is by itself **not** a formalization of the
paper theorem: it is inhabited by a trivial verifier whose
`acceptLocal`/`validProof` directly decide satisfiability (single-cell proof
type, all seven queries pointing at the same dummy cell). See the note at the end of
the file.
-/
structure Theorem2VerifierFamily where
  α : ℝ
  α_pos : 0 < α
  α_lt_one : α < 1
  proofSize : ℕ → ℕ
  randomBits : ℕ → ℕ
  answerBits : ℕ → ℕ
  error : ℕ → ℝ
  Rand : ℕ → Type*
  randFintype : ∀ n : ℕ, Fintype (Rand n)
  verifier :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
        (proofSize n) (answerBits n) 7 (Rand n) (randFintype n)
  proofSize_pos : ∀ n : ℕ, 0 < proofSize n
  randomBits_card_bound : ∀ n : ℕ, Fintype.card (Rand n) ≤ 2 ^ randomBits n
  error_nonneg : ∀ n : ℕ, 0 ≤ error n
  error_lt_one : ∀ n : ℕ, 2 ≤ n → error n < 1
  validProof_iff_satisfiable :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
      @PCP.QueryPCPVerifier.HasValidProof (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) 7 (randFintype n) (verifier n) φ ↔
        PCP.sizedThreeSATSatisfiable φ
  completeness :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier.CompletenessOne (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) 7 (randFintype n) (verifier n)
  soundness :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier.Soundness (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) 7 (randFintype n) (verifier n) (error n)
  randomBits_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        (randomBits n : ℝ) ≤ PCP.logInputSize n + C * theorem2Scale α n
  proofSize_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        (proofSize n : ℝ) ≤
          (n : ℝ) * Real.rpow 2 (C * theorem2Scale α n)
  answerBits_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        (answerBits n : ℝ) ≤ C * theorem2Scale α n
  error_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 2 ≤ n →
        error n ≤ Real.rpow 2 (-(c * theorem2ErrorScale α n))

/-- The tester error term of Lemma 3.5 of the paper,
`ε_{m,d} = 2^7 · m · ((1/|K|)^(1/8) + (m d / |F|)^(1/4))`. -/
def largeAnswerTesterError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d : ℕ) : ℝ :=
  2 ^ (7 : ℕ) * (m : ℝ) *
    (Real.sqrt (Real.sqrt (Real.sqrt ((1 : ℝ) / (Fintype.card K : ℝ)))) +
      Real.sqrt (Real.sqrt (((m * d : ℕ) : ℝ) / (Fintype.card F : ℝ))))

/-- The final-tester error term of Lemma 6.2 of the paper,
`8 √ε_{m, 3 d* d} + 5 ε_{3 d*, 3 d*}`, with `ε` the tester error `largeAnswerTesterError`. -/
def finalTesterError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d dStar : ℕ) : ℝ :=
  8 * Real.sqrt (largeAnswerTesterError K m (3 * dStar * d)) +
    5 * largeAnswerTesterError K (3 * dStar) (3 * dStar)

/-- The paper's `d* = ceil(log(d+1))`, using base-two natural ceiling log. -/
def degreeStar (d : ℕ) : ℕ :=
  ppcptoDegreeStar d

/-- The Section 5 hypothesis `d ≥ 4` gives the paper's `d* ≥ 3`. -/
theorem three_le_degreeStar_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    3 ≤ degreeStar d := by
  have hlt : 2 < degreeStar d := by
    exact (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)
      (x := d + 1) (y := 2)).mpr (by omega)
  omega

/-- The powered ambient dimension `m d*` satisfies the large-answer reader's `m ≥ 3`. -/
theorem three_le_mul_degreeStar_of_pos_of_four_le {m d : ℕ}
    (hm : 1 ≤ m) (hd : 4 ≤ d) :
    3 ≤ m * degreeStar d := by
  have hdStar : 3 ≤ degreeStar d := three_le_degreeStar_of_four_le hd
  nlinarith [hm, hdStar]

/-- Lemma 5.3's degree bound `m d* d` for the small-dimension reader list. -/
def smallDimensionReaderDegree (m d : ℕ) : ℕ :=
  m * degreeStar d * d

/-- Lemma 5.3's threshold `2 sqrt(m d* / |F|)`. -/
def smallDimensionReaderThreshold (F : Type*) [Fintype F] (m d : ℕ) : ℝ :=
  2 * Real.sqrt (((m * degreeStar d : ℕ) : ℝ) / (Fintype.card F : ℝ))

/-- Lemma 5.3's additive reader error after the leading `δ`:
`4 ε_{m d*, m d*} + 2 k √(m d* / |F|)`. -/
def smallDimensionReaderError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d k : ℕ) : ℝ :=
  4 * largeAnswerTesterError K (m * degreeStar d) (m * degreeStar d) +
    (k : ℝ) * 2 *
      Real.sqrt (((m * degreeStar d : ℕ) : ℝ) / (Fintype.card F : ℝ))

/-- Lemma 4.3's additive reader error after the leading `δ`:
`4 ε_{m,d} + 2 k √(d / |F|)`. -/
def largeAnswerReaderError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d k : ℕ) : ℝ :=
  4 * largeAnswerTesterError K m d +
    (k : ℝ) * 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ))

/-- The displayed large-answer tester error is nonnegative. -/
theorem largeAnswerTesterError_nonneg
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d : ℕ) :
    0 ≤ largeAnswerTesterError K m d := by
  unfold largeAnswerTesterError
  positivity

/-- The displayed final-tester error is nonnegative. -/
theorem finalTesterError_nonneg
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d dStar : ℕ) :
    0 ≤ finalTesterError K m d dStar := by
  unfold finalTesterError
  have hmain : 0 ≤ largeAnswerTesterError K m (3 * dStar * d) :=
    largeAnswerTesterError_nonneg K m (3 * dStar * d)
  have hsmall : 0 ≤ largeAnswerTesterError K (3 * dStar) (3 * dStar) :=
    largeAnswerTesterError_nonneg K (3 * dStar) (3 * dStar)
  have hsqrt : 0 ≤ Real.sqrt (largeAnswerTesterError K m (3 * dStar * d)) :=
    Real.sqrt_nonneg _
  nlinarith

/-- Squaring the Section 6 hypothesis `3 sqrt ε ≤ δ` gives `ε ≤ δ² / 9`. -/
theorem error_le_delta_sq_div_nine_of_three_sqrt_le
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 3 * Real.sqrt ε ≤ δ) :
    ε ≤ δ ^ (2 : ℕ) / 9 := by
  have hs_nonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hleft_nonneg : 0 ≤ 3 * Real.sqrt ε := by positivity
  have hδ_nonneg : 0 ≤ δ := hleft_nonneg.trans hδ
  have hsq :
      (3 * Real.sqrt ε) * (3 * Real.sqrt ε) ≤ δ * δ :=
    mul_le_mul hδ hδ hleft_nonneg hδ_nonneg
  have hsq_sqrt : (Real.sqrt ε) ^ (2 : ℕ) = ε := Real.sq_sqrt hε
  nlinarith

/-- The displayed large-answer reader additive error is nonnegative. -/
theorem largeAnswerReaderError_nonneg
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d k : ℕ) :
    0 ≤ largeAnswerReaderError K m d k := by
  unfold largeAnswerReaderError
  have htester : 0 ≤ largeAnswerTesterError K m d :=
    largeAnswerTesterError_nonneg K m d
  have hcurve :
      0 ≤ (k : ℝ) * 2 *
        Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) := by
    positivity
  nlinarith

/--
In the nontrivial case `d / |F| ≤ 1`, the tester error
absorbs the auxiliary `(d+1)/|F|` term appearing in Lemma 3.5.
-/
theorem largeAnswerTesterError_absorbs_degree_tail_of_ratio_le_one
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hratio : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1) :
    (((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      largeAnswerTesterError K m d := by
  classical
  let N : ℝ := Fintype.card F
  let x : ℝ := (d : ℝ) / N
  have hN_pos : 0 < N := by
    simp [N, Nat.cast_pos, Fintype.card_pos]
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hx_nonneg : 0 ≤ x := by
    exact div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hx_le_one : x ≤ 1 := by
    simpa [x, N] using hratio
  have htail_le_two_x :
      (((d + 1 : ℕ) : ℝ) / N) ≤ 2 * x := by
    have hd_real : (1 : ℝ) ≤ d := by
      exact_mod_cast hd
    simp only [x, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]
    nlinarith
  let y : ℝ := (((m * d : ℕ) : ℝ) / N)
  have hy_eq : y = (m : ℝ) * x := by
    simp [y, x, N, Nat.cast_mul, mul_div_assoc]
  have hm_real : (1 : ℝ) ≤ m := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ (3 : ℕ)) hm)
  have hx_le_y : x ≤ y := by
    rw [hy_eq]
    nlinarith [hx_nonneg, hm_real]
  have hx_le_fourth_x : x ≤ PCP.MRLowDegree.mrFourthRoot x := by
    have hx_le_sqrt : x ≤ Real.sqrt x := by
      rw [Real.le_sqrt hx_nonneg hx_nonneg]
      nlinarith [hx_nonneg, hx_le_one]
    exact hx_le_sqrt.trans
      (PCP.MRLowDegree.sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one)
  have hx_le_fourth_y : x ≤ PCP.MRLowDegree.mrFourthRoot y :=
    hx_le_fourth_x.trans (PCP.MRLowDegree.mrFourthRoot_le hx_le_y)
  have hfirst_nonneg :
      0 ≤ Real.sqrt (Real.sqrt (Real.sqrt ((1 : ℝ) / (Fintype.card K : ℝ)))) := by
    positivity
  have hsecond_nonneg : 0 ≤ PCP.MRLowDegree.mrFourthRoot y :=
    PCP.MRLowDegree.mrFourthRoot_nonneg
  have hscale : 2 ≤ (2 ^ (7 : ℕ) : ℝ) * (m : ℝ) := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    norm_num
    nlinarith
  calc
    (((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ))
        = (((d + 1 : ℕ) : ℝ) / N) := by simp [N]
    _ ≤ 2 * x := htail_le_two_x
    _ ≤ (2 ^ (7 : ℕ) : ℝ) * (m : ℝ) * PCP.MRLowDegree.mrFourthRoot y := by
          nlinarith [hx_nonneg, hx_le_fourth_y, hsecond_nonneg, hscale]
    _ ≤ largeAnswerTesterError K m d := by
          unfold largeAnswerTesterError
          simp only [PCP.MRLowDegree.mrFourthRoot, y, N]
          nlinarith [hfirst_nonneg]

/--
In the nontrivial field-size case `d / |F| ≤ 1`, the displayed tester error dominates the
basic Plotkin/list-decoding threshold `2 sqrt(d / |F|)`.
-/
theorem largeAnswerTester_threshold_le_error_of_ratio_le_one
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {m d : ℕ} (hm : 1 ≤ m)
    (hratio : (d : ℝ) / (Fintype.card F : ℝ) ≤ 1) :
    2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤
      largeAnswerTesterError K m d := by
  classical
  let N : ℝ := Fintype.card F
  let x : ℝ := (d : ℝ) / N
  let y : ℝ := (((m * d : ℕ) : ℝ) / N)
  have hN_pos : 0 < N := by
    simp [N, Nat.cast_pos, Fintype.card_pos]
  have hx_nonneg : 0 ≤ x := by
    exact div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hx_le_one : x ≤ 1 := by
    simpa [x, N] using hratio
  have hy_eq : y = (m : ℝ) * x := by
    simp [y, x, N, Nat.cast_mul, mul_div_assoc]
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx_le_y : x ≤ y := by
    rw [hy_eq]
    nlinarith [hx_nonneg, hm_real]
  have hsqrt_le_fourth_x :
      Real.sqrt x ≤ PCP.MRLowDegree.mrFourthRoot x :=
    PCP.MRLowDegree.sqrt_le_mrFourthRoot_of_le_one hx_nonneg hx_le_one
  have hsqrt_le_fourth_y :
      Real.sqrt x ≤ PCP.MRLowDegree.mrFourthRoot y :=
    hsqrt_le_fourth_x.trans (PCP.MRLowDegree.mrFourthRoot_le hx_le_y)
  have hfirst_nonneg :
      0 ≤ Real.sqrt (Real.sqrt (Real.sqrt ((1 : ℝ) / (Fintype.card K : ℝ)))) := by
    positivity
  have hsecond_nonneg : 0 ≤ PCP.MRLowDegree.mrFourthRoot y :=
    PCP.MRLowDegree.mrFourthRoot_nonneg
  have hscale : 2 ≤ (2 ^ (7 : ℕ) : ℝ) * (m : ℝ) := by
    norm_num
    nlinarith
  calc
    2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ))
        = 2 * Real.sqrt x := by simp [x, N]
    _ ≤ (2 ^ (7 : ℕ) : ℝ) * (m : ℝ) * PCP.MRLowDegree.mrFourthRoot y := by
          nlinarith [Real.sqrt_nonneg x, hsqrt_le_fourth_y, hsecond_nonneg, hscale]
    _ ≤ largeAnswerTesterError K m d := by
          unfold largeAnswerTesterError
          simp only [PCP.MRLowDegree.mrFourthRoot, y, N]
          nlinarith [hfirst_nonneg]

/--
If the displayed tester error is below one, then the degree/cardinality ratio
is in the small-field case `d / |F| ≤ 1`.
-/
theorem largeAnswerTester_ratio_le_one_of_error_lt_one
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {m d : ℕ} (hm : 1 ≤ m)
    (herror : largeAnswerTesterError K m d < 1) :
    (d : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
  classical
  let N : ℝ := Fintype.card F
  let x : ℝ := (d : ℝ) / N
  let y : ℝ := (((m * d : ℕ) : ℝ) / N)
  by_contra hratio
  have hx_gt_one : 1 < x := lt_of_not_ge (by simpa [x, N] using hratio)
  have hy_eq : y = (m : ℝ) * x := by
    simp [y, x, N, Nat.cast_mul, mul_div_assoc]
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy_ge_one : 1 ≤ y := by
    rw [hy_eq]
    nlinarith
  have hfourth_ge_one : 1 ≤ PCP.MRLowDegree.mrFourthRoot y := by
    have hmono : PCP.MRLowDegree.mrFourthRoot 1 ≤ PCP.MRLowDegree.mrFourthRoot y :=
      PCP.MRLowDegree.mrFourthRoot_le hy_ge_one
    simpa [PCP.MRLowDegree.mrFourthRoot, Real.sqrt_one] using hmono
  have hfirst_nonneg :
      0 ≤ Real.sqrt (Real.sqrt (Real.sqrt ((1 : ℝ) / (Fintype.card K : ℝ)))) := by
    positivity
  have hscale_ge_one : 1 ≤ (2 ^ (7 : ℕ) : ℝ) * (m : ℝ) := by
    norm_num
    nlinarith
  have herror_ge_one : 1 ≤ largeAnswerTesterError K m d := by
    unfold largeAnswerTesterError
    change
      1 ≤ (2 ^ (7 : ℕ) : ℝ) * (m : ℝ) *
        (Real.sqrt (Real.sqrt (Real.sqrt ((1 : ℝ) / (Fintype.card K : ℝ)))) +
          PCP.MRLowDegree.mrFourthRoot y)
    nlinarith
  nlinarith

/-- The paper's Lemma 4.3 collision numerical absorption. -/
theorem largeAnswerReader_collision_term_le
    {F : Type*} [Field F] [Fintype F]
    {d k q : ℕ} (hd : 1 ≤ d)
    (hk_card : k ≤ Fintype.card F / 2)
    {δ : ℝ}
    (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ)
    (hq : (q : ℝ) ≤ 2 / δ) :
    (q : ℝ) *
        ((((k * d : ℕ) : ℝ) /
          (((Fintype.card F - k : ℕ) : ℝ)))) ≤
      (k : ℝ) * 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  let Nn : ℕ := Fintype.card F
  let N : ℝ := Nn
  let x : ℝ := (d : ℝ) / N
  let s : ℝ := Real.sqrt x
  have hNn_pos : 0 < Nn := by
    simpa [Nn] using (Fintype.card_pos : 0 < Fintype.card F)
  have hN_pos : 0 < N := by
    simp [N, Nat.cast_pos, hNn_pos]
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hd_pos_real : 0 < (d : ℝ) := by exact_mod_cast hd
  have hx_pos : 0 < x := div_pos hd_pos_real hN_pos
  have hx_nonneg : 0 ≤ x := hx_pos.le
  have hs_pos : 0 < s := by
    exact Real.sqrt_pos.mpr hx_pos
  have hs_nonneg : 0 ≤ s := hs_pos.le
  have hs_sq : s ^ (2 : ℕ) = x := by
    simp [s, Real.sq_sqrt hx_nonneg]
  have hδ_pos : 0 < δ := by
    nlinarith [hs_pos, hδ]
  have hq_le_inv_s : (q : ℝ) ≤ 1 / s := by
    calc
      (q : ℝ) ≤ 2 / δ := hq
      _ ≤ 2 / (2 * s) := by
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
              (by nlinarith [hs_pos]) hδ
      _ = 1 / s := by
            field_simp [hs_pos.ne']
  have hk_two : 2 * k ≤ Nn := by
    omega
  have hk_le_N : k ≤ Nn := by
    omega
  have hden_pos : 0 < N - (k : ℝ) := by
    have hk_real : (2 : ℝ) * (k : ℝ) ≤ N := by
      simpa [N, Nn] using
        (show ((2 * k : ℕ) : ℝ) ≤ (Nn : ℝ) by exact_mod_cast hk_two)
    nlinarith [hN_pos]
  have hden_ge_half : N / 2 ≤ N - (k : ℝ) := by
    have hk_real : (2 : ℝ) * (k : ℝ) ≤ N := by
      simpa [N, Nn] using
        (show ((2 * k : ℕ) : ℝ) ≤ (Nn : ℝ) by exact_mod_cast hk_two)
    nlinarith
  have hd_over_den_le :
      (d : ℝ) / (N - (k : ℝ)) ≤ 2 * (d : ℝ) / N := by
    calc
      (d : ℝ) / (N - (k : ℝ)) ≤ (d : ℝ) / (N / 2) := by
            exact div_le_div_of_nonneg_left hd_pos_real.le
              (by nlinarith [hN_pos]) hden_ge_half
      _ = 2 * (d : ℝ) / N := by
            field_simp [hN_ne]
  have hkd_over_den_le :
      (k : ℝ) * ((d : ℝ) / (N - (k : ℝ))) ≤
        (k : ℝ) * (2 * (d : ℝ) / N) := by
    exact mul_le_mul_of_nonneg_left hd_over_den_le (Nat.cast_nonneg _)
  have hprod :
      (q : ℝ) * ((k : ℝ) * ((d : ℝ) / (N - (k : ℝ)))) ≤
        (1 / s) * ((k : ℝ) * (2 * (d : ℝ) / N)) := by
    exact mul_le_mul hq_le_inv_s hkd_over_den_le
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (by positivity)
  have hs_div : ((d : ℝ) / N) / s = s := by
    change x / s = s
    rw [← hs_sq]
    field_simp [hs_pos.ne']
  calc
    (q : ℝ) *
        ((((k * d : ℕ) : ℝ) /
          (((Fintype.card F - k : ℕ) : ℝ))))
        =
          (q : ℝ) * ((k : ℝ) * ((d : ℝ) / (N - (k : ℝ)))) := by
            rw [show (((Fintype.card F - k : ℕ) : ℝ)) = N - (k : ℝ) by
              simpa [N, Nn] using (Nat.cast_sub hk_le_N : ((Nn - k : ℕ) : ℝ) =
                (Nn : ℝ) - (k : ℝ))]
            rw [Nat.cast_mul]
            rw [mul_div_assoc]
    _ ≤ (1 / s) * ((k : ℝ) * (2 * (d : ℝ) / N)) := hprod
    _ = (k : ℝ) * 2 * s := by
          rw [show (1 / s) * ((k : ℝ) * (2 * (d : ℝ) / N)) =
            (k : ℝ) * 2 * (((d : ℝ) / N) / s) by ring]
          rw [hs_div]
    _ = (k : ℝ) * 2 *
        Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) := by
          simp [s, x, N, Nn]

/-- The degree bound `d_poly = 3 d* d` from Lemma 7.3. -/
def readerPolynomialDegree (d : ℕ) : ℕ :=
  3 * degreeStar d * d

/-- The curve degree bound `d_curves = 3 (kd)* k d` from Lemma 7.3. -/
def readerCurveDegree (k d : ℕ) : ℕ :=
  3 * degreeStar (k * d) * k * d

/-- The paper's logarithmic degree block is monotone in the degree parameter. -/
theorem degreeStar_le_of_le {a b : ℕ} (h : a ≤ b) :
    degreeStar a ≤ degreeStar b := by
  unfold degreeStar ppcptoDegreeStar
  exact Nat.clog_mono_right 2 (Nat.succ_le_succ h)

/-- Lemma 7.3's ambient-to-curve degree budget for global restrictions. -/
theorem readerPolynomialDegree_mul_forced_le_readerCurveDegree
    {k d : ℕ} (hk_pos : 1 ≤ k) :
    readerPolynomialDegree d * k ≤ readerCurveDegree k d := by
  have hstar : degreeStar d ≤ degreeStar (k * d) := by
    apply degreeStar_le_of_le
    exact Nat.le_mul_of_pos_left d hk_pos
  calc
    readerPolynomialDegree d * k = 3 * degreeStar d * k * d := by
      unfold readerPolynomialDegree
      ring
    _ ≤ 3 * degreeStar (k * d) * k * d := by
      exact Nat.mul_le_mul_right d
        (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 3 hstar))
    _ = readerCurveDegree k d := by
      unfold readerCurveDegree
      ring

/-- Lemma 6.2's final tester error with `d*` fixed by the paper formula. -/
def finalTesterErrorForDegree
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d : ℕ) : ℝ :=
  finalTesterError K m d (degreeStar d)

/-- Lemma 6.2's displayed final-tester additive error is nonnegative. -/
theorem finalTesterErrorForDegree_nonneg
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d : ℕ) :
    0 ≤ finalTesterErrorForDegree K m d := by
  unfold finalTesterErrorForDegree
  exact finalTesterError_nonneg K m d (degreeStar d)

/--
Section 6 threshold, in the nontrivial case, for applying Lemma 3.5 to the
large-answer tester with `δ_tester = δ² / 9`.
-/
theorem lemma62_testerThreshold
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {m d : ℕ} (hm : 3 ≤ m) {δ : ℝ}
    (hδ :
      3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ)
    (hnontrivial : δ + finalTesterErrorForDegree K m d < 1) :
    2 * Real.sqrt
        (((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
      δ ^ (2 : ℕ) / 9 := by
  let ε : ℝ := largeAnswerTesterError K m (readerPolynomialDegree d)
  have hε_nonneg : 0 ≤ ε := by
    exact largeAnswerTesterError_nonneg K m (readerPolynomialDegree d)
  have hfinal_nonneg : 0 ≤ finalTesterErrorForDegree K m d :=
    finalTesterErrorForDegree_nonneg K m d
  have hδ_nonneg : 0 ≤ δ := by
    have hleft : 0 ≤ 3 * Real.sqrt ε := by positivity
    exact hleft.trans (by simpa [ε] using hδ)
  have hδ_lt_one : δ < 1 := by
    nlinarith
  have hε_le_delta : ε ≤ δ ^ (2 : ℕ) / 9 :=
    error_le_delta_sq_div_nine_of_three_sqrt_le hε_nonneg (by simpa [ε] using hδ)
  have hδ_sq_lt_one : δ ^ (2 : ℕ) < 1 := by
    nlinarith
  have hε_lt_one : ε < 1 := by
    nlinarith
  have hm_one : 1 ≤ m := le_trans (by norm_num : 1 ≤ (3 : ℕ)) hm
  have hratio :
      ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
    largeAnswerTester_ratio_le_one_of_error_lt_one
      (K := K) (F := F) (m := m) (d := readerPolynomialDegree d)
      hm_one hε_lt_one
  have hthreshold :
      2 * Real.sqrt
          (((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        largeAnswerTesterError K m (readerPolynomialDegree d) :=
    largeAnswerTester_threshold_le_error_of_ratio_le_one
      (K := K) (F := F) (m := m) (d := readerPolynomialDegree d)
      hm_one hratio
  exact hthreshold.trans (by simpa [ε] using hε_le_delta)

/--
Lemma 6.2's global threshold implies the local small-dimension reader threshold
for `δ_reader = δ / 3`.
-/
theorem lemma62_readerThreshold
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 4 ≤ d) {δ : ℝ}
    (hδ :
      3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ)
    (hnontrivial : δ + finalTesterErrorForDegree K m d < 1) :
    smallDimensionReaderThreshold F 3 d ≤ δ / 3 := by
  let ε : ℝ := largeAnswerTesterError K m (readerPolynomialDegree d)
  have hε_nonneg : 0 ≤ ε := by
    exact largeAnswerTesterError_nonneg K m (readerPolynomialDegree d)
  have hfinal_nonneg : 0 ≤ finalTesterErrorForDegree K m d :=
    finalTesterErrorForDegree_nonneg K m d
  have hδ_nonneg : 0 ≤ δ := by
    have hleft : 0 ≤ 3 * Real.sqrt ε := by positivity
    exact hleft.trans (by simpa [ε] using hδ)
  have hδ_lt_one : δ < 1 := by
    nlinarith
  have hε_le_delta : ε ≤ δ ^ (2 : ℕ) / 9 :=
    error_le_delta_sq_div_nine_of_three_sqrt_le hε_nonneg (by simpa [ε] using hδ)
  have hδ_sq_lt_one : δ ^ (2 : ℕ) < 1 := by
    nlinarith
  have hε_lt_one : ε < 1 := by
    nlinarith
  have hε_le_one : ε ≤ 1 := le_of_lt hε_lt_one
  have hm_one : 1 ≤ m := le_trans (by norm_num : 1 ≤ (3 : ℕ)) hm
  have hratioD :
      ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
    largeAnswerTester_ratio_le_one_of_error_lt_one
      (K := K) (F := F) (m := m) (d := readerPolynomialDegree d)
      hm_one hε_lt_one
  have hthresholdD :
      2 * Real.sqrt (((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
        ε := by
    simpa [ε] using
      largeAnswerTester_threshold_le_error_of_ratio_le_one
        (K := K) (F := F) (m := m) (d := readerPolynomialDegree d)
        hm_one hratioD
  have hlocalDeg_le : 3 * degreeStar d ≤ readerPolynomialDegree d := by
    unfold readerPolynomialDegree
    have hd_pos : 0 < d := by omega
    exact Nat.le_mul_of_pos_right _ hd_pos
  have hq_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hlocal_ratio_le :
      ((3 * degreeStar d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤
        ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlocalDeg_le) hq_pos.le
  have hthresholdLocal :
      smallDimensionReaderThreshold F 3 d ≤
        2 * Real.sqrt (((readerPolynomialDegree d : ℕ) : ℝ) /
          (Fintype.card F : ℝ)) := by
    unfold smallDimensionReaderThreshold
    have hsqrt := Real.sqrt_le_sqrt hlocal_ratio_le
    nlinarith
      [Real.sqrt_nonneg (((3 * degreeStar d : ℕ) : ℝ) / (Fintype.card F : ℝ)),
       Real.sqrt_nonneg (((readerPolynomialDegree d : ℕ) : ℝ) /
        (Fintype.card F : ℝ))]
  have hε_le_sqrt : ε ≤ Real.sqrt ε := by
    rw [Real.le_sqrt hε_nonneg hε_nonneg]
    nlinarith
  have hsqrt_le_delta : Real.sqrt ε ≤ δ / 3 := by
    nlinarith [show 3 * Real.sqrt ε ≤ δ by simpa [ε] using hδ]
  exact hthresholdLocal.trans (hthresholdD.trans (hε_le_sqrt.trans hsqrt_le_delta))

/--
In the nontrivial case of Lemma 6.2, the global reader-degree/cardinality ratio
lies in the small-field range needed for the local-reader error absorption.
-/
theorem lemma62_readerPolynomialDegree_ratio_le_one
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {m d : ℕ} (hm : 3 ≤ m) {δ : ℝ}
    (hδ :
      3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ)
    (hnontrivial : δ + finalTesterErrorForDegree K m d < 1) :
    ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
  let ε : ℝ := largeAnswerTesterError K m (readerPolynomialDegree d)
  have hε_nonneg : 0 ≤ ε := by
    exact largeAnswerTesterError_nonneg K m (readerPolynomialDegree d)
  have hfinal_nonneg : 0 ≤ finalTesterErrorForDegree K m d :=
    finalTesterErrorForDegree_nonneg K m d
  have hδ_nonneg : 0 ≤ δ := by
    have hleft : 0 ≤ 3 * Real.sqrt ε := by positivity
    exact hleft.trans (by simpa [ε] using hδ)
  have hε_le_delta : ε ≤ δ ^ (2 : ℕ) / 9 :=
    error_le_delta_sq_div_nine_of_three_sqrt_le hε_nonneg (by simpa [ε] using hδ)
  have hδ_lt_one : δ < 1 := by
    nlinarith
  have hδ_sq_lt_one : δ ^ (2 : ℕ) < 1 := by
    nlinarith
  have hε_lt_one : ε < 1 := by
    nlinarith
  have hm_one : 1 ≤ m := le_trans (by norm_num : 1 ≤ (3 : ℕ)) hm
  exact
    largeAnswerTester_ratio_le_one_of_error_lt_one
      (K := K) (F := F) (m := m) (d := readerPolynomialDegree d)
      hm_one hε_lt_one

/--
Lemma 6.2's local reader error normalization:
`δ_reader + e_reader ≤ δ/3 + 5 ε_{3d*,3d*}` once the global reader-degree
ratio is in the nontrivial range.
-/
theorem lemma62_smallDimensionReaderError_le_five_largeAnswerTesterError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    {d : ℕ} (hd : 1 ≤ d)
    (hratioD :
      ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1) :
    smallDimensionReaderError K 3 d 1 ≤
      5 * largeAnswerTesterError K (3 * degreeStar d) (3 * degreeStar d) := by
  let localD : ℕ := 3 * degreeStar d
  have hlocalDeg_le : localD ≤ readerPolynomialDegree d := by
    unfold localD readerPolynomialDegree
    exact Nat.le_mul_of_pos_right _ hd
  have hq_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hratioLocal :
      (localD : ℝ) / (Fintype.card F : ℝ) ≤ 1 := by
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hlocalDeg_le) hq_pos.le).trans
      hratioD
  have hlocalD_one : 1 ≤ localD := by
    unfold localD
    have hds : 1 ≤ degreeStar d := by
      unfold degreeStar ppcptoDegreeStar
      have harg : 1 < d + 1 := by omega
      exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num : 1 < (2 : ℕ)) harg)
    nlinarith
  have hthreshold :
      2 * Real.sqrt ((localD : ℝ) / (Fintype.card F : ℝ)) ≤
        largeAnswerTesterError K localD localD :=
    largeAnswerTester_threshold_le_error_of_ratio_le_one
      (K := K) (F := F) (m := localD) (d := localD) hlocalD_one hratioLocal
  have hmain :
      4 * largeAnswerTesterError K localD localD +
      (1 : ℝ) * 2 * Real.sqrt ((localD : ℝ) / (Fintype.card F : ℝ)) ≤
        5 * largeAnswerTesterError K localD localD := by
    nlinarith [hthreshold]
  simpa [smallDimensionReaderError, localD] using hmain

/--
The final numeric contradiction in Lemma 6.2 of the paper.

It combines the chain
`T` bad probability `> δ + (8√ε + 5ε_local)`,
the `T → T¹` loss `δ/3 + 5ε_local`,
the `T¹ → T²` random-index loss `1/L` with `L ≤ 6/δ`,
and the large-answer tester upper bound
`δ²/9 + 3ε + tail`, where `tail ≤ ε`.
-/
theorem lemma62_numeric_contradiction
    {δ ε εlocal tail L T T1 T2 : ℝ}
    (hδ_nonneg : 0 ≤ δ) (hε_nonneg : 0 ≤ ε)
    (hT_gt : δ + (8 * Real.sqrt ε + 5 * εlocal) < T)
    (hT1_ge : T - (δ / 3 + 5 * εlocal) ≤ T1)
    (hL_pos : 0 < L) (hL_le : L ≤ 6 / δ)
    (hT2_ge : T1 / L ≤ T2)
    (hT2_le : T2 ≤ δ ^ (2 : ℕ) / 9 + 3 * ε + tail)
    (htail : tail ≤ ε)
    (hδ_sqrt : 3 * Real.sqrt ε ≤ δ) : False := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hδ_pos : 0 < δ := by
    have hdiv_pos : 0 < 6 / δ := hL_pos.trans_le hL_le
    rcases (div_pos_iff.mp hdiv_pos) with hpos | hneg
    · exact hpos.2
    · nlinarith [hneg.1]
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
  have hLδ_le_six : L * δ ≤ 6 := by
    field_simp [hδ_ne] at hL_le
    nlinarith
  have hrecip : δ / 6 ≤ 1 / L := by
    field_simp [hL_ne]
    nlinarith
  have hT1_gt : 2 * δ / 3 + 8 * Real.sqrt ε < T1 := by
    nlinarith
  have hT1_pos : 0 < T1 := by
    nlinarith [hδ_nonneg, hsqrt_nonneg, hT1_gt]
  have hT1_mul_le : T1 * (δ / 6) ≤ T1 / L := by
    have hmul := mul_le_mul_of_nonneg_left hrecip hT1_pos.le
    calc
      T1 * (δ / 6) ≤ T1 * (1 / L) := hmul
      _ = T1 / L := by ring
  have hT2_gt : (2 * δ / 3 + 8 * Real.sqrt ε) * (δ / 6) < T2 := by
    nlinarith
  have hlower : δ ^ (2 : ℕ) / 9 + 4 * ε < T2 := by
    have hsqrt_sq : (Real.sqrt ε) ^ (2 : ℕ) = ε := Real.sq_sqrt hε_nonneg
    nlinarith
  nlinarith

/-- Lemma 7.3's balancing error `sqrt(|F^m| / N)`. -/
def readerBalanceError (F : Type*) [Fintype F] (m N : ℕ) : ℝ :=
  Real.sqrt (((Fintype.card (Fin m → F) : ℕ) : ℝ) / (N : ℝ))

/-- Lemma 7.3's curve-reader error term `e_reader`, the Lemma 5.3 error for the curve reader
(dimension `1`, degree `k d`, `k + 1` reads):
`4 ε_{(kd)*, (kd)*} + 2 (k+1) √((kd)* / |F|)`. -/
def readerCurveListError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (k d : ℕ) : ℝ :=
  4 * largeAnswerTesterError K (degreeStar (k * d)) (degreeStar (k * d)) +
    ((k + 1 : ℕ) : ℝ) * 2 *
      Real.sqrt (((degreeStar (k * d) : ℕ) : ℝ) / (Fintype.card F : ℝ))

/-- Lemma 7.3's agreement-collision error term `e_agree = √(d_curves / |F|)`. -/
def readerAgreementError (F : Type*) [Fintype F] (k d : ℕ) : ℝ :=
  Real.sqrt (((readerCurveDegree k d : ℕ) : ℝ) / (Fintype.card F : ℝ))

/-- Lemma 7.3's lower threshold on the parameter `δ`:
`max (6 √ε_{m, d_poly}) (9 (d_curves / |F|)^(1/6))`. -/
def readerSoundnessThreshold
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d k : ℕ) : ℝ :=
  max
    (6 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)))
    (9 * Real.rpow
      (((readerCurveDegree k d : ℕ) : ℝ) / (Fintype.card F : ℝ)) (1 / 6 : ℝ))

/-- Lemma 7.3's total additive error after the leading `δ`: the sum of the balancing, final-tester,
curve-reader and agreement-collision errors. -/
def readerSoundnessError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d k N : ℕ) : ℝ :=
  readerBalanceError F m N +
    finalTesterErrorForDegree K m d +
    readerCurveListError K k d +
    readerAgreementError F k d

/-- Lemma 7.3's balancing error is nonnegative. -/
theorem readerBalanceError_nonneg
    (F : Type*) [Fintype F] (m N : ℕ) :
    0 ≤ readerBalanceError F m N := by
  unfold readerBalanceError
  positivity

/-- Lemma 7.3's balancing error is positive under the paper hypothesis `N ≥ |F^m|`. -/
theorem readerBalanceError_pos_of_card_le
    (F : Type*) [Field F] [Fintype F] (m : ℕ) {N : ℕ}
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) ≤ (N : ℝ)) :
    0 < readerBalanceError F m N := by
  let C : ℝ := Fintype.card (Fin m → F)
  let NR : ℝ := N
  have hC_pos : 0 < C := by
    simp [C, Nat.cast_pos, Fintype.card_pos]
  have hN_pos : 0 < NR := hC_pos.trans_le (by simpa [C, NR] using hN)
  have hratio_pos : 0 < C / NR := div_pos hC_pos hN_pos
  unfold readerBalanceError
  exact Real.sqrt_pos.2 (by simpa [C, NR] using hratio_pos)

/-- Under `N ≥ |F^m|`, Lemma 7.3's balancing error is at most one. -/
theorem readerBalanceError_le_one_of_card_le
    (F : Type*) [Field F] [Fintype F] (m : ℕ) {N : ℕ}
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) ≤ (N : ℝ)) :
    readerBalanceError F m N ≤ 1 := by
  let C : ℝ := Fintype.card (Fin m → F)
  let NR : ℝ := N
  have hC_pos : 0 < C := by
    simp [C, Nat.cast_pos, Fintype.card_pos]
  have hN_pos : 0 < NR := hC_pos.trans_le (by simpa [C, NR] using hN)
  have hratio_le_one : C / NR ≤ 1 := by
    rw [div_le_iff₀ hN_pos]
    simpa [C, NR] using hN
  calc
    readerBalanceError F m N = Real.sqrt (C / NR) := by
      simp [readerBalanceError, C, NR]
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hratio_le_one
    _ = 1 := by simp

/-- Lemma 7.1's size hypothesis instantiated with Lemma 7.3's balancing error. -/
theorem readerBalanceError_card_div_sq_le
    (F : Type*) [Field F] [Fintype F] (m : ℕ) {N : ℕ}
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) ≤ (N : ℝ)) :
    ((Fintype.card (Fin m → F) : ℕ) : ℝ) / readerBalanceError F m N ^ (2 : ℕ) ≤
      (N : ℝ) := by
  let C : ℝ := Fintype.card (Fin m → F)
  let NR : ℝ := N
  have hC_pos : 0 < C := by
    simp [C, Nat.cast_pos, Fintype.card_pos]
  have hN_pos : 0 < NR := hC_pos.trans_le (by simpa [C, NR] using hN)
  have hratio_nonneg : 0 ≤ C / NR := div_nonneg (le_of_lt hC_pos) (le_of_lt hN_pos)
  have hratio_nonneg' :
      0 ≤ ((Fintype.card (Fin m → F) : ℕ) : ℝ) / (N : ℝ) := by
    exact hratio_nonneg
  have hsquare : readerBalanceError F m N ^ (2 : ℕ) = C / NR := by
    unfold readerBalanceError
    rw [Real.sq_sqrt hratio_nonneg']
  calc
    ((Fintype.card (Fin m → F) : ℕ) : ℝ) / readerBalanceError F m N ^ (2 : ℕ)
        = C / (C / NR) := by
          rw [hsquare]
    _ = NR := by
          field_simp [hC_pos.ne', hN_pos.ne']
    _ ≤ (N : ℝ) := by rfl

/-- Lemma 7.3's curve-reader additive error is nonnegative. -/
theorem readerCurveListError_nonneg
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (k d : ℕ) :
    0 ≤ readerCurveListError K k d := by
  unfold readerCurveListError
  have htester :
      0 ≤ largeAnswerTesterError K (degreeStar (k * d)) (degreeStar (k * d)) :=
    largeAnswerTesterError_nonneg K (degreeStar (k * d)) (degreeStar (k * d))
  have hcurve :
      0 ≤ ((k + 1 : ℕ) : ℝ) * 2 *
        Real.sqrt (((degreeStar (k * d) : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
    positivity
  nlinarith

/-- Lemma 7.3's agreement-collision error is nonnegative. -/
theorem readerAgreementError_nonneg
    (F : Type*) [Fintype F] (k d : ℕ) :
    0 ≤ readerAgreementError F k d := by
  unfold readerAgreementError
  positivity

/-- Lemma 7.3's curve-degree parameter is positive in the nondegenerate reader range. -/
theorem readerCurveDegree_pos {k d : ℕ} (hk_pos : 1 ≤ k) (hd_pos : 1 ≤ d) :
    0 < readerCurveDegree k d := by
  unfold readerCurveDegree
  have hkd_pos : 0 < k * d := Nat.mul_pos hk_pos hd_pos
  have hds_pos : 0 < degreeStar (k * d) := by
    unfold degreeStar ppcptoDegreeStar
    have harg : 1 < k * d + 1 := by omega
    exact Nat.clog_pos (by norm_num : 1 < (2 : ℕ)) harg
  positivity

/-- Cubing the paper's sixth-root scale recovers the square-root scale. -/
theorem rpow_one_sixth_pow_three_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (Real.rpow x (1 / 6 : ℝ)) ^ (3 : ℕ) = Real.sqrt x := by
  calc
    (Real.rpow x (1 / 6 : ℝ)) ^ (3 : ℕ)
        = Real.rpow (Real.rpow x (1 / 6 : ℝ)) (3 : ℝ) := by
          exact (Real.rpow_natCast (Real.rpow x (1 / 6 : ℝ)) 3).symm
    _ = Real.rpow x ((1 / 6 : ℝ) * (3 : ℝ)) := by
          exact (Real.rpow_mul hx (1 / 6 : ℝ) (3 : ℝ)).symm
    _ = Real.sqrt x := by
          norm_num
          rw [← Real.sqrt_eq_rpow]

/--
Lemma 7.3's numerical absorption of the bad-scalar collision term:
`(4/δ) * (72/δ²) * d_curves / (|F|-k) ≤ sqrt(d_curves/|F|)`.
-/
theorem readerCollisionTerm_le_readerAgreementError
    {F : Type*} [Field F] [Fintype F]
    {k d curveCard globalCard : ℕ}
    (hk_pos : 1 ≤ k) (hd_pos : 1 ≤ d)
    (hk_card : k + 1 ≤ Fintype.card F / 2)
    {δ : ℝ}
    (hδ : 9 * Real.rpow
      (((readerCurveDegree k d : ℕ) : ℝ) / (Fintype.card F : ℝ)) (1 / 6 : ℝ) ≤ δ)
    (hcurveCard : (curveCard : ℝ) ≤ 4 / δ)
    (hglobalCard : (globalCard : ℝ) ≤ 72 / δ ^ (2 : ℕ)) :
    ((curveCard * globalCard : ℕ) : ℝ) *
        (((readerCurveDegree k d : ℕ) : ℝ) /
          ((Fintype.card F - k : ℕ) : ℝ)) ≤
      readerAgreementError F k d := by
  let qN : ℕ := Fintype.card F
  let q : ℝ := qN
  let Dn : ℕ := readerCurveDegree k d
  let D : ℝ := Dn
  let b : ℝ := D / q
  let r : ℝ := Real.rpow b (1 / 6 : ℝ)
  let s : ℝ := Real.sqrt b
  have hq_pos_nat : 0 < qN := by
    simpa [qN] using (Fintype.card_pos : 0 < Fintype.card F)
  have hq_pos : 0 < q := by
    simp [q, qN, Nat.cast_pos, hq_pos_nat]
  have hD_pos_nat : 0 < Dn := by
    simpa [Dn] using readerCurveDegree_pos (k := k) (d := d) hk_pos hd_pos
  have hD_pos : 0 < D := by
    simp [D, Dn, Nat.cast_pos, hD_pos_nat]
  have hb_pos : 0 < b := div_pos hD_pos hq_pos
  have hb_nonneg : 0 ≤ b := le_of_lt hb_pos
  have hr_pos : 0 < r := by
    simpa [r] using Real.rpow_pos_of_pos hb_pos (1 / 6 : ℝ)
  have hδ_pos : 0 < δ := by
    nlinarith [hδ, hr_pos]
  have hden_pos_nat : 0 < qN - k := by
    have hk_lt_q : k < qN := by
      exact (Nat.lt_succ_self k).trans_le (hk_card.trans (Nat.div_le_self qN 2))
    omega
  have hden_pos : 0 < ((qN - k : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hden_ge_half : q / 2 ≤ ((qN - k : ℕ) : ℝ) := by
    have htwo_k_le_q : 2 * k ≤ qN := by
      have h := hk_card
      omega
    have hk_le_q : k ≤ qN := by omega
    have hcast_sub : ((qN - k : ℕ) : ℝ) = q - (k : ℝ) := by
      simpa [q, qN] using
        (Nat.cast_sub hk_le_q : ((qN - k : ℕ) : ℝ) = (qN : ℝ) - (k : ℝ))
    have htwo_k_real : (2 : ℝ) * (k : ℝ) ≤ q := by
      simpa [q, qN] using
        (show ((2 * k : ℕ) : ℝ) ≤ (qN : ℝ) by exact_mod_cast htwo_k_le_q)
    rw [hcast_sub]
    nlinarith
  have hcard_mul :
      ((curveCard * globalCard : ℕ) : ℝ) = (curveCard : ℝ) * (globalCard : ℝ) :=
    Nat.cast_mul curveCard globalCard
  have hcards_le :
      (curveCard : ℝ) * (globalCard : ℝ) ≤ (4 / δ) * (72 / δ ^ (2 : ℕ)) := by
    exact mul_le_mul hcurveCard hglobalCard (Nat.cast_nonneg _) (by positivity)
  have hD_over_den_le : D / ((qN - k : ℕ) : ℝ) ≤ 2 * D / q := by
    calc
      D / ((qN - k : ℕ) : ℝ) ≤ D / (q / 2) := by
        exact div_le_div_of_nonneg_left (le_of_lt hD_pos) (by nlinarith [hq_pos])
          hden_ge_half
      _ = 2 * D / q := by field_simp [ne_of_gt hq_pos]
  have hterm_le :
      ((curveCard * globalCard : ℕ) : ℝ) * (D / ((qN - k : ℕ) : ℝ)) ≤
        ((4 / δ) * (72 / δ ^ (2 : ℕ))) * (2 * D / q) := by
    rw [hcard_mul]
    exact mul_le_mul hcards_le hD_over_den_le
      (div_nonneg (le_of_lt hD_pos) hden_pos.le) (by positivity)
  have hdelta_cube_lower : 729 * s ≤ δ ^ (3 : ℕ) := by
    have hbase : 9 * r ≤ δ := by
      simpa [b, r, D, Dn, q, qN] using hδ
    have hpow : (9 * r) ^ (3 : ℕ) ≤ δ ^ (3 : ℕ) := by
      exact pow_le_pow_left₀ (by positivity) hbase 3
    have hr_cube : r ^ (3 : ℕ) = s := by
      simpa [r, s] using rpow_one_sixth_pow_three_eq_sqrt hb_nonneg
    nlinarith
  have hnumeric : ((4 / δ) * (72 / δ ^ (2 : ℕ))) * (2 * D / q) ≤ s := by
    have hδ3_pos : 0 < δ ^ (3 : ℕ) := pow_pos hδ_pos _
    have hleft_eq :
        ((4 / δ) * (72 / δ ^ (2 : ℕ))) * (2 * D / q) =
          576 * b / δ ^ (3 : ℕ) := by
      calc
        ((4 / δ) * (72 / δ ^ (2 : ℕ))) * (2 * D / q)
            = 576 * (D / q) / δ ^ (3 : ℕ) := by
              field_simp [hδ_pos.ne']
              ring
        _ = 576 * b / δ ^ (3 : ℕ) := by simp [b]
    rw [hleft_eq]
    have hs_nonneg : 0 ≤ s := by simp [s]
    have hb_eq : b = s ^ (2 : ℕ) := by
      rw [show s ^ (2 : ℕ) = b by simpa [s] using Real.sq_sqrt hb_nonneg]
    rw [hb_eq]
    rw [div_le_iff₀ hδ3_pos]
    nlinarith [hdelta_cube_lower, hs_nonneg]
  calc
    ((curveCard * globalCard : ℕ) : ℝ) *
        (((readerCurveDegree k d : ℕ) : ℝ) /
          ((Fintype.card F - k : ℕ) : ℝ))
        = ((curveCard * globalCard : ℕ) : ℝ) * (D / ((qN - k : ℕ) : ℝ)) := by
          simp [D, Dn, qN]
    _ ≤ ((4 / δ) * (72 / δ ^ (2 : ℕ))) * (2 * D / q) := hterm_le
    _ ≤ s := hnumeric
    _ = readerAgreementError F k d := by
          simp [readerAgreementError, s, b, D, Dn, q, qN]

/-- Lemma 7.3's total additive error is nonnegative. -/
theorem readerSoundnessError_nonneg
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K]
    (m d k N : ℕ) :
    0 ≤ readerSoundnessError K m d k N := by
  unfold readerSoundnessError
  have hb := readerBalanceError_nonneg F m N
  have hf := finalTesterErrorForDegree_nonneg K m d
  have hr := readerCurveListError_nonneg K k d
  have ha := readerAgreementError_nonneg F k d
  nlinarith

/--
Lemma 7.3 applies Lemma 6.2 with parameter `δ / 2`; the first term of the maximum in
`readerSoundnessThreshold` is exactly the displayed paper inequality.
-/
theorem readerSoundness_finalTesterThreshold
    {F : Type*} [Field F] [Fintype F]
    (K : Subfield F) [Fintype K] {m d k : ℕ} {δ : ℝ}
    (hδ : readerSoundnessThreshold K m d k ≤ δ) :
    3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ / 2 := by
  have hbranch :
      6 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤
        readerSoundnessThreshold K m d k := by
    unfold readerSoundnessThreshold
    exact le_max_left _ _
  have h6 :
      6 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ :=
    hbranch.trans hδ
  nlinarith

/-- Coarse exponential growth used to bound the paper's logarithmic `degreeStar`. -/
theorem nat_sq_le_two_pow_succ_of_two_le (q : ℕ) (hq : 2 ≤ q) :
    q * q ≤ 2 ^ (q + 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
      by_cases hq2 : q = 2
      · subst q
        norm_num
      · have hq3 : 3 ≤ q := by omega
        have hsquare : (q + 1) * (q + 1) ≤ 2 * (q * q) := by
          nlinarith
        calc
          (q + 1) * (q + 1) ≤ 2 * (q * q) := hsquare
          _ ≤ 2 * 2 ^ (q + 1) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ ((q + 1) + 1) := by ring_nf

/--
Under the Section 7.3 size hypotheses, the curve-reader degree-star parameter
`(kd)*` is at most the field size.
-/
theorem degreeStar_mul_le_card_of_reader_hypotheses
    {F : Type*} [Field F] [Fintype F] {k d : ℕ}
    (hd_pos : 1 ≤ d)
    (hd_card : d ≤ Fintype.card F)
    (hk_card : k + 1 ≤ Fintype.card F / 2) :
    degreeStar (k * d) ≤ Fintype.card F := by
  let q := Fintype.card F
  have hq_pos : 0 < q := by
    simpa [q] using (Fintype.card_pos : 0 < Fintype.card F)
  have hq_two : 2 ≤ q := by
    have hk1_pos : 0 < k + 1 := Nat.succ_pos k
    have hq_div_pos : 0 < q / 2 := hk1_pos.trans_le (by simpa [q] using hk_card)
    omega
  by_cases hkd_zero : k * d = 0
  · simp [degreeStar, ppcptoDegreeStar, hkd_zero]
  · have htwo_k_succ_le_q : 2 * (k + 1) ≤ q := by
      have h := hk_card
      omega
    have htwo_kd_add_two_le_qd : 2 * (k * d) + 2 ≤ q * d := by
      nlinarith [hd_pos, htwo_k_succ_le_q]
    have hqd_le_qq : q * d ≤ q * q := Nat.mul_le_mul_left q (by simpa [q] using hd_card)
    have htwice_le_qq : 2 * (k * d + 1) ≤ q * q := by
      nlinarith [htwo_kd_add_two_le_qd, hqd_le_qq]
    have hqq_le : q * q ≤ 2 ^ (q + 1) := nat_sq_le_two_pow_succ_of_two_le q hq_two
    have htwice_le_pow : 2 * (k * d + 1) ≤ 2 * 2 ^ q := by
      calc
        2 * (k * d + 1) ≤ q * q := htwice_le_qq
        _ ≤ 2 ^ (q + 1) := hqq_le
        _ = 2 * 2 ^ q := by
              rw [pow_succ]
              ring
    have hbase : 1 < (2 : ℕ) := by norm_num
    have harg_le : k * d + 1 ≤ 2 ^ q := by omega
    exact (Nat.clog_le_iff_le_pow (b := 2) hbase (x := k * d + 1) (y := q)).mpr
      harg_le

/-- On `[0,1]`, a square root is bounded by the sixth root. -/
theorem sqrt_le_rpow_one_sixth_of_le_one {x : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_le_one : x ≤ 1) :
    Real.sqrt x ≤ Real.rpow x (1 / 6 : ℝ) := by
  by_cases hx_zero : x = 0
  · simp [hx_zero]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx_zero)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le_one (by norm_num)

/--
The second term of Lemma 7.3's threshold gives Lemma 5.3's curve-reader threshold
for dimension `1`, degree `k*d`, and parameter `δ / 2`.
-/
theorem readerSoundness_curveReaderThreshold
    {F : Type*} [Field F] [Fintype F]
    (K : Subfield F) [Fintype K]
    {m d k : ℕ}
    (hd_pos : 1 ≤ d) (hd_card : d ≤ Fintype.card F)
    (hk_pos : 1 ≤ k) (hk_card : k + 1 ≤ Fintype.card F / 2)
    {δ : ℝ} (hδ : readerSoundnessThreshold K m d k ≤ δ) :
    smallDimensionReaderThreshold F 1 (k * d) ≤ δ / 2 := by
  let qR : ℝ := Fintype.card F
  let ds : ℕ := degreeStar (k * d)
  let a : ℝ := (ds : ℝ) / qR
  let b : ℝ := ((readerCurveDegree k d : ℕ) : ℝ) / qR
  have hq_pos : 0 < qR := by
    simp [qR, Nat.cast_pos, Fintype.card_pos]
  have ha_nonneg : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hq_pos.le
  have hb_nonneg : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hq_pos.le
  have hds_le_card : ds ≤ Fintype.card F := by
    simpa [ds] using
      degreeStar_mul_le_card_of_reader_hypotheses
        (F := F) (k := k) (d := d) hd_pos hd_card hk_card
  have ha_le_one : a ≤ 1 := by
    rw [div_le_iff₀ hq_pos]
    simpa [a, qR, ds] using hds_le_card
  have hds_le_dcurve : ds ≤ readerCurveDegree k d := by
    unfold readerCurveDegree
    have hkd_pos : 1 ≤ k * d := Nat.mul_le_mul hk_pos hd_pos
    nlinarith
  have ha_le_b : a ≤ b := by
    rw [div_le_div_iff_of_pos_right hq_pos]
    exact_mod_cast hds_le_dcurve
  have hsqrt_le : Real.sqrt a ≤ Real.rpow b (1 / 6 : ℝ) := by
    exact (sqrt_le_rpow_one_sixth_of_le_one ha_nonneg ha_le_one).trans
      (Real.rpow_le_rpow ha_nonneg ha_le_b (by norm_num))
  have hbranch : 9 * Real.rpow b (1 / 6 : ℝ) ≤ readerSoundnessThreshold K m d k := by
    unfold readerSoundnessThreshold
    exact le_max_right _ _
  have hb_rpow_nonneg : 0 ≤ Real.rpow b (1 / 6 : ℝ) := Real.rpow_nonneg hb_nonneg _
  have h4 : 4 * Real.sqrt a ≤ δ := by
    nlinarith [hsqrt_le, hbranch.trans hδ, hb_rpow_nonneg]
  have hgoal : 2 * Real.sqrt a ≤ δ / 2 := by
    nlinarith
  simpa [smallDimensionReaderThreshold, a, ds, qR] using hgoal

/-- Lemma 5.3's curve-local degree bound is dominated by Lemma 7.3's `d_curves`. -/
theorem smallDimensionReaderDegree_one_mul_le_readerCurveDegree (k d : ℕ) :
    smallDimensionReaderDegree 1 (k * d) ≤ readerCurveDegree k d := by
  unfold smallDimensionReaderDegree readerCurveDegree
  calc
    1 * degreeStar (k * d) * (k * d)
        = degreeStar (k * d) * (k * d) := by ring
    _ ≤ 3 * (degreeStar (k * d) * (k * d)) := by
          exact Nat.le_mul_of_pos_left _ (by norm_num : 0 < (3 : ℕ))
    _ = 3 * degreeStar (k * d) * k * d := by ring

/-- Lemma 5.3's curve-local additive error is Lemma 7.3's `e_reader`. -/
theorem smallDimensionReaderError_curve_eq_readerCurveListError
    {F : Type*} [Field F] [Fintype F] (K : Subfield F) [Fintype K] (k d : ℕ) :
    smallDimensionReaderError K 1 (k * d) (k + 1) = readerCurveListError K k d := by
  simp [smallDimensionReaderError, readerCurveListError]

/-- The curve-reader list size `2 / (δ/2)` is the paper's `4 / δ`. -/
theorem card_le_four_div_of_card_le_two_div_half
    {F : Type*} [Field F] {Cs : Finset (MvPolynomial (Fin 1) F)} {δ : ℝ}
    (hCs : (Cs.card : ℝ) ≤ 2 / (δ / 2)) :
    (Cs.card : ℝ) ≤ 4 / δ := by
  calc
    (Cs.card : ℝ) ≤ 2 / (δ / 2) := hCs
    _ = 4 / δ := by ring

/--
Final square-root arithmetic used by Lemma 7.1: from
`|Ω| / ε² ≤ N`, with `ε > 0`, derive `sqrt(|Ω| / N) ≤ ε`.
-/
theorem sqrt_card_div_le_of_card_div_sq_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {N : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε)
    (hN : ((Fintype.card Ω : ℕ) : ℝ) / ε ^ (2 : ℕ) ≤ (N : ℝ)) :
    Real.sqrt (((Fintype.card Ω : ℕ) : ℝ) / (N : ℝ)) ≤ ε := by
  let C : ℝ := Fintype.card Ω
  let NR : ℝ := N
  have hC_pos : 0 < C := by
    simp [C, Nat.cast_pos, Fintype.card_pos]
  have hεsq_pos : 0 < ε ^ (2 : ℕ) := sq_pos_of_pos hε_pos
  have hN_pos : 0 < NR := by
    have hleft_pos : 0 < C / ε ^ (2 : ℕ) := div_pos hC_pos hεsq_pos
    exact hleft_pos.trans_le (by simpa [C, NR] using hN)
  have hC_le : C ≤ NR * ε ^ (2 : ℕ) := by
    have h := hN
    rw [div_le_iff₀ hεsq_pos] at h
    simpa [C, NR] using h
  have hratio_le : C / NR ≤ ε ^ (2 : ℕ) := by
    rw [div_le_iff₀ hN_pos]
    nlinarith
  rw [Real.sqrt_le_iff]
  exact ⟨le_of_lt hε_pos, by simpa [C, NR] using hratio_le⟩

/-- `l₁` distance from the uniform distribution on a finite type. -/
def l1DistanceToUniform {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : ℝ :=
  ∑ x : Ω, |μ x - (1 : ℝ) / (Fintype.card Ω : ℝ)|

/-- A finite average has a point no larger than any upper bound for the average. -/
theorem exists_le_of_avg_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) {B : ℝ}
    (havg : Probability.avg f ≤ B) :
    ∃ ω : Ω, f ω ≤ B := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum_gt : (∑ _ω : Ω, B) < ∑ ω : Ω, f ω := by
    apply Finset.sum_lt_sum
    · intro ω _hω
      exact le_of_lt (hnone ω)
    · rcases (inferInstance : Nonempty Ω) with ⟨ω₀⟩
      exact ⟨ω₀, Finset.mem_univ _, hnone ω₀⟩
  have hB_lt_avg : B < Probability.avg f := by
    unfold Probability.avg
    have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
      simp [Nat.cast_pos, Fintype.card_pos]
    have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hcard_pos
    calc
      B = (∑ _ω : Ω, B) / (Fintype.card Ω : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, hcard_ne]
      _ < (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by
            exact div_lt_div_of_pos_right hsum_gt hcard_pos
  linarith

/-- The one-coordinate marginal of a uniformly random finite function is uniform. -/
theorem avg_randomFunction_apply_eq_avg
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (i : I) (g : A → ℝ) :
    Probability.avg (fun f : I → A => g (f i)) = Probability.avg g := by
  classical
  let w : I → A → ℝ := fun j a => if j = i then g a else 1
  have hprod := Probability.avg_randomFunction_prod_eq_prod_avg (V := I) (F := A) w
  have hleft :
      (fun f : I → A => ∏ j : I, w j (f j)) = fun f : I → A => g (f i) := by
    funext f
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _hj hji
      simp [w, hji]
    · intro hi
      simp at hi
  have hright : (∏ j : I, Probability.avg (w j)) = Probability.avg g := by
    rw [Finset.prod_eq_single i]
    · simp [w]
    · intro j _hj hji
      simp [w, hji, Probability.avg]
    · intro hi
      simp at hi
  simpa [hleft, hright] using hprod

/-- Distinct coordinates of a uniformly random finite function are independent. -/
theorem avg_randomFunction_apply_mul_apply_eq_mul_avg_of_ne
    {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {i j : I} (hij : i ≠ j) (g h : A → ℝ) :
    Probability.avg (fun f : I → A => g (f i) * h (f j)) = Probability.avg g * Probability.avg h := by
  classical
  let w : I → A → ℝ := fun l a => if l = i then g a else if l = j then h a else 1
  have hprod := Probability.avg_randomFunction_prod_eq_prod_avg (V := I) (F := A) w
  have hleft :
      (fun f : I → A => ∏ l : I, w l (f l)) =
        fun f : I → A => g (f i) * h (f j) := by
    funext f
    calc
      (∏ l : I, w l (f l)) =
          w i (f i) * ∏ l ∈ (Finset.univ : Finset I) \ {i}, w l (f l) := by
            simpa using
              (Finset.prod_eq_mul_prod_sdiff_singleton (s := (Finset.univ : Finset I))
                i (fun l => w l (f l)) (by simp))
      _ = w i (f i) * w j (f j) := by
            congr 1
            rw [Finset.prod_eq_single j]
            · intro l hl hlj
              have hli : l ≠ i := by
                intro hli
                subst l
                simp at hl
              simp [w, hli, hlj]
            · intro hjnot
              exact (hjnot (by simp [hij.symm])).elim
      _ = g (f i) * h (f j) := by
            simp [w, hij.symm]
  have hright : (∏ l : I, Probability.avg (w l)) = Probability.avg g * Probability.avg h := by
    calc
      (∏ l : I, Probability.avg (w l)) =
          Probability.avg (w i) * ∏ l ∈ (Finset.univ : Finset I) \ {i}, Probability.avg (w l) := by
            simpa using
              (Finset.prod_eq_mul_prod_sdiff_singleton (s := (Finset.univ : Finset I))
                i (fun l => Probability.avg (w l)) (by simp))
      _ = Probability.avg (w i) * Probability.avg (w j) := by
            congr 1
            rw [Finset.prod_eq_single j]
            · intro l hl hlj
              have hli : l ≠ i := by
                intro hli
                subst l
                simp at hl
              simp [w, hli, hlj, Probability.avg]
            · intro hjnot
              exact (hjnot (by simp [hij.symm])).elim
      _ = Probability.avg g * Probability.avg h := by
            simp [w, hij.symm]
  simpa [hleft, hright] using hprod

/--
Second-moment bound for an average of independent centered coordinates chosen
by a uniformly random finite function.
-/
theorem avg_randomFunction_centered_average_sq_le
    {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [Nonempty A]
    (z : I → A → ℝ) {v : ℝ}
    (hz_mean : ∀ i : I, Probability.avg (z i) = 0)
    (hz_sq : ∀ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ)) ≤ v) :
    Probability.avg (fun f : I → A => (Probability.avg (fun i : I => z i (f i))) ^ (2 : ℕ)) ≤
      v / (Fintype.card I : ℝ) := by
  classical
  let NI : ℝ := Fintype.card I
  have hNI_pos : 0 < NI := by
    simp [NI, Nat.cast_pos, Fintype.card_pos]
  have hNI_ne : NI ≠ 0 := ne_of_gt hNI_pos
  have hpair :
      ∀ i j : I,
        Probability.avg (fun f : I → A => z i (f i) * z j (f j)) =
          if i = j then Probability.avg (fun a : A => z i a ^ (2 : ℕ)) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa [pow_two] using
        avg_randomFunction_apply_eq_avg (I := I) (A := A) i
          (fun a : A => z i a * z i a)
    · have hcross :=
        avg_randomFunction_apply_mul_apply_eq_mul_avg_of_ne (I := I) (A := A)
          hij (z i) (z j)
      rw [hcross, hz_mean i, hz_mean j]
      simp [hij]
  have hsum_sq :
      Probability.avg (fun f : I → A => (∑ i : I, z i (f i)) ^ (2 : ℕ)) =
        ∑ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ)) := by
    calc
      Probability.avg (fun f : I → A => (∑ i : I, z i (f i)) ^ (2 : ℕ)) =
          Probability.avg (fun f : I → A => ∑ i : I, ∑ j : I, z i (f i) * z j (f j)) := by
            apply Probability.avg_eq_of_const
            intro f
            rw [pow_two]
            simpa using
              (Finset.sum_mul_sum (s := (Finset.univ : Finset I))
                (t := (Finset.univ : Finset I))
                (f := fun i : I => z i (f i)) (g := fun j : I => z j (f j)))
      _ = ∑ i : I, ∑ j : I,
            Probability.avg (fun f : I → A => z i (f i) * z j (f j)) := by
            unfold Probability.avg
            have hsum_reorder :
                (∑ f : I → A, ∑ i : I, ∑ j : I, z i (f i) * z j (f j)) =
                  ∑ i : I, ∑ j : I, ∑ f : I → A, z i (f i) * z j (f j) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _hi
              rw [Finset.sum_comm]
            rw [hsum_reorder]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i _hi
            rw [Finset.sum_div]
      _ = ∑ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ)) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [Finset.sum_eq_single i]
            · simp [hpair]
            · intro j _hj hji
              have hij : i ≠ j := fun h => hji h.symm
              simp [hpair, hij]
            · intro hi
              simp at hi
  have hscaled :
      Probability.avg (fun f : I → A => (Probability.avg (fun i : I => z i (f i))) ^ (2 : ℕ)) =
        Probability.avg (fun f : I → A => (∑ i : I, z i (f i)) ^ (2 : ℕ)) / NI ^ (2 : ℕ) := by
    calc
      Probability.avg (fun f : I → A => (Probability.avg (fun i : I => z i (f i))) ^ (2 : ℕ)) =
          Probability.avg (fun f : I → A => (∑ i : I, z i (f i)) ^ (2 : ℕ) / NI ^ (2 : ℕ)) := by
            apply Probability.avg_eq_of_const
            intro f
            unfold Probability.avg
            change ((∑ i : I, z i (f i)) / NI) ^ (2 : ℕ) =
              (∑ i : I, z i (f i)) ^ (2 : ℕ) / NI ^ (2 : ℕ)
            rw [div_pow]
      _ = Probability.avg (fun f : I → A => (∑ i : I, z i (f i)) ^ (2 : ℕ)) / NI ^ (2 : ℕ) := by
            unfold Probability.avg
            simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
              (Finset.mul_sum (s := (Finset.univ : Finset (I → A)))
                (f := fun f : I → A => (∑ i : I, z i (f i)) ^ (2 : ℕ))
                ((NI ^ (2 : ℕ))⁻¹)).symm
  have hdiag_le :
      (∑ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ))) ≤
        (Fintype.card I : ℝ) * v := by
    calc
      (∑ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ))) ≤
          ∑ _i : I, v := by
            apply Finset.sum_le_sum
            intro i _hi
            exact hz_sq i
      _ = (Fintype.card I : ℝ) * v := by
            simp [Finset.sum_const, nsmul_eq_mul]
  rw [hscaled, hsum_sq]
  calc
    (∑ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ))) / NI ^ (2 : ℕ)
        ≤ ((Fintype.card I : ℝ) * v) / NI ^ (2 : ℕ) := by
          exact div_le_div_of_nonneg_right hdiag_le (sq_nonneg NI)
    _ = v / (Fintype.card I : ℝ) := by
          field_simp [NI, hNI_ne]
          ring

/-- Finite Cauchy-Schwarz/Jensen: `E |Y| ≤ sqrt (E Y^2)`. -/
theorem avg_abs_le_sqrt_avg_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → ℝ) :
    Probability.avg (fun ω : Ω => |Y ω|) ≤
      Real.sqrt (Probability.avg (fun ω : Ω => Y ω ^ (2 : ℕ))) := by
  classical
  let C : ℝ := Fintype.card Ω
  have hC_pos : 0 < C := by
    simp [C, Nat.cast_pos, Fintype.card_pos]
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  have hcs :=
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Ω))
      (f := fun ω : Ω => |Y ω|)
  have hsum_sq_abs :
      (∑ ω : Ω, |Y ω| ^ (2 : ℕ)) = ∑ ω : Ω, Y ω ^ (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro ω _hω
    exact sq_abs (Y ω)
  rw [hsum_sq_abs] at hcs
  have hcsC : (∑ ω : Ω, |Y ω|) ^ (2 : ℕ) ≤ C * ∑ ω : Ω, Y ω ^ (2 : ℕ) := by
    simpa [C] using hcs
  have havg_sq :
      Probability.avg (fun ω : Ω => |Y ω|) ^ (2 : ℕ) ≤
        Probability.avg (fun ω : Ω => Y ω ^ (2 : ℕ)) := by
    unfold Probability.avg
    rw [show (Fintype.card Ω : ℝ) = C by rfl]
    field_simp [hC_ne]
    nlinarith [hcsC, hC_pos]
  have habs_nonneg : 0 ≤ Probability.avg (fun ω : Ω => |Y ω|) := by
    unfold Probability.avg
    exact div_nonneg (Finset.sum_nonneg fun ω _hω => abs_nonneg _) hC_pos.le
  calc
    Probability.avg (fun ω : Ω => |Y ω|)
        = |Probability.avg (fun ω : Ω => |Y ω|)| := by
          exact (abs_of_nonneg habs_nonneg).symm
    _ = Real.sqrt (Probability.avg (fun ω : Ω => |Y ω|) ^ (2 : ℕ)) := by
          exact (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Probability.avg (fun ω : Ω => Y ω ^ (2 : ℕ))) :=
          Real.sqrt_le_sqrt havg_sq

/-- The centered square of a `[0,1]`-valued finite function is bounded by its mean. -/
theorem avg_centered_sq_le_mean_of_prob
    {A : Type*} [Fintype A] [Nonempty A] (p : A → ℝ) {u : ℝ}
    (hp_mean : Probability.avg p = u)
    (hp_nonneg : ∀ a : A, 0 ≤ p a)
    (hp_le_one : ∀ a : A, p a ≤ 1) :
    Probability.avg (fun a : A => (p a - u) ^ (2 : ℕ)) ≤ u := by
  classical
  let C : ℝ := Fintype.card A
  have hC_pos : 0 < C := by
    simp [C, Nat.cast_pos, Fintype.card_pos]
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  have hsum_p : (∑ a : A, p a) = u * C := by
    have h := hp_mean
    unfold Probability.avg at h
    rw [show (Fintype.card A : ℝ) = C by rfl] at h
    field_simp [hC_ne] at h
    linarith
  have hp_sq_le : ∀ a : A, p a ^ (2 : ℕ) ≤ p a := by
    intro a
    nlinarith [hp_nonneg a, hp_le_one a]
  have havg_sq_le : Probability.avg (fun a : A => p a ^ (2 : ℕ)) ≤ u := by
    rw [← hp_mean]
    unfold Probability.avg
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun a _ha => hp_sq_le a) (Nat.cast_nonneg _)
  have hcenter :
      Probability.avg (fun a : A => (p a - u) ^ (2 : ℕ)) =
        Probability.avg (fun a : A => p a ^ (2 : ℕ)) - u ^ (2 : ℕ) := by
    unfold Probability.avg
    rw [show (Fintype.card A : ℝ) = C by rfl]
    calc
      (∑ a : A, (p a - u) ^ (2 : ℕ)) / C =
          (∑ a : A, (p a ^ (2 : ℕ) - 2 * u * p a + u ^ (2 : ℕ))) / C := by
            congr 1
            apply Finset.sum_congr rfl
            intro a _ha
            ring
      _ = (∑ a : A, p a ^ (2 : ℕ)) / C - u ^ (2 : ℕ) := by
            rw [Finset.sum_add_distrib]
            rw [Finset.sum_sub_distrib]
            rw [← Finset.mul_sum]
            rw [Finset.sum_const]
            simp [nsmul_eq_mul, hsum_p]
            field_simp [hC_ne]
            ring
  rw [hcenter]
  nlinarith [sq_nonneg u, havg_sq_le]

/-- Numerical normalization in the final `l₁` balancing estimate. -/
theorem card_mul_sqrt_inv_card_div_eq_sqrt_card_div
    {X I : Type*} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I] :
    (Fintype.card X : ℝ) *
        Real.sqrt (((1 : ℝ) / (Fintype.card X : ℝ)) / (Fintype.card I : ℝ)) =
      Real.sqrt ((Fintype.card X : ℝ) / (Fintype.card I : ℝ)) := by
  let CX : ℝ := Fintype.card X
  let CI : ℝ := Fintype.card I
  have hCX_pos : 0 < CX := by
    simp [CX, Nat.cast_pos, Fintype.card_pos]
  have hCI_pos : 0 < CI := by
    simp [CI, Nat.cast_pos, Fintype.card_pos]
  have hCX_nonneg : 0 ≤ CX := hCX_pos.le
  rw [Real.sqrt_div (by positivity : 0 ≤ (1 : ℝ) / CX) CI]
  rw [Real.sqrt_div (by norm_num) CX]
  rw [Real.sqrt_one]
  rw [Real.sqrt_div hCX_nonneg CI]
  have hsqrtCX_pos : 0 < Real.sqrt CX := Real.sqrt_pos_of_pos hCX_pos
  field_simp [ne_of_gt hCI_pos, ne_of_gt hCX_pos, ne_of_gt hsqrtCX_pos]
  rw [Real.sq_sqrt hCX_nonneg]

/--
Finite probabilistic-method balancing lemma: if every `(i,t)` random anchor
maps uniformly to `X`, then some deterministic anchor choice makes the
distribution over `(i,t)` `l₁`-close to uniform with error `sqrt(|X|/|I|)`.
-/
theorem exists_anchor_l1DistanceToUniform_le_sqrt_card_div
    {I T A X : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype T] [Nonempty T]
    [Fintype A] [Nonempty A]
    [Fintype X] [Nonempty X]
    (curve : I → A → T → X)
    (huniform : ∀ i t x,
      eventProb (fun a : A => curve i a t = x) =
        (1 : ℝ) / (Fintype.card X : ℝ)) :
    ∃ anchor : I → A,
      l1DistanceToUniform (fun x : X =>
        eventProb (fun sample : I × T => curve sample.1 (anchor sample.1) sample.2 = x)) ≤
        Real.sqrt ((Fintype.card X : ℝ) / (Fintype.card I : ℝ)) := by
  classical
  let u : ℝ := (1 : ℝ) / (Fintype.card X : ℝ)
  let μ : (I → A) → X → ℝ := fun anchor x =>
    eventProb (fun sample : I × T => curve sample.1 (anchor sample.1) sample.2 = x)
  let p : I → A → X → ℝ := fun i a x =>
    eventProb (fun t : T => curve i a t = x)
  have hμ_eq : ∀ anchor x, μ anchor x = Probability.avg (fun i : I => p i (anchor i) x) := by
    intro anchor x
    unfold μ p
    rw [eventProb_prod_eq_avg_right]
  have hp_mean : ∀ i x, Probability.avg (fun a : A => p i a x) = u := by
    intro i x
    calc
      Probability.avg (fun a : A => p i a x) =
          eventProb (fun sample : A × T => curve i sample.1 sample.2 = x) := by
            rw [eventProb_prod_eq_avg_right]
      _ = Probability.avg (fun t : T => eventProb (fun a : A => curve i a t = x)) := by
            rw [eventProb_prod_eq_avg_left]
      _ = u := by
            simp [huniform, u, Probability.avg]
  have hp_sq :
      ∀ i x, Probability.avg (fun a : A => (p i a x - u) ^ (2 : ℕ)) ≤ u := by
    intro i x
    exact avg_centered_sq_le_mean_of_prob
      (p := fun a : A => p i a x) (u := u) (hp_mean i x)
      (fun _a => eventProb_nonneg _) (fun _a => eventProb_le_one _)
  have hμ_sq :
      ∀ x : X,
        Probability.avg (fun anchor : I → A => (μ anchor x - u) ^ (2 : ℕ)) ≤
          u / (Fintype.card I : ℝ) := by
    intro x
    let z : I → A → ℝ := fun i a => p i a x - u
    have hz_mean : ∀ i : I, Probability.avg (z i) = 0 := by
      intro i
      calc
        Probability.avg (z i) = Probability.avg (fun a : A => p i a x) - u := by
          simpa [z, sub_eq_add_neg] using
            (avg_add_const (Ω := A) (fun a : A => p i a x) (-u))
        _ = 0 := by
          rw [hp_mean i x]
          ring
    have hz_sq : ∀ i : I, Probability.avg (fun a : A => z i a ^ (2 : ℕ)) ≤ u := by
      intro i
      simpa [z] using hp_sq i x
    have hvar := avg_randomFunction_centered_average_sq_le (I := I) (A := A) z hz_mean hz_sq
    have hcenter :
        ∀ anchor : I → A,
          μ anchor x - u = Probability.avg (fun i : I => z i (anchor i)) := by
      intro anchor
      calc
        μ anchor x - u = Probability.avg (fun i : I => p i (anchor i) x) - u := by
          rw [hμ_eq]
        _ = Probability.avg (fun i : I => p i (anchor i) x - u) := by
          simpa [sub_eq_add_neg] using
            (avg_add_const (Ω := I) (fun i : I => p i (anchor i) x) (-u)).symm
        _ = Probability.avg (fun i : I => z i (anchor i)) := by
          rfl
    have hrewrite :
        Probability.avg (fun anchor : I → A => (μ anchor x - u) ^ (2 : ℕ)) =
          Probability.avg (fun anchor : I → A =>
            (Probability.avg (fun i : I => z i (anchor i))) ^ (2 : ℕ)) := by
      apply Probability.avg_eq_of_const
      intro anchor
      rw [hcenter anchor]
    rw [hrewrite]
    exact hvar
  have habs :
      ∀ x : X,
        Probability.avg (fun anchor : I → A => |μ anchor x - u|) ≤
          Real.sqrt (u / (Fintype.card I : ℝ)) := by
    intro x
    exact (avg_abs_le_sqrt_avg_sq (fun anchor : I → A => μ anchor x - u)).trans
      (Real.sqrt_le_sqrt (hμ_sq x))
  have hexpected :
      Probability.avg (fun anchor : I → A => l1DistanceToUniform (μ anchor)) ≤
        Real.sqrt ((Fintype.card X : ℝ) / (Fintype.card I : ℝ)) := by
    calc
      Probability.avg (fun anchor : I → A => l1DistanceToUniform (μ anchor)) =
          ∑ x : X, Probability.avg (fun anchor : I → A => |μ anchor x - u|) := by
            unfold l1DistanceToUniform Probability.avg
            simp [u]
            rw [Finset.sum_comm]
            rw [Finset.sum_div]
      _ ≤ ∑ _x : X, Real.sqrt (u / (Fintype.card I : ℝ)) := by
            exact Finset.sum_le_sum fun x _hx => habs x
      _ =
          (Fintype.card X : ℝ) *
            Real.sqrt (((1 : ℝ) / (Fintype.card X : ℝ)) / (Fintype.card I : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, u]
      _ = Real.sqrt ((Fintype.card X : ℝ) / (Fintype.card I : ℝ)) := by
            exact card_mul_sqrt_inv_card_div_eq_sqrt_card_div (X := X) (I := I)
  rcases exists_le_of_avg_le (fun anchor : I → A => l1DistanceToUniform (μ anchor))
      hexpected with
    ⟨anchor, hanchor⟩
  refine ⟨anchor, ?_⟩
  simpa [μ] using hanchor

/--
If a distribution weight `μ` is close to uniform in `l₁`, then every
`[0,1]`-valued test has expectation under `μ` at most its uniform expectation
plus that `l₁` distance.  This is the finite analytic step used in
Claim 7.3.1 of the paper.
-/
theorem weighted_sum_le_avg_add_l1DistanceToUniform
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (μ g : Ω → ℝ)
    (hg_nonneg : ∀ x : Ω, 0 ≤ g x)
    (hg_le_one : ∀ x : Ω, g x ≤ 1) :
    (∑ x : Ω, μ x * g x) ≤ Probability.avg g + l1DistanceToUniform μ := by
  classical
  let u : ℝ := (1 : ℝ) / (Fintype.card Ω : ℝ)
  have hdecomp :
      (∑ x : Ω, μ x * g x) =
        ∑ x : Ω, (u * g x + (μ x - u) * g x) := by
    apply Finset.sum_congr rfl
    intro x _hx
    ring
  have huniform :
      (∑ x : Ω, u * g x) = Probability.avg g := by
    unfold Probability.avg
    rw [← Finset.mul_sum]
    simp [u, div_eq_mul_inv, mul_comm]
  have hdiff :
      (∑ x : Ω, (μ x - u) * g x) ≤
        ∑ x : Ω, |μ x - u| := by
    apply Finset.sum_le_sum
    intro x _hx
    have hmul_abs :
        (μ x - u) * g x ≤ |μ x - u| * g x :=
      mul_le_mul_of_nonneg_right (le_abs_self (μ x - u)) (hg_nonneg x)
    have hmul_one :
        |μ x - u| * g x ≤ |μ x - u| * 1 :=
      mul_le_mul_of_nonneg_left (hg_le_one x) (abs_nonneg (μ x - u))
    nlinarith
  calc
    (∑ x : Ω, μ x * g x)
        = ∑ x : Ω, (u * g x + (μ x - u) * g x) := hdecomp
    _ = (∑ x : Ω, u * g x) + (∑ x : Ω, (μ x - u) * g x) := by
          rw [Finset.sum_add_distrib]
    _ ≤ Probability.avg g + l1DistanceToUniform μ := by
          unfold l1DistanceToUniform
          rw [huniform]
          have hdiff' :
              (∑ x : Ω, (μ x - u) * g x) ≤
                ∑ x : Ω, |μ x - (1 : ℝ) / (Fintype.card Ω : ℝ)| := by
            simpa [u] using hdiff
          nlinarith

/-- Uniformly averaging a function after a finite map equals weighting each
fiber value by the map's pushforward mass. -/
theorem avg_map_eq_sum_eventProb_fiber_mul
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    (f : A → B) (g : B → ℝ) :
    Probability.avg (fun a : A => g (f a)) =
      ∑ b : B, eventProb (fun a : A => f a = b) * g b := by
  classical
  let N : ℝ := Fintype.card A
  have hpoint :
      ∀ a : A,
        (∑ b : B, (if f a = b then (1 : ℝ) else 0) * g b) = g (f a) := by
    intro a
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _hb hb
      have hne : f a ≠ b := by
        intro h
        exact hb h.symm
      simp [hne]
    · intro hb
      simp at hb
  have hrhs :
      (∑ b : B, eventProb (fun a : A => f a = b) * g b) =
        (∑ b : B, ∑ a : A, (if f a = b then (1 : ℝ) else 0) * g b) / N := by
    calc
      (∑ b : B, eventProb (fun a : A => f a = b) * g b)
          =
            ∑ b : B,
              (∑ a : A, (if f a = b then (1 : ℝ) else 0) * g b) / N := by
              apply Finset.sum_congr rfl
              intro b _hb
              have heprob :
                  eventProb (fun a : A => f a = b) =
                    (∑ a : A, if f a = b then (1 : ℝ) else 0) / N := by
                unfold eventProb Probability.avg
                rw [show (Fintype.card A : ℝ) = N by rfl]
                congr 1
                apply Finset.sum_congr rfl
                intro a _ha
                by_cases h : f a = b <;> simp [h]
              rw [heprob]
              rw [← Finset.sum_mul]
              ring
      _ = (∑ b : B, ∑ a : A, (if f a = b then (1 : ℝ) else 0) * g b) / N := by
            rw [Finset.sum_div]
  calc
    Probability.avg (fun a : A => g (f a))
        = (∑ a : A, g (f a)) / N := by
          simp [Probability.avg, N]
    _ = (∑ a : A, ∑ b : B, (if f a = b then (1 : ℝ) else 0) * g b) / N := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _ha
          rw [hpoint]
    _ = (∑ b : B, ∑ a : A, (if f a = b then (1 : ℝ) else 0) * g b) / N := by
          rw [Finset.sum_comm]
    _ = ∑ b : B, eventProb (fun a : A => f a = b) * g b := hrhs.symm

/--
If the sampled point marginal is close to uniform, then an event depending on
that point and independent auxiliary randomness is controlled by the uniform
point probability plus the marginal `l₁` error.
-/
theorem eventProb_sampledPoint_prod_le_uniform_add_l1DistanceToUniform
    {Sample Point Aux : Type*}
    [Fintype Sample] [Nonempty Sample]
    [Fintype Point] [Nonempty Point] [DecidableEq Point]
    [Fintype Aux]
    (point : Sample → Point) (E : Point → Aux → Prop) :
    eventProb (fun sample : Sample × Aux => E (point sample.1) sample.2) ≤
      eventProb (fun sample : Point × Aux => E sample.1 sample.2) +
        l1DistanceToUniform
          (fun x : Point => eventProb (fun sample : Sample => point sample = x)) := by
  classical
  let μ : Point → ℝ :=
    fun x => eventProb (fun sample : Sample => point sample = x)
  let g : Point → ℝ :=
    fun x => eventProb (fun aux : Aux => E x aux)
  have hg_nonneg : ∀ x : Point, 0 ≤ g x := by
    intro x
    exact eventProb_nonneg _
  have hg_le_one : ∀ x : Point, g x ≤ 1 := by
    intro x
    exact eventProb_le_one _
  have hl1 := weighted_sum_le_avg_add_l1DistanceToUniform μ g hg_nonneg hg_le_one
  have hsample :
      eventProb (fun sample : Sample × Aux => E (point sample.1) sample.2) =
        ∑ x : Point, μ x * g x := by
    rw [eventProb_prod_eq_avg_right]
    change Probability.avg (fun sample : Sample => g (point sample)) =
      ∑ x : Point, μ x * g x
    exact avg_map_eq_sum_eventProb_fiber_mul point g
  have huniform :
      eventProb (fun sample : Point × Aux => E sample.1 sample.2) =
        Probability.avg g := by
    rw [eventProb_prod_eq_avg_right]
  simpa [hsample, huniform, μ, g] using hl1

/--
Lift a last-fiber probability bound through four pieces of product
randomness, ignoring the middle component.  This is the product-Fubini shape
used in Lemma 7.3 for the curve-reader outside-list event.
-/
theorem eventProb_prod_fourth_fiber_le
    {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty A] [Nonempty B] [Nonempty C]
    (E : A → B → D → Prop) {η : ℝ}
    (h : ∀ a b, eventProb (fun d : D => E a b d) ≤ η) :
    eventProb (fun sample : A × (B × (C × D)) =>
      E sample.1 sample.2.1 sample.2.2.2) ≤ η := by
  apply eventProb_prod_le_of_right_fiber_bound
  intro a
  apply eventProb_prod_le_of_right_fiber_bound
  intro b
  apply eventProb_prod_le_of_right_fiber_bound
  intro _c
  exact h a b

/-- Product probability is unchanged by adjoining an unused right coordinate. -/
theorem eventProb_prod_ignore_right
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (E : A → Prop) :
    eventProb (fun p : A × B => E p.1) = eventProb E := by
  classical
  rw [eventProb_prod_eq_avg_right]
  unfold eventProb Probability.avg
  have hB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  congr 1
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hE : E a
  · simp [hE, Finset.sum_const, nsmul_eq_mul, hB]
  · simp [hE]

/-- Product probability is unchanged by adjoining an unused last coordinate. -/
theorem eventProb_prod_rightAssoc_ignore_last_eq
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [Nonempty C]
    (E : A → B → Prop) :
    eventProb (fun sample : A × B × C => E sample.1 sample.2.1) =
      eventProb (fun sample : A × B => E sample.1 sample.2) := by
  classical
  let reassoc : A × (B × C) ≃ (A × B) × C :=
  {
    toFun := fun sample => ((sample.1, sample.2.1), sample.2.2)
    invFun := fun sample => (sample.1.1, (sample.1.2, sample.2))
    left_inv := by
      intro sample
      cases sample with
      | mk a rest =>
        cases rest
        rfl
    right_inv := by
      intro sample
      cases sample with
      | mk ab c =>
        cases ab
        rfl
  }
  calc
    eventProb (fun sample : A × B × C => E sample.1 sample.2.1) =
        eventProb (fun sample : (A × B) × C => E sample.1.1 sample.1.2) := by
          exact eventProb_equiv reassoc _ _ (by intro sample; rfl)
    _ = eventProb (fun sample : A × B => E sample.1 sample.2) := by
          exact eventProb_prod_ignore_right (B := C)
            (fun sample : A × B => E sample.1 sample.2)

/--
Finite subtraction form of the two-event union bound.

If every ideal event outcome is either an actual event outcome or belongs to a
bounded bad event, then the actual event keeps at least the ideal probability
minus the bad probability.
-/
theorem eventProb_ge_sub_of_event_imp_or
    {Ω : Type*} [Fintype Ω]
    {Ideal Actual Bad : Ω → Prop}
    (hcover : ∀ ω : Ω, Ideal ω → Actual ω ∨ Bad ω) :
    eventProb Ideal - eventProb Bad ≤ eventProb Actual := by
  have hmono : eventProb Ideal ≤ eventProb (fun ω : Ω => Actual ω ∨ Bad ω) :=
    eventProb_mono hcover
  have hor :
      eventProb (fun ω : Ω => Actual ω ∨ Bad ω) ≤
        eventProb Actual + eventProb Bad := by
    have h := eventProb_union3_le
      (Ω := Ω)
      (Bad := fun ω : Ω => Actual ω ∨ Bad ω)
      (A := Actual) (B := Bad) (C := fun _ω : Ω => False)
      (by
        intro ω hω
        rcases hω with hActual | hBad
        · exact Or.inl hActual
        · exact Or.inr (Or.inl hBad))
    simpa using h
  linarith

/-- Enumerate a finite set by `Fin L`, using a default value beyond its cardinality. -/
def finsetPaddedEnumerator {α : Type*} (s : Finset α) (L : ℕ) (default : α) :
    Fin L → α :=
  fun i =>
    if h : (i : ℕ) < s.card then
      (s.equivFin.symm ⟨i, h⟩).1
    else
      default

/-- A padded finite-set enumerator returns either an element of the set or the default. -/
theorem finsetPaddedEnumerator_mem_or_eq_default {α : Type*}
    (s : Finset α) {L : ℕ} (default : α) (i : Fin L) :
    finsetPaddedEnumerator s L default i ∈ s ∨
      finsetPaddedEnumerator s L default i = default := by
  classical
  unfold finsetPaddedEnumerator
  by_cases h : (i : ℕ) < s.card
  · simp [h]
  · simp [h]

/-- Every original finite-set element appears in any sufficiently long padded enumeration. -/
theorem finsetPaddedEnumerator_covers {α : Type*}
    (s : Finset α) {L : ℕ} (default : α)
    (hL : s.card ≤ L) {a : α} (ha : a ∈ s) :
    ∃ i : Fin L, finsetPaddedEnumerator s L default i = a := by
  classical
  let j : Fin s.card := s.equivFin ⟨a, ha⟩
  let i : Fin L := ⟨j, lt_of_lt_of_le j.isLt hL⟩
  refine ⟨i, ?_⟩
  have hi : ((i : Fin L) : ℕ) < s.card := by
    exact j.isLt
  have hji : (⟨(i : ℕ), hi⟩ : Fin s.card) = j := by
    rfl
  unfold finsetPaddedEnumerator
  simp [hi, i, j, hji]

/-- The maximum cardinality of a finite family of finite sets. -/
def finsetFamilyMaxCard {β α : Type*} [Fintype β] [Nonempty β]
    (s : β → Finset α) : ℕ :=
  let cards : Finset ℕ := (Finset.univ : Finset β).image fun b => (s b).card
  cards.max' (by
    rcases (inferInstance : Nonempty β) with ⟨b⟩
    exact ⟨(s b).card, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩)

/-- Each finite set in a finite family has cardinality at most the family maximum. -/
theorem finsetFamilyMaxCard_le {β α : Type*} [Fintype β] [Nonempty β]
    (s : β → Finset α) (b : β) :
    (s b).card ≤ finsetFamilyMaxCard s := by
  classical
  unfold finsetFamilyMaxCard
  let cards : Finset ℕ := (Finset.univ : Finset β).image fun b => (s b).card
  exact Finset.le_max' cards (s b).card
    (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)

/-- A pointwise real cardinality bound also bounds the finite family maximum. -/
theorem finsetFamilyMaxCard_cast_le {β α : Type*} [Fintype β] [Nonempty β]
    (s : β → Finset α) {η : ℝ}
    (hcard : ∀ b : β, ((s b).card : ℝ) ≤ η) :
    ((finsetFamilyMaxCard s : ℕ) : ℝ) ≤ η := by
  classical
  unfold finsetFamilyMaxCard
  let cards : Finset ℕ := (Finset.univ : Finset β).image fun b => (s b).card
  have hnonempty : cards.Nonempty := by
    rcases (inferInstance : Nonempty β) with ⟨b⟩
    exact ⟨(s b).card, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
  have hmem : cards.max' hnonempty ∈ cards := Finset.max'_mem cards hnonempty
  rcases Finset.mem_image.mp hmem with ⟨b, _hb, hbmax⟩
  rw [← hbmax]
  exact hcard b

/--
If every base event has at least one accepting index, sampling a uniform index
keeps at least a `1 / |I|` fraction of the base event.

This is the finite averaging step in Lemma 6.2 of the paper, where the
imaginary tester `T²` chooses a random local-list index.
-/
theorem eventProb_prod_ge_div_card_of_exists_index
    {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
    (E : Ω → Prop) (A : Ω → I → Prop)
    (hcover : ∀ ω, E ω → ∃ i, A ω i) :
    eventProb (fun sample : Ω × I => E sample.1 ∧ A sample.1 sample.2) ≥
      eventProb E / (Fintype.card I : ℝ) := by
  classical
  let cI : ℝ := Fintype.card I
  have hpoint :
      ∀ ω : Ω,
        (if E ω then (1 : ℝ) else 0) / cI ≤
          eventProb (fun i : I => E ω ∧ A ω i) := by
    intro ω
    by_cases hE : E ω
    · rcases hcover ω hE with ⟨i₀, hi₀⟩
      unfold eventProb Probability.avg
      have hterm_nonneg :
          ∀ i ∈ (Finset.univ : Finset I),
            0 ≤ if E ω ∧ A ω i then (1 : ℝ) else 0 := by
        intro i _hi
        by_cases h : E ω ∧ A ω i <;> simp [h]
      have hsingle :
          (1 : ℝ) ≤ ∑ i : I, if E ω ∧ A ω i then (1 : ℝ) else 0 := by
        have hle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ i₀)
        simpa [hE, hi₀] using hle
      simpa [hE, cI] using
        (div_le_div_of_nonneg_right hsingle (Nat.cast_nonneg (Fintype.card I)))
    · have hnonneg : 0 ≤ eventProb (fun i : I => E ω ∧ A ω i) :=
        eventProb_nonneg _
      simp [hE, cI]
  have havg :
      Probability.avg (fun ω : Ω => (if E ω then (1 : ℝ) else 0) / cI) ≤
        Probability.avg (fun ω : Ω => eventProb (fun i : I => E ω ∧ A ω i)) :=
    Probability.avg_le_avg' hpoint
  have hbase_div :
      Probability.avg (fun ω : Ω => (if E ω then (1 : ℝ) else 0) / cI) =
        eventProb E / cI := by
    unfold eventProb Probability.avg
    calc
      (∑ ω : Ω, (if E ω then (1 : ℝ) else 0) / cI) /
          (Fintype.card Ω : ℝ)
          = ((∑ ω : Ω, if E ω then (1 : ℝ) else 0) / cI) /
              (Fintype.card Ω : ℝ) := by
            simpa using
              (congrArg (fun x : ℝ => x / (Fintype.card Ω : ℝ))
                (Finset.sum_div (s := (Finset.univ : Finset Ω))
                  (f := fun ω : Ω => if E ω then (1 : ℝ) else 0) cI)).symm
      _ = ((∑ ω : Ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ)) /
          cI := by
            ring
  have hprod :
      eventProb (fun sample : Ω × I => E sample.1 ∧ A sample.1 sample.2) =
        Probability.avg (fun ω : Ω => eventProb (fun i : I => E ω ∧ A ω i)) := by
    rw [eventProb_prod_eq_avg_right]
  calc
    eventProb E / (Fintype.card I : ℝ) = eventProb E / cI := by simp [cI]
    _ = Probability.avg (fun ω : Ω => (if E ω then (1 : ℝ) else 0) / cI) :=
          hbase_div.symm
    _ ≤ Probability.avg (fun ω : Ω => eventProb (fun i : I => E ω ∧ A ω i)) := havg
    _ = eventProb (fun sample : Ω × I => E sample.1 ∧ A sample.1 sample.2) :=
          hprod.symm

/--
Four-factor product probability is unchanged by adjoining an unused last
coordinate after re-associating the product.
-/
theorem eventProb_prod_fourth_ignore_last_eq
    {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty D]
    (E : A → B → C → Prop) :
    eventProb (fun sample : A × (B × (C × D)) =>
      E sample.1 sample.2.1 sample.2.2.1) =
      eventProb (fun sample : (A × B) × C =>
        E sample.1.1 sample.1.2 sample.2) := by
  classical
  let reassoc : A × (B × (C × D)) ≃ ((A × B) × C) × D :=
  {
    toFun := fun sample => (((sample.1, sample.2.1), sample.2.2.1), sample.2.2.2)
    invFun := fun sample => (sample.1.1.1, (sample.1.1.2, (sample.1.2, sample.2)))
    left_inv := by
      intro sample
      cases sample with
      | mk a rest =>
        cases rest with
        | mk b rest2 =>
          cases rest2
          rfl
    right_inv := by
      intro sample
      cases sample with
      | mk abc d =>
        cases abc with
        | mk ab c =>
          cases ab
          rfl
  }
  have hreassoc :
      eventProb (fun sample : A × (B × (C × D)) =>
        E sample.1 sample.2.1 sample.2.2.1) =
        eventProb (fun sample : ((A × B) × C) × D =>
          E sample.1.1.1 sample.1.1.2 sample.1.2) := by
    exact eventProb_equiv reassoc _ _ (by intro sample; rfl)
  rw [hreassoc]
  exact eventProb_prod_ignore_right
    (A := (A × B) × C) (B := D)
    (fun sample : (A × B) × C => E sample.1.1 sample.1.2 sample.2)

/-! ## Directly Proved Finite Paper Ingredients -/

/--
Proposition 2.7 of the paper for the interpolating curves used by the reader:
restricting an ambient polynomial to the curve multiplies degree by at most
the curve degree.
-/
theorem proposition27_curveRestriction_totalDegree_le
    {F ι σ : Type*} [Field F] [DecidableEq ι] [DecidableEq σ]
    (nodes : Finset ι) (coord : ι → F) (point : ι → σ → F)
    (hcoord : Set.InjOn coord nodes) (Q : MvPolynomial σ F) :
    (ppcptoCurveRestriction nodes coord point Q).totalDegree ≤
      Q.totalDegree * (nodes.card - 1) := by
  exact ppcptoCurveRestriction_totalDegree_le nodes coord point hcoord Q

/--
Proposition 2.8 of the paper: the Lagrange-interpolated curve has coordinate
degree at most `nodes.card - 1` and passes through every prescribed node.
-/
theorem proposition28_curveInterpolation
    {F ι σ : Type*} [Field F] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → F) (point : ι → σ → F)
    (hcoord : Set.InjOn coord nodes) :
    (∀ s : σ,
      (ppcptoInterpolatingCoordinatePolynomial nodes coord point s).totalDegree ≤
        nodes.card - 1) ∧
      ∀ i : ι, i ∈ nodes →
        ppcptoInterpolatingCurve nodes coord point (coord i) = point i := by
  refine ⟨?_, ?_⟩
  · intro s
    exact ppcptoInterpolatingCoordinatePolynomial_totalDegree_le_pred_card
      nodes coord point hcoord s
  · intro i hi
    exact ppcptoInterpolatingCurve_eval_node nodes coord point hcoord hi

/--
Proposition 4.1 of the paper, event form: at every non-forced scalar, a
curve through fixed forced nodes and a uniform anchor has the uniform point
distribution.
-/
theorem proposition41_randomCurve_eventProb_eq
    {F σ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype σ] [DecidableEq σ]
    (fixedNodes : Finset F) (anchor t : F)
    (hanchor : anchor ∉ fixedNodes) (ht : t ∉ insert anchor fixedNodes)
    (fixedPoint : F → σ → F)
    (E : (σ → F) → Prop) [DecidablePred E] :
    eventProb (fun anchorPoint : σ → F =>
      E
        (ppcptoInterpolatingCurve (insert anchor fixedNodes) id
          (fun u : F => if u = anchor then anchorPoint else fixedPoint u) t)) =
      eventProb E := by
  exact PpcptoRandomCurve.randomAnchorCurve_eventProb_eq
    fixedNodes anchor t hanchor ht fixedPoint E

/--
Proposition 5.1(2) of the paper: every degree-`d` polynomial factors through
the binary powered-coordinate map with degree at most `m d*`.
-/
theorem proposition51_degreeReducingMapping_factor
    {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (d : ℕ) (Q : MvPolynomial σ F) (hQ : Q.totalDegree ≤ d) :
    ∃ Qstar : MvPolynomial (σ × Fin (degreeStar d)) F,
      Qstar.totalDegree ≤ Fintype.card σ * degreeStar d ∧
        ∀ x : σ → F,
          MvPolynomial.eval x Q =
            MvPolynomial.eval (ppcptoPowerEmbedding (K := F) (degreeStar d) x)
              Qstar := by
  rcases exists_ppcptoPowerLift_of_totalDegree_le (K := F) (σ := σ) d Q hQ with
    ⟨Qstar, hdeg, heval⟩
  refine ⟨Qstar, by simpa [degreeStar] using hdeg, ?_⟩
  intro x
  change MvPolynomial.eval x Q =
    MvPolynomial.eval (ppcptoPowerEmbedding (K := F) (ppcptoDegreeStar d) x) Qstar
  exact heval x

/--
Proposition 5.1(3) of the paper, evaluation form: the formal pullback is the
polynomial represented by composition with the powered-coordinate map.
-/
theorem proposition51_degreeReducingMapping_pullback_eval
    {F σ : Type*} [Field F] [DecidableEq σ]
    (d : ℕ) (Qstar : MvPolynomial (σ × Fin (degreeStar d)) F) (x : σ → F) :
    MvPolynomial.eval x (ppcptoPowerPullback (K := F) (degreeStar d) Qstar) =
      MvPolynomial.eval (ppcptoPowerEmbedding (K := F) (degreeStar d) x) Qstar := by
  exact eval_ppcptoPowerPullback (K := F) (σ := σ) (degreeStar d) Qstar x

/--
Proposition 5.1(3) of the paper, degree form: composing with the powered map
multiplies degree by at most `d`.
-/
theorem proposition51_degreeReducingMapping_pullback_totalDegree_le
    {F σ : Type*} [Field F] [DecidableEq σ]
    (d : ℕ) (Qstar : MvPolynomial (σ × Fin (degreeStar d)) F) :
    (ppcptoPowerPullback (K := F) (degreeStar d) Qstar).totalDegree ≤
      Qstar.totalDegree * d := by
  simpa [degreeStar] using
    ppcptoPowerPullback_totalDegree_le (K := F) (σ := σ) d Qstar

open PCP.MRLowDegree.ReedMuller
/--
The side conditions of the low-degree-test decoding certificate used by the paper-tight
Theorem 2 decoding statement, at a fixed pair of parameters `(m, d)`.

Each field is an independently stated hypothesis of the decoding certificate
`PCP.MRLowDegree.Section9.deterministicSpacePointNonzero_decodingCertificate_paperTight`
of the low-degree-test paper, not a consequence of anything proved in this file:

* `card_K`/`card_F` — the two numeric field-size floors (`2^48 ≤ |K|` and
  `2^20 · m · d ≤ |F|`) used in `PCP.MRLowDegree.Section9.Lemma91Boundaries` for the
  dependent-direction and cover-radius estimates;
* `patchedStable` — the Section 6 assumption that flat-canonical patching
  preserves the plane oracle's two-flat restriction stability, i.e. the paper's
  own consistency assumption on the auxiliary proof oracle.

They are bundled because the chain from `theorem2_decoding_largeAnswerTester_soundness_of_lt_one`
to `lemma73_balancedCurveReader_soundness` uses them at three different parameter
instantiations, and `patchedStable` alone is a sixteen-line binder.
The fourth hypothesis of the certificate, `PCP.MRLowDegree.formalMR21QuarticFieldBudget`, is
not bundled: it follows from `1 ≤ m` and `1 ≤ d` by
`PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos`.

`patchedStable` depends only on `d` (it quantifies over the ambient
dimension `m'` internally); `card_F` is the only field mentioning `m`. -/
structure PaperTightDecodingBudget {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ] (m d : ℕ) : Prop where
  /-- `2^48 ≤ |K|`, the subfield-size floor of the Section 9 cover argument. -/
  card_K : 281474976710656 ≤ Fintype.card K
  /-- `2^20 · m · d ≤ |F|`, the ambient-field regularity floor. -/
  card_F : 1048576 * m * d ≤ Fintype.card F
  /-- Section 6 flat-canonical patching preserves plane-oracle stability. -/
  patchedStable :
    ∀ {q : ℕ}, 2 ≤ q →
      ∀ {m' : ℕ}
        (s : PCP.MRLowDegree.SubfieldAffineFlat K F q m')
        (B' : ManifoldAmbient F m' → F)
        (A' : PCP.MRLowDegree.PlowDimPlanePointOracle K F m' d)
        (hdeg : ((2 * (q - 1) * d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d) s B' A' →
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d)
            (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
            (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
              (K := K) (F := F) (d0 := d) s B' hdeg)
            (PCP.MRLowDegree.Section6.planeOracleFlatOracle
              (K := K) (F := F) (d0 := d) s A')

open PCP.MRLowDegree.ReedMuller Codes.ReedMuller
open Probability in
/--
Paper-tight form of `theorem2_decoding_largeAnswerTester_soundness_of_lt_one`.

Same conclusion, with the field-size and geometric hypotheses of the low-degree-test
decoding certificate (`hK`, `hFreg`, `hPatchedStable`, `hfield`, and `hd : 1 ≤ d`) as
explicit hypotheses, so that
`PCP.MRLowDegree.Section9.deterministicSpacePointNonzero_decodingCertificate_paperTight`
applies.  That certificate gives decoding error `mrSubspacePointSoundnessConstant *
mrTheorem21DeltaLowerBoundPaper K F m d`, which is definitionally
`3 * largeAnswerTesterError K m d` (`hdecodeError_eq` in the proof), so the paper's `3ε`
is matched with no slack.

Combining the certificate with the general (view-indexed) `A : LowDegreeManifoldLDTOracle`
of the statement requires the Appendix-B Figure-8 representation derandomization step
(`exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization`), which costs an
extra `1 / |F|`.  The loss arises because the oracle type here is indexed by the sampled
chart `(z, y₁, y₂)`, which is more general than the subspace-indexed
`π : ℳ_{3,m,𝔽} → 𝒫_{3,d,𝔽}` of Section 3 of the paper, whose canonical row-echelon indexing
makes the derandomization unnecessary there.  The `1/|F|` is paid for **out of the
heavy-list threshold**: the candidate list `H` in the proof is built at `τ = δ - 1/|F|`
rather than at `δ`, and `PCP.MRAlmostLinear.lowDegreeHeavyList_shifted_card_le_two_div`
shows that the sharp Johnson/second-moment list bound `card * (τ² - d/|F|) ≤ τ - d/|F|`
(i.e. `card ≤ (4/3)/τ` under the Plotkin hypothesis, versus the rounded
`2/τ` of Proposition 2.3 of the paper) still meets the *displayed*
budget `Qs.card ≤ 2/δ` for the unshifted `δ`.  The `+1/|F|` of the
derandomization and the `-1/|F|` of the shifted threshold then cancel exactly,
landing on the paper's `δ + 3ε + (d+1)/|F|`.

The arithmetic that makes the shift affordable uses `δ < 1` and `1 ≤ d`
(both are hypotheses here); see `PCP.MRAlmostLinear.shiftedThreshold_budget_arith`.

`theorem2_decoding_largeAnswerTester_soundness_of_lt_one` is a corollary of this theorem
(it bundles `hK`/`hFreg`/`hPatchedStable` as `PaperTightDecodingBudget` and derives
`hfield`). -/
theorem theorem2_decoding_largeAnswerTester_soundness_of_lt_one_paperTight
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) (f : PpcptoPoint F m → F)
    (hK : 281474976710656 ≤ Fintype.card K)
    (hFreg : 1048576 * m * d ≤ Fintype.card F)
    (hPatchedStable :
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ {m' : ℕ}
          (s : PCP.MRLowDegree.SubfieldAffineFlat K F q m')
          (B' : ManifoldAmbient F m' → F)
          (A' : PCP.MRLowDegree.PlowDimPlanePointOracle K F m' d)
          (hdeg : ((2 * (q - 1) * d : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1),
          PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d) s B' A' →
            PlowDimPlaneOracleStableOnTwoFlatRestrictions
              (K := K) (F := F) (d0 := d)
              (PCP.MRLowDegree.SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
              (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
                (K := K) (F := F) (d0 := d) s B' hdeg)
              (PCP.MRLowDegree.Section6.planeOracleFlatOracle
                (K := K) (F := F) (d0 := d) s A'))
    (hfield : PCP.MRLowDegree.formalMR21QuarticFieldBudget K F m d)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_lt_one : δ < 1)
    (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        ∀ A : LowDegreeManifoldLDTOracle K F m d,
          eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
              largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
                f A sample ∧
                ppcptoPointMissesGlobalList f Qs sample.1) ≤
            δ + 3 * largeAnswerTesterError K m d +
              ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hcard_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 3) hm
  -- `δ > 0`: forced by `hd : 1 ≤ d` and `hδ`, since `F` is finite.
  have hδpos : 0 < δ := by
    have hxpos : (0 : ℝ) < (d : ℝ) / (Fintype.card F : ℝ) :=
      div_pos (by exact_mod_cast hd) hcard_pos
    have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) :=
      Real.sqrt_pos.mpr hxpos
    linarith
  -- Plotkin bound `d / |F| ≤ δ² / 4`, squaring `hδ`.
  have hplotkin : (d : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) :=
      Real.sqrt_nonneg _
    have hsq :
        (Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ))) ^ (2 : ℕ) =
          (d : ℝ) / (Fintype.card F : ℝ) :=
      Real.sq_sqrt (by positivity)
    nlinarith [hδ, hsqrt_nonneg]
  have hdeg_lt_one : (d : ℝ) / (Fintype.card F : ℝ) < 1 := by
    nlinarith [hplotkin, hδ_lt_one, hδpos]
  -- The canonical degree-`≤ d` heavy list for `f`, built at the *shifted*
  -- threshold `δ - 1/|F|` rather than at `δ`: by
  -- `PCP.MRAlmostLinear.lowDegreeHeavyList_shifted_card_le_two_div`
  -- the sharp Johnson list bound still meets the displayed budget `2 / δ` at
  -- the shifted threshold, which frees exactly `1/|F|` for the Figure-8
  -- representation derandomization below.
  have hu_le_e :
      (1 : ℝ) / (Fintype.card F : ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    gcongr
  have hu_le : (1 : ℝ) / (Fintype.card F : ℝ) ≤ δ ^ (2 : ℕ) / 4 :=
    le_trans hu_le_e hplotkin
  have hτ_pos : 0 < δ - 1 / (Fintype.card F : ℝ) :=
    shiftedThreshold_pos hδpos hδ_lt_one hu_le
  set H := lowDegreeHeavyListOfDegreeLtCard (K := F) (n := m) (d := d) f
      (δ - 1 / (Fintype.card F : ℝ)) hdeg_lt_one with hH_def
  have hcard : (H.candidates.card : ℝ) ≤ 2 / δ :=
    lowDegreeHeavyList_shifted_card_le_two_div (K := F) (n := m) (d := d)
      (B := f) hd hδpos hδ_lt_one hplotkin rfl H
  -- The paper-tight deterministic decoding certificate of the low-degree-test paper.
  have Dec0 :
      PCP.MRLowDegree.DeterministicSpacePointNonzeroDecodingCertificate K F m d
        (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d) :=
    PCP.MRLowDegree.Section9.deterministicSpacePointNonzero_decodingCertificate_paperTight
      (K := K) (F := F) (m := m) (d0 := d) hm hd hK hFreg hPatchedStable hfield
  -- The certificate's decoding error is *exactly* `3 * largeAnswerTesterError`.
  have hdecodeError_eq :
      mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d =
        3 * largeAnswerTesterError K m d := by
    have harg :
        (m : ℝ) * ((d : ℝ) / (Fintype.card F : ℝ)) =
          (((m * d : ℕ) : ℝ)) / (Fintype.card F : ℝ) := by
      push_cast; ring
    unfold mrSubspacePointSoundnessConstant mrPlanePointSoundnessConstant
      mrTheorem21DeltaLowerBoundPaper largeAnswerTesterError mrEighthRoot mrFourthRoot
    rw [harg]
    ring
  -- Promote the deterministic certificate to a general-oracle certificate via
  -- the Figure-8 derandomization step, at the cost of an extra `1 / |F|`.
  have Dec :
      ManifoldNonzeroDecodingCertificate K F m d
        (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d +
          1 / (Fintype.card F : ℝ)) := by
    refine ⟨fun B' A' => ?_⟩
    obtain ⟨A0, hA0⟩ :=
      exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization
        (K := K) (F := F) (m := m) (d0 := d) B' A' (∅ : Finset (MvPolynomial (Fin m) F))
    obtain ⟨P, hPdeg, hPdecode⟩ := Dec0.decodes B' A0
    refine ⟨P, hPdeg, ?_⟩
    have hraw :
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            manifoldNonzeroLDTAccepts (K := K) (F := F) (m := m) B' A' R) ≤
          eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
              deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B' A0 R) +
            1 / (Fintype.card F : ℝ) := by
      simpa [manifoldNonzeroOutsideListAcceptProb, manifoldNonzeroOutsideList,
        outsideLowDegreeList, deterministicSpacePointNonzeroOutsideListAcceptProb] using hA0
    linarith [hraw, hPdecode]
  refine ⟨H.candidates, H.degree_mem, hcard, ?_⟩
  intro A
  -- Convert the target's point-first sample space to the nonzero manifold
  -- sampler shape (a definitional/equivalence rewrite, `PCP.MRAlmostLinear.PointCertificate`).
  have hEq :
      eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
          largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d) f A sample ∧
            ppcptoPointMissesGlobalList f H.candidates sample.1) =
        manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) f A H.candidates := by
    unfold manifoldNonzeroOutsideListAcceptProb manifoldNonzeroOutsideList
    refine eventProb_equiv (theorem21PointFirstEquivNonzeroSample (K := K) (F := F) (m := m))
      _ _ ?_
    intro sample
    have hq :=
      manifoldNonzeroQuery_theorem21PointFirstToNonzeroSample (K := K) (F := F) (m := m) sample
    simp only [largeAnswerTesterAccepts, ppcptoPointMissesGlobalList, outsideLowDegreeList,
      theorem21PointFirstEquivNonzeroSample, Equiv.coe_fn_mk, hq]
  rw [hEq]
  have hbound :
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) f A H.candidates ≤
        (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d +
            1 / (Fintype.card F : ℝ)) +
          (δ - 1 / (Fintype.card F : ℝ)) +
            ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
    ManifoldNonzeroDecodingCertificate.outside_heavyList_accept_prob_le_of_patching
      (K := K) (F := F) (m := m) (d0 := d)
      f A H Dec
      (ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial (F := F) hm0 d)
      (D := d + 1) hτ_pos.le
      (fun P hPdeg =>
        ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_ne_lowDegree
          (F := F) hm0 d P hPdeg)
      (le_of_eq
        (ManifoldNonzeroDecodingCertificate.coordinatePowerPatchingPolynomial_totalDegree
          (F := F) hm0 d))
      (fun P hPdeg =>
        ManifoldNonzeroDecodingCertificate.lowDegree_totalDegree_le_succ
          (F := F) (d0 := d) P hPdeg)
  -- The `+ 1/|F|` paid by the Figure-8 representation derandomization and the
  -- `- 1/|F|` bought by the shifted heavy-list threshold cancel exactly, so
  -- the displayed collision term stays at the paper's `(d+1)/|F|`.
  rw [hdecodeError_eq] at hbound
  calc
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m) f A H.candidates ≤
        (3 * largeAnswerTesterError K m d + 1 / (Fintype.card F : ℝ)) +
            (δ - 1 / (Fintype.card F : ℝ)) +
              ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := hbound
    _ = δ + 3 * largeAnswerTesterError K m d +
          ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by ring

open PCP.MRLowDegree.ReedMuller
open Probability in
/--
Decoding statement behind Lemma 3.5 of the paper, in the regime `δ < 1`.

This is the oracle-independent list consequence obtained in the paper by
combining Theorem 2 (Decoding) of the low-degree-test paper, the Reed-Muller
heavy-list/Plotkin bound, the explained-point modification, and Schwartz-Zippel.
It is proved by reduction to
`theorem2_decoding_largeAnswerTester_soundness_of_lt_one_paperTight` below.

The statement carries that theorem's side conditions: `hd : 1 ≤ d` and the bundled
low-degree-test budget `PaperTightDecodingBudget K m d` (the `2^48 ≤ |K|` and
`2^20 · m · d ≤ |F|` field-size floors plus the Section 6 plane-oracle
patched-stability assumption).  These are not derivable from `hm : 3 ≤ m` and the `δ`
threshold alone.  The fourth side condition of the certificate,
`PCP.MRLowDegree.formalMR21QuarticFieldBudget`, is derivable and is discharged from
`hm`/`hd` via `PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos`.

Two facts make the paper's displayed constants come out exactly
(see the docstring of the paper-tight form for the full accounting):

* `3 * largeAnswerTesterError K m d` is *definitionally*
  `mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d`,
  the certificate's own decoding error;
* the extra `1/|F|` charged by the Appendix-B Figure-8 representation
  derandomization is paid for out of the heavy-list threshold (the candidate
  list is built at `δ - 1/|F|`, which still meets the displayed `2/δ` budget by
  the sharp Johnson bound `PCP.MRAlmostLinear.lowDegreeHeavyList_shifted_card_le_two_div`). -/
theorem theorem2_decoding_largeAnswerTester_soundness_of_lt_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) (f : PpcptoPoint F m → F)
    (hbudget : PaperTightDecodingBudget K m d)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_lt_one : δ < 1)
    (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        ∀ A : LowDegreeManifoldLDTOracle K F m d,
          eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
              largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
                f A sample ∧
                ppcptoPointMissesGlobalList f Qs sample.1) ≤
            δ + 3 * largeAnswerTesterError K m d +
              ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
  theorem2_decoding_largeAnswerTester_soundness_of_lt_one_paperTight
    (K := K) (F := F) (m := m) (d := d) hm hd f
    hbudget.card_K hbudget.card_F hbudget.patchedStable
    (PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos Fintype.card_pos Fintype.card_pos
      (le_trans (by norm_num) hm) hd)
    hδ_nonneg hδ_lt_one hδ

/--
Decoding statement behind Lemma 3.5 of the paper.

This is the oracle-independent list consequence obtained in the paper by
combining Theorem 2 (Decoding) of the low-degree-test paper, the Reed-Muller
heavy-list/Plotkin bound, the explained-point modification, and Schwartz-Zippel.
The later lemmas use it as a proved theorem, not as a hypothesis.

The regime `δ < 1` is `theorem2_decoding_largeAnswerTester_soundness_of_lt_one`; the
complementary regime `δ ≥ 1` is proved directly here, since every event has
probability at most `1 ≤ δ`.  The `hd`/`hbudget` hypotheses are exactly what
the case `δ < 1` needs; the case `δ ≥ 1` uses neither.
-/
theorem theorem2_decoding_largeAnswerTester_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) (f : PpcptoPoint F m → F)
    (hbudget : PaperTightDecodingBudget K m d)
    {δ : ℝ} (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        ∀ A : LowDegreeManifoldLDTOracle K F m d,
          eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
              largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
                f A sample ∧
                ppcptoPointMissesGlobalList f Qs sample.1) ≤
            δ + 3 * largeAnswerTesterError K m d +
              ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · -- `δ ≥ 1`: every finite event has probability at most `1 ≤ δ`, so the
    -- empty candidate list trivially witnesses the bound.
    have hδpos : 0 < δ := lt_of_lt_of_le one_pos hδ1
    refine ⟨∅, by simp, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
    intro A
    have hraw :
        eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
            largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
              f A sample ∧
              ppcptoPointMissesGlobalList f (∅ : Finset (MvPolynomial (Fin m) F))
                sample.1) ≤ 1 :=
      eventProb_le_one _
    have hε : 0 ≤ 3 * largeAnswerTesterError K m d := by
      have := largeAnswerTesterError_nonneg K m d
      linarith
    have hcol : 0 ≤ ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by positivity
    linarith
  · -- `δ < 1`: delegated to the decoding statement above.
    simp only [not_le] at hδ1
    have hδnn : 0 ≤ δ := le_trans (by positivity) hδ
    exact
      theorem2_decoding_largeAnswerTester_soundness_of_lt_one
        (K := K) (F := F) (m := m) (d := d) hm hd f hbudget hδnn hδ1 hδ

/--
Lemma 3.5 of the paper, in the oracle-independent list form used by the
later reader soundness argument.
-/
theorem lemma35_largeAnswerTester_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) (f : PpcptoPoint F m → F)
    (hbudget : PaperTightDecodingBudget K m d)
    {δ : ℝ} (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) ∧
        ((Qs.card : ℝ) ≤ 2 / δ) ∧
        ∀ A : LowDegreeManifoldLDTOracle K F m d,
          eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
              largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
                f A sample ∧
                ppcptoPointMissesGlobalList f Qs sample.1) ≤
            δ + 3 * largeAnswerTesterError K m d +
              ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  exact theorem2_decoding_largeAnswerTester_soundness
    (K := K) (F := F) (m := m) (d := d) hm hd f hbudget hδ

/--
Raw finite assembly for Lemma 4.3 of the paper before the paper's numerical
absorption of the two extra terms.  This is the formal version of the proof's
`(*)` plus `(**)` union bound.
-/
theorem lemma43_largeAnswerReader_soundness_raw
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d k : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hbudget : PaperTightDecodingBudget K m d)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    {δ : ℝ}
    (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ) :
    ∀ O : LargeAnswerReaderOracle K F m d k,
      ∃ Qs : Finset (MvPolynomial (Fin m) F),
        (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) ∧
          ((Qs.card : ℝ) ≤ 2 / δ) ∧
          ∀ input : Fin k → PpcptoPoint F m,
            eventProb (fun rand : LargeAnswerReaderRand K F m (scalars := scalars) =>
              largeAnswerReaderAccepts (K := K) (F := F) (m := m) (d := d)
                  scalars O input rand ∧
                ppcptoTupleOutputMissesGlobalList
                  (largeAnswerReaderOutput (K := K) (F := F) (m := m) (d := d)
                    scalars O input rand) Qs input) ≤
              (δ + 3 * largeAnswerTesterError K m d +
                  ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) +
                (Qs.card : ℝ) *
                  (((k * d : ℕ) : ℝ) /
                    (((Fintype.card F - k : ℕ) : ℝ))) := by
  classical
  intro O
  rcases lemma35_largeAnswerTester_soundness
      (K := K) (F := F) (m := m) (d := d)
      hm hd O.pointOracle hbudget hδ with
    ⟨Qs, hQdeg, hQcard, hpointSound⟩
  refine ⟨Qs, hQdeg, hQcard, ?_⟩
  intro input
  let Bad : LargeAnswerReaderRand K F m (scalars := scalars) → Prop :=
    fun rand =>
      largeAnswerReaderAccepts (K := K) (F := F) (m := m) (d := d)
          scalars O input rand ∧
        ppcptoTupleOutputMissesGlobalList
          (largeAnswerReaderOutput (K := K) (F := F) (m := m) (d := d)
            scalars O input rand) Qs input
  let PointBad : LargeAnswerReaderRand K F m (scalars := scalars) → Prop :=
    fun rand =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
          O.pointOracle O.testerOracle
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input rand, rand.2.2) ∧
        ppcptoPointMissesGlobalList O.pointOracle Qs
          (largeAnswerReaderCheckPoint (K := K) (F := F) (m := m)
            scalars input rand)
  let Collision : LargeAnswerReaderRand K F m (scalars := scalars) → Prop :=
    fun rand =>
      ∃ Q : MvPolynomial (Fin m) F, Q ∈ Qs ∧
        O.curveOracle.poly (ppcptoTupleNodePoint input rand.1) ≠
          ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
            (ppcptoTupleNodePoint input rand.1) Q ∧
        MvPolynomial.eval rand.2.1.1
            (O.curveOracle.poly (ppcptoTupleNodePoint input rand.1)) =
          MvPolynomial.eval rand.2.1.1
            (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1))) scalars
              (ppcptoTupleNodePoint input rand.1) Q)
  have hcover :
      ∀ rand : LargeAnswerReaderRand K F m (scalars := scalars),
        Bad rand → PointBad rand ∨ Collision rand ∨ False := by
    intro rand hbad
    rcases hbad with ⟨haccept, hmiss⟩
    rcases
        largeAnswerReaderAccepts_misses_imp_pointMiss_or_curveCollision
          (K := K) (F := F) (m := m) (d := d) (k := k)
          scalars hscalars O input rand Qs ⟨haccept, hmiss⟩ with
      hpoint | hcollision
    · left
      refine ⟨?_, hpoint⟩
      simpa [largeAnswerReaderAccepts, largeAnswerReaderCheckPoint]
        using haccept.1
    · exact Or.inr (Or.inl hcollision)
  have hpoint :
      eventProb PointBad ≤
        δ + 3 * largeAnswerTesterError K m d +
          ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
    calc
      eventProb PointBad =
          eventProb (fun sample : PpcptoPoint F m × LargeAnswerTesterRand K F m =>
            largeAnswerTesterAccepts (K := K) (F := F) (m := m) (d := d)
                O.pointOracle O.testerOracle sample ∧
              ppcptoPointMissesGlobalList O.pointOracle Qs sample.1) := by
            simpa [PointBad] using
              largeAnswerReader_pointCheck_eventProb_eq
                (K := K) (F := F) (m := m) (d := d) (k := k)
                scalars hscalars O.pointOracle O.testerOracle input Qs
      _ ≤ δ + 3 * largeAnswerTesterError K m d +
          ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) :=
            hpointSound O.testerOracle
  have hcollision :
      eventProb Collision ≤
        (Qs.card : ℝ) *
          (((k * d : ℕ) : ℝ) /
            (((Fintype.card F - k : ℕ) : ℝ))) := by
    simpa [Collision] using
      largeAnswerReader_curveCollision_eventProb_le
        (K := K) (F := F) (m := m) (d := d) (k := k)
        scalars hscalars O input Qs hQdeg
  have hfalse :
      eventProb (fun _rand : LargeAnswerReaderRand K F m (scalars := scalars) =>
        False) ≤ (0 : ℝ) := by
    simp
  have hmain :=
    eventProb_union3_le_of_bounds
      (Ω := LargeAnswerReaderRand K F m (scalars := scalars))
      (Bad := Bad) (A := PointBad) (B := Collision) (C := fun _ => False)
      hcover hpoint hcollision hfalse
  simpa [Bad, add_assoc] using hmain

/--
Lemma 4.3 of the paper.  The large-answer low-degree reader has an
oracle-dependent list of degree-`d` candidates explaining every accepted tuple
output except for the displayed curve-aggregation error.
-/
theorem lemma43_largeAnswerReader_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d k : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d)
    (hbudget : PaperTightDecodingBudget K m d)
    (hk_card : k ≤ Fintype.card F / 2)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    {δ : ℝ}
    (hδ : 2 * Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) ≤ δ) :
    ∀ O : LargeAnswerReaderOracle K F m d k,
      ∃ Qs : Finset (MvPolynomial (Fin m) F),
        (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs → Q.totalDegree ≤ d) ∧
          ((Qs.card : ℝ) ≤ 2 / δ) ∧
          ∀ input : Fin k → PpcptoPoint F m,
            eventProb (fun rand : LargeAnswerReaderRand K F m (scalars := scalars) =>
              largeAnswerReaderAccepts (K := K) (F := F) (m := m) (d := d)
                  scalars O input rand ∧
                ppcptoTupleOutputMissesGlobalList
                  (largeAnswerReaderOutput (K := K) (F := F) (m := m) (d := d)
                    scalars O input rand) Qs input) ≤
              δ + largeAnswerReaderError K m d k := by
  classical
  intro O
  rcases lemma43_largeAnswerReader_soundness_raw
      (K := K) (F := F) (m := m) (d := d) (k := k)
      hm hd hbudget scalars hscalars hδ O with
    ⟨Qs, hQdeg, hQcard, hraw⟩
  refine ⟨Qs, hQdeg, hQcard, ?_⟩
  intro input
  by_cases htrivial : 1 ≤ δ + largeAnswerReaderError K m d k
  · exact (eventProb_le_one _).trans htrivial
  · have htarget_lt_one : δ + largeAnswerReaderError K m d k < 1 :=
      lt_of_not_ge htrivial
    have hreader_nonneg : 0 ≤ largeAnswerReaderError K m d k :=
      largeAnswerReaderError_nonneg K m d k
    have hδ_lt_one : δ < 1 := by
      nlinarith
    let x : ℝ := (d : ℝ) / (Fintype.card F : ℝ)
    have hcard_pos : 0 < (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
    have hx_nonneg : 0 ≤ x := by
      exact div_nonneg (Nat.cast_nonneg _) hcard_pos.le
    have hsqrt_lt_half : Real.sqrt x < (1 : ℝ) / 2 := by
      have hsqrt_bound : 2 * Real.sqrt x ≤ δ := by
        simpa [x] using hδ
      nlinarith [hsqrt_bound, hδ_lt_one]
    have hx_lt_one : x < 1 := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hs_sq : (Real.sqrt x) ^ (2 : ℕ) = x := Real.sq_sqrt hx_nonneg
      have hs_sq_lt : (Real.sqrt x) ^ (2 : ℕ) < ((1 : ℝ) / 2) ^ (2 : ℕ) := by
        nlinarith [hsqrt_nonneg, hsqrt_lt_half]
      rw [hs_sq] at hs_sq_lt
      norm_num at hs_sq_lt
      nlinarith
    have htail :
        (((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
          largeAnswerTesterError K m d :=
      largeAnswerTesterError_absorbs_degree_tail_of_ratio_le_one
        (K := K) (F := F) hm hd (by
          simpa [x] using le_of_lt hx_lt_one)
    have hcollision :
        (Qs.card : ℝ) *
            ((((k * d : ℕ) : ℝ) /
              (((Fintype.card F - k : ℕ) : ℝ)))) ≤
          (k : ℝ) * 2 *
            Real.sqrt ((d : ℝ) / (Fintype.card F : ℝ)) :=
      largeAnswerReader_collision_term_le
        (F := F) (d := d) (k := k) (q := Qs.card)
        hd hk_card hδ hQcard
    exact (hraw input).trans (by
      unfold largeAnswerReaderError
      nlinarith [htail, hcollision])

/--
Lemma 5.3 of the paper.  The small-dimension low-degree reader has a
reader-oracle-dependent list of global candidates explaining every accepted
output except for the displayed error.
-/
theorem lemma53_smallDimensionReader_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d k : ℕ} (hm : 1 ≤ m) (hd : 4 ≤ d)
    (hbudget : PaperTightDecodingBudget K (m * degreeStar d) (m * degreeStar d))
    (hk_card : k ≤ Fintype.card F / 2)
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    {δ : ℝ}
    (hδ : smallDimensionReaderThreshold F m d ≤ δ) :
    ∀ O : SmallDimensionReaderOracle K F m d k,
      ∃ Qs : Finset (MvPolynomial (Fin m) F),
        (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs →
          Q.totalDegree ≤ smallDimensionReaderDegree m d) ∧
          ((Qs.card : ℝ) ≤ 2 / δ) ∧
          ∀ input : Fin k → PpcptoPoint F m,
            eventProb (fun rand : SmallDimensionReaderRand K F m d (scalars := scalars) =>
              smallDimensionReaderAccepts (K := K) (F := F) (m := m) (d := d)
                  scalars O input rand ∧
                ppcptoTupleOutputMissesGlobalList
                  (smallDimensionReaderOutput (K := K) (F := F) (m := m) (d := d)
                    scalars O input rand) Qs input) ≤
              δ + smallDimensionReaderError K m d k := by
  classical
  have hlargeDim : 3 ≤ m * degreeStar d :=
    three_le_mul_degreeStar_of_pos_of_four_le hm hd
  have hlargeDegree : 1 ≤ m * degreeStar d := by
    nlinarith [hm, three_le_degreeStar_of_four_le hd]
  have hδLarge :
      2 * Real.sqrt (((m * degreeStar d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤ δ := by
    simpa [smallDimensionReaderThreshold] using hδ
  intro O
  rcases lemma43_largeAnswerReader_soundness
      (K := K) (F := F) (m := m * degreeStar d) (d := m * degreeStar d)
      (k := k) hlargeDim hlargeDegree hbudget hk_card scalars hscalars hδLarge
      O.largeOracle with
    ⟨Qstars, hQstarsDeg, hQstarsCard, hQstarsSound⟩
  let Qs : Finset (MvPolynomial (Fin m) F) :=
    Qstars.image (ppcptoPowerPullbackFin m d)
  refine ⟨Qs, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨Qstar, hQstar, rfl⟩
    calc
      (ppcptoPowerPullbackFin m d Qstar).totalDegree
          ≤ Qstar.totalDegree * d :=
            ppcptoPowerPullbackFin_totalDegree_le m d Qstar
      _ ≤ (m * degreeStar d) * d := by
            exact Nat.mul_le_mul_right d (hQstarsDeg Qstar hQstar)
      _ = smallDimensionReaderDegree m d := by
            rfl
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hQstarsCard
  · intro input
    have hlarge :=
      hQstarsSound (smallDimensionPoweredInput (F := F) (m := m) (d := d) input)
    have hsubset :
        ∀ rand : SmallDimensionReaderRand K F m d (scalars := scalars),
          (smallDimensionReaderAccepts (K := K) (F := F) (m := m) (d := d)
              scalars O input rand ∧
            ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := m) (d := d)
                scalars O input rand) Qs input) →
          (largeAnswerReaderAccepts (K := K) (F := F)
              (m := m * degreeStar d) (d := m * degreeStar d)
              scalars O.largeOracle
              (smallDimensionPoweredInput (F := F) (m := m) (d := d) input) rand ∧
            ppcptoTupleOutputMissesGlobalList
              (largeAnswerReaderOutput (K := K) (F := F)
                (m := m * degreeStar d) (d := m * degreeStar d)
                scalars O.largeOracle
                (smallDimensionPoweredInput (F := F) (m := m) (d := d) input) rand)
              Qstars
              (smallDimensionPoweredInput (F := F) (m := m) (d := d) input)) := by
      intro rand hbad
      rcases hbad with ⟨haccept, hmiss⟩
      refine ⟨?_, ?_⟩
      · simpa [smallDimensionReaderAccepts, degreeStar] using haccept
      · intro Qstar hQstar
        have hQmem : ppcptoPowerPullbackFin m d Qstar ∈ Qs :=
          Finset.mem_image.mpr ⟨Qstar, hQstar, rfl⟩
        rcases hmiss (ppcptoPowerPullbackFin m d Qstar) hQmem with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        intro heq
        exact hj (by
          calc
            smallDimensionReaderOutput (K := K) (F := F) (m := m) (d := d)
                (k := k) scalars O input rand j
                =
                  largeAnswerReaderOutput (K := K) (F := F)
                    (m := m * ppcptoDegreeStar d) (d := m * ppcptoDegreeStar d)
                    (k := k) scalars O.largeOracle
                    (smallDimensionPoweredInput (F := F) (m := m) (d := d) input) rand j := by
                    rfl
            _ =
                  MvPolynomial.eval
                    (smallDimensionPoweredInput (F := F) (m := m) (d := d) input j)
                    Qstar := heq
            _ =
                  MvPolynomial.eval (input j)
                    (ppcptoPowerPullbackFin m d Qstar) := by
                    exact (eval_ppcptoPowerPullbackFin m d Qstar (input j)).symm)
    exact (eventProb_mono hsubset).trans (by
      convert hlarge using 1
      · rfl
      · simp [smallDimensionReaderError, largeAnswerReaderError, degreeStar])

/--
Lemma 6.2's per-subspace local list, obtained by applying Lemma 5.3 with
`m = 3`, `k = 1`, and `δ_reader = δ/3`, then normalizing the displayed degree,
size, and error terms.
-/
theorem lemma62_subspaceReader_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 4 ≤ d)
    (hbudgetReader : PaperTightDecodingBudget K (3 * degreeStar d) (3 * degreeStar d))
    (readerScalars : Fin 2 → F) (hreaderScalars : Function.Injective readerScalars)
    {δ : ℝ}
    (hδ :
      3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ)
    (hnontrivial : δ + finalTesterErrorForDegree K m d < 1) :
    ∀ O : FinalTesterOracle K F m d readerScalars,
      ∀ view : ManifoldLDTView K F m,
        ∃ Qs : Finset (MvPolynomial (Fin 3) F),
          (∀ Q : MvPolynomial (Fin 3) F, Q ∈ Qs →
            Q.totalDegree ≤ readerPolynomialDegree d) ∧
            ((Qs.card : ℝ) ≤ 6 / δ) ∧
            ∀ localPoint : PpcptoPoint F 3,
              eventProb (fun rand :
                  SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
                  smallDimensionReaderAccepts (K := K) (F := F) (m := 3) (d := d)
                      (k := 1) readerScalars (O.subspaceReader view)
                      (fun _ : Fin 1 => localPoint) rand ∧
                    ppcptoTupleOutputMissesGlobalList
                      (smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
                        (k := 1) readerScalars (O.subspaceReader view)
                        (fun _ : Fin 1 => localPoint) rand)
                      Qs (fun _ : Fin 1 => localPoint)) ≤
                δ / 3 +
                  5 * largeAnswerTesterError K (3 * degreeStar d) (3 * degreeStar d) := by
  classical
  intro O view
  have hreaderThreshold : smallDimensionReaderThreshold F 3 d ≤ δ / 3 :=
    lemma62_readerThreshold K hm hd hδ hnontrivial
  have hratioD :
      ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
    lemma62_readerPolynomialDegree_ratio_le_one K hm hδ hnontrivial
  have hreaderError :
      smallDimensionReaderError K 3 d 1 ≤
        5 * largeAnswerTesterError K (3 * degreeStar d) (3 * degreeStar d) :=
    lemma62_smallDimensionReaderError_le_five_largeAnswerTesterError
      (K := K) (F := F) (d := d) (by omega) hratioD
  have hk_card : 1 ≤ Fintype.card F / 2 := by
    have hcard :
        Fintype.card (Fin 2) ≤ Fintype.card F :=
      Fintype.card_le_of_injective readerScalars hreaderScalars
    simp at hcard
    omega
  rcases lemma53_smallDimensionReader_soundness
      (K := K) (F := F) (m := 3) (d := d) (k := 1)
      (by norm_num : 1 ≤ (3 : ℕ)) hd hbudgetReader hk_card
      readerScalars hreaderScalars (δ := δ / 3)
      hreaderThreshold (O.subspaceReader view) with
    ⟨Qs, hQdeg, hQcard, hsound⟩
  refine ⟨Qs, ?_, ?_, ?_⟩
  · intro Q hQ
    simpa [smallDimensionReaderDegree, readerPolynomialDegree] using hQdeg Q hQ
  · calc
      (Qs.card : ℝ) ≤ 2 / (δ / 3) := hQcard
      _ = 6 / δ := by ring
  · intro localPoint
    exact (hsound (fun _ : Fin 1 => localPoint)).trans (by
      nlinarith [hreaderError])

/--
Deterministic comparison used in Lemma 6.2 of the paper.

Once a chosen local polynomial agrees with the final tester's reader output at
the sampled local point, any accepting final-tester sample is an accepting
sample for the large-answer tester whose manifold oracle is that chosen local
polynomial family.
-/
theorem finalTesterAccepts_imp_largeAnswerTesterAccepts_of_readerOutput_eq_oracleEval
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    {m d : ℕ}
    (readerScalars : Fin 2 → F) (f : PpcptoPoint F m → F)
    (O : FinalTesterOracle K F m d readerScalars)
    (A : LowDegreeManifoldLDTOracle K F m (readerPolynomialDegree d))
    (sample : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars))
    (houtput :
      smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
          (k := 1) readerScalars
          (finalTesterSubspaceReader (K := K) (F := F) O sample)
          (finalTesterReaderInput (K := K) (F := F) sample)
          sample.2.2 0 =
        MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample)
          (A (finalTesterView (K := K) (F := F) sample)))
    (hfinal : finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
      readerScalars f O sample) :
    largeAnswerTesterAccepts (K := K) (F := F) (m := m)
      (d := readerPolynomialDegree d) f A (sample.1, sample.2.1) := by
  rcases hfinal with ⟨_hreader, hvalue⟩
  have houtput' :
      smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
          (k := 1) readerScalars
          (O.subspaceReader (manifoldNonzeroView (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1))))
          (fun _ : Fin 1 =>
            manifoldNonzeroParam (K := K) (F := F) (m := m)
              (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)))
          sample.2.2 0 =
        MvPolynomial.eval
          (manifoldNonzeroParam (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)))
          (A (manifoldNonzeroView (K := K) (F := F) (m := m)
            (theorem21PointFirstToNonzeroSample (K := K) (F := F) (sample.1, sample.2.1)))) := by
    change smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
        (k := 1) readerScalars
        (finalTesterSubspaceReader (K := K) (F := F) O sample)
        (finalTesterReaderInput (K := K) (F := F) sample)
        sample.2.2 0 =
      MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample)
        (A (finalTesterView (K := K) (F := F) sample))
    exact houtput
  unfold largeAnswerTesterAccepts manifoldNonzeroLDTAccepts manifoldNonzeroOracleValue
  simpa using houtput'.symm.trans hvalue

/--
The first probability-lifting step in Lemma 6.2 of the paper.

If every fixed sampled view and local point has small-dimension-reader
outside-list probability at most `η`, then the same outside-list event,
intersected with final-tester acceptance, has probability at most `η` over the
full final-tester randomness.
-/
theorem finalTester_localListMiss_eventProb_le
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (readerScalars : Fin 2 → F) (f : PpcptoPoint F m → F)
    (O : FinalTesterOracle K F m d readerScalars)
    (localList : ManifoldLDTView K F m → Finset (MvPolynomial (Fin 3) F))
    {η : ℝ}
    (hlocalSound :
      ∀ (view : ManifoldLDTView K F m) (localPoint : PpcptoPoint F 3),
        eventProb (fun rand :
            SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
            smallDimensionReaderAccepts (K := K) (F := F) (m := 3)
                (d := d) (k := 1) readerScalars (O.subspaceReader view)
                (fun _ : Fin 1 => localPoint) rand ∧
              ppcptoTupleOutputMissesGlobalList
                (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                  (d := d) (k := 1) readerScalars (O.subspaceReader view)
                  (fun _ : Fin 1 => localPoint) rand)
                (localList view) (fun _ : Fin 1 => localPoint)) ≤ η) :
    eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
          ppcptoTupleOutputMissesGlobalList
            (smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
              (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample)
              (finalTesterReaderInput (K := K) (F := F) sample)
              sample.2.2)
            (localList (finalTesterView (K := K) (F := F) sample))
            (finalTesterReaderInput (K := K) (F := F) sample)) ≤ η := by
  classical
  let ReaderRand := SmallDimensionReaderRand K F 3 d (scalars := readerScalars)
  let E : PpcptoPoint F m → Theorem21PointRand K F m → ReaderRand → Prop :=
    fun x pointRand readerRand =>
      let sample : PpcptoPoint F m × Theorem21PointRand K F m × ReaderRand :=
        (x, pointRand, readerRand)
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
        ppcptoTupleOutputMissesGlobalList
          (smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
            (k := 1) readerScalars
            (finalTesterSubspaceReader (K := K) (F := F) O sample)
            (finalTesterReaderInput (K := K) (F := F) sample)
            readerRand)
          (localList (finalTesterView (K := K) (F := F) sample))
          (finalTesterReaderInput (K := K) (F := F) sample)
  change eventProb (fun sample : PpcptoPoint F m ×
      (Theorem21PointRand K F m × ReaderRand) =>
      E sample.1 sample.2.1 sample.2.2) ≤ η
  have : Nonempty (Theorem21PointRand K F m) :=
    ⟨{ t₀ := 1, y₁ := 0, y₂ := 0, t₁ := 0, t₂ := 0 }⟩
  apply eventProb_prod_rightAssoc_le_of_last_fiber_bound
  intro x pointRand
  let ldtSample := theorem21PointFirstToNonzeroSample (K := K) (F := F) (x, pointRand)
  let view := manifoldNonzeroView (K := K) (F := F) (m := m) ldtSample
  let localPoint := manifoldNonzeroParam (K := K) (F := F) (m := m) ldtSample
  refine (eventProb_mono ?_).trans (hlocalSound view localPoint)
  intro readerRand hbad
  rcases hbad with ⟨hfinal, hmiss⟩
  rcases hfinal with ⟨hsmall, _hvalue⟩
  refine ⟨?_, ?_⟩
  · simpa [E, view, localPoint, ldtSample, finalTesterAccepts, finalTesterView,
      finalTesterLocalPoint, finalTesterSubspaceReader, finalTesterReaderInput,
      finalTesterNonzeroSample] using hsmall
  · change ppcptoTupleOutputMissesGlobalList
      (smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
        (k := 1) readerScalars (O.subspaceReader view)
        (finalTesterReaderInput (K := K) (F := F) (x, pointRand, readerRand)) readerRand)
      (localList view)
      (finalTesterReaderInput (K := K) (F := F) (x, pointRand, readerRand))
    simpa [E, view, localPoint, ldtSample, finalTesterView, finalTesterLocalPoint,
      finalTesterSubspaceReader, finalTesterReaderInput, finalTesterNonzeroSample]
      using hmiss

/--
The `T` to `T¹` loss step in Lemma 6.2 of the paper.

Adding the check that the small-dimension-reader output is explained by the
local list can reduce the global-bad accepting probability by at most the
already bounded local-list miss probability.
-/
theorem finalTester_localListExplained_globalMiss_eventProb_ge_sub
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (readerScalars : Fin 2 → F) (f : PpcptoPoint F m → F)
    (O : FinalTesterOracle K F m d readerScalars)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (localList : ManifoldLDTView K F m → Finset (MvPolynomial (Fin 3) F))
    {η : ℝ}
    (hmiss :
      eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
          SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
            readerScalars f O sample ∧
            ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                (d := d) (k := 1) readerScalars
                (finalTesterSubspaceReader (K := K) (F := F) O sample)
                (finalTesterReaderInput (K := K) (F := F) sample)
                sample.2.2)
              (localList (finalTesterView (K := K) (F := F) sample))
              (finalTesterReaderInput (K := K) (F := F) sample)) ≤ η) :
    eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
          ppcptoPointMissesGlobalList f Qs sample.1) - η ≤
      eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
          ¬ ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                (d := d) (k := 1) readerScalars
                (finalTesterSubspaceReader (K := K) (F := F) O sample)
                (finalTesterReaderInput (K := K) (F := F) sample)
                sample.2.2)
              (localList (finalTesterView (K := K) (F := F) sample))
              (finalTesterReaderInput (K := K) (F := F) sample) ∧
          ppcptoPointMissesGlobalList f Qs sample.1) := by
  classical
  let LocalMiss : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars) → Prop :=
    fun sample =>
      ppcptoTupleOutputMissesGlobalList
        (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
          (d := d) (k := 1) readerScalars
          (finalTesterSubspaceReader (K := K) (F := F) O sample)
          (finalTesterReaderInput (K := K) (F := F) sample)
          sample.2.2)
        (localList (finalTesterView (K := K) (F := F) sample))
        (finalTesterReaderInput (K := K) (F := F) sample)
  let TBad : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars) → Prop :=
    fun sample =>
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
        readerScalars f O sample ∧ ppcptoPointMissesGlobalList f Qs sample.1
  let T1Bad : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars) → Prop :=
    fun sample =>
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
        readerScalars f O sample ∧ ¬ LocalMiss sample ∧
        ppcptoPointMissesGlobalList f Qs sample.1
  let RejectsT1 : PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars) → Prop :=
    fun sample =>
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
        readerScalars f O sample ∧ LocalMiss sample
  have hsub : eventProb TBad - eventProb RejectsT1 ≤ eventProb T1Bad :=
    eventProb_ge_sub_of_event_imp_or
      (Ideal := TBad) (Actual := T1Bad) (Bad := RejectsT1) (by
        intro sample hsample
        rcases hsample with ⟨haccept, hglobal⟩
        by_cases hlocal : LocalMiss sample
        · exact Or.inr ⟨haccept, hlocal⟩
        · exact Or.inl ⟨haccept, hlocal, hglobal⟩)
  have hreject : eventProb RejectsT1 ≤ η := by
    simpa [RejectsT1, LocalMiss] using hmiss
  change eventProb TBad - η ≤ eventProb T1Bad
  linarith

/--
The `T¹` to randomized `T²` averaging step in Lemma 6.2 of the paper.

If every local-list candidate is represented by a common index `i : Fin L`,
then adding a uniformly random index keeps at least a `1 / L` fraction of the
`T¹` global-bad accepting event.
-/
theorem finalTester_indexedLocalPoly_globalMiss_eventProb_ge_div_card
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    [Fintype K] [Fintype Fˣ]
    {m d L : ℕ} (readerScalars : Fin 2 → F) (f : PpcptoPoint F m → F)
    (O : FinalTesterOracle K F m d readerScalars)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (localList : ManifoldLDTView K F m → Finset (MvPolynomial (Fin 3) F))
    (localPoly : ManifoldLDTView K F m → Fin L → MvPolynomial (Fin 3) F)
    [Nonempty (PpcptoPoint F m × Theorem21PointRand K F m ×
      SmallDimensionReaderRand K F 3 d (scalars := readerScalars))]
    [Nonempty (Fin L)]
    (hlocalPolyCovers :
      ∀ (view : ManifoldLDTView K F m) (C : MvPolynomial (Fin 3) F),
        C ∈ localList view → ∃ i : Fin L, localPoly view i = C) :
    eventProb (fun sample :
        (PpcptoPoint F m × Theorem21PointRand K F m ×
          SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) × Fin L =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample.1 ∧
          smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
              (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample.1)
              (finalTesterReaderInput (K := K) (F := F) sample.1)
              sample.1.2.2 0 =
            MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample.1)
              (localPoly (finalTesterView (K := K) (F := F) sample.1) sample.2) ∧
          ppcptoPointMissesGlobalList f Qs sample.1.1) ≥
      eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
          ¬ ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                (d := d) (k := 1) readerScalars
                (finalTesterSubspaceReader (K := K) (F := F) O sample)
                (finalTesterReaderInput (K := K) (F := F) sample)
                sample.2.2)
              (localList (finalTesterView (K := K) (F := F) sample))
              (finalTesterReaderInput (K := K) (F := F) sample) ∧
          ppcptoPointMissesGlobalList f Qs sample.1) /
        (Fintype.card (Fin L) : ℝ) := by
  classical
  let Sample := PpcptoPoint F m × Theorem21PointRand K F m ×
    SmallDimensionReaderRand K F 3 d (scalars := readerScalars)
  let T1Bad : Sample → Prop :=
    fun sample =>
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
        readerScalars f O sample ∧
        ¬ ppcptoTupleOutputMissesGlobalList
            (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
              (d := d) (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample)
              (finalTesterReaderInput (K := K) (F := F) sample)
              sample.2.2)
            (localList (finalTesterView (K := K) (F := F) sample))
            (finalTesterReaderInput (K := K) (F := F) sample) ∧
        ppcptoPointMissesGlobalList f Qs sample.1
  let IndexAccepts : Sample → Fin L → Prop :=
    fun sample i =>
      smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
          (k := 1) readerScalars
          (finalTesterSubspaceReader (K := K) (F := F) O sample)
          (finalTesterReaderInput (K := K) (F := F) sample)
          sample.2.2 0 =
        MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample)
          (localPoly (finalTesterView (K := K) (F := F) sample) i)
  have hbase :=
    eventProb_prod_ge_div_card_of_exists_index
      (Ω := Sample) (I := Fin L) T1Bad IndexAccepts (by
        intro sample hsample
        rcases hsample with ⟨_haccept, hnotMiss, _hglobal⟩
        rw [ppcptoTupleOutputMissesGlobalList] at hnotMiss
        push Not at hnotMiss
        rcases hnotMiss with ⟨C, hCmem, hCmatch⟩
        rcases hlocalPolyCovers (finalTesterView (K := K) (F := F) sample)
            C hCmem with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        calc
          smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
              (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample)
              (finalTesterReaderInput (K := K) (F := F) sample)
              sample.2.2 0 =
              MvPolynomial.eval ((finalTesterReaderInput (K := K) (F := F) sample) 0) C :=
                hCmatch 0
          _ = MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample)
              (localPoly (finalTesterView (K := K) (F := F) sample) i) := by
                simp [finalTesterReaderInput, hi])
  change eventProb (fun sample : Sample × Fin L =>
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
        readerScalars f O sample.1 ∧ IndexAccepts sample.1 sample.2 ∧
        ppcptoPointMissesGlobalList f Qs sample.1.1) ≥
    eventProb T1Bad / (Fintype.card (Fin L) : ℝ)
  have hmono :
      eventProb (fun sample : Sample × Fin L =>
        T1Bad sample.1 ∧ IndexAccepts sample.1 sample.2) ≤
      eventProb (fun sample : Sample × Fin L =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample.1 ∧ IndexAccepts sample.1 sample.2 ∧
          ppcptoPointMissesGlobalList f Qs sample.1.1) := by
    apply eventProb_mono
    intro sample hsample
    rcases hsample with ⟨hT1, hindex⟩
    rcases hT1 with ⟨hfinal, _hnotMiss, hglobal⟩
    exact ⟨hfinal, hindex, hglobal⟩
  exact hbase.trans hmono

/--
The randomized `T²` event is bounded by the large-answer tester soundness
applied for every fixed index.

For a fixed index `i`, the padded local polynomial family is a legitimate
large-answer tester oracle.  The final-tester deterministic comparison embeds
the part of `T²` with index `i` into the large-answer tester's accepting global-bad
event; averaging over `i` preserves the same upper bound.
-/
theorem finalTester_indexedLocalPoly_globalMiss_eventProb_le
    {K F : Type*} [Field K] [Field F] [Fintype F] [DecidableEq F] [Algebra K F]
    [Fintype K] [Fintype Fˣ]
    {m d L : ℕ} (readerScalars : Fin 2 → F) (f : PpcptoPoint F m → F)
    (O : FinalTesterOracle K F m d readerScalars)
    (Qs : Finset (MvPolynomial (Fin m) F))
    (localPoly : ManifoldLDTView K F m → Fin L → MvPolynomial (Fin 3) F)
    {η : ℝ}
    [Nonempty (SmallDimensionReaderRand K F 3 d (scalars := readerScalars))]
    [Nonempty (Fin L)]
    (hlocalPolyDegree :
      ∀ (view : ManifoldLDTView K F m) (i : Fin L),
        (localPoly view i).totalDegree ≤ readerPolynomialDegree d)
    (hlargeSound :
      ∀ A : LowDegreeManifoldLDTOracle K F m (readerPolynomialDegree d),
        eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m =>
          largeAnswerTesterAccepts (K := K) (F := F) (m := m)
            (d := readerPolynomialDegree d) f A sample ∧
            ppcptoPointMissesGlobalList f Qs sample.1) ≤ η) :
    eventProb (fun sample :
        (PpcptoPoint F m × Theorem21PointRand K F m ×
          SmallDimensionReaderRand K F 3 d (scalars := readerScalars)) × Fin L =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample.1 ∧
          smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
              (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample.1)
              (finalTesterReaderInput (K := K) (F := F) sample.1)
              sample.1.2.2 0 =
            MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample.1)
              (localPoly (finalTesterView (K := K) (F := F) sample.1) sample.2) ∧
          ppcptoPointMissesGlobalList f Qs sample.1.1) ≤ η := by
  classical
  let ReaderRand := SmallDimensionReaderRand K F 3 d (scalars := readerScalars)
  let Sample := PpcptoPoint F m × Theorem21PointRand K F m × ReaderRand
  apply eventProb_prod_le_of_left_fiber_bound (A := Sample) (B := Fin L)
  intro i
  let A : LowDegreeManifoldLDTOracle K F m (readerPolynomialDegree d) :=
    { poly := fun view => localPoly view i
      degree_le := fun view => hlocalPolyDegree view i }
  let LargeEvent : PpcptoPoint F m → Theorem21PointRand K F m → Prop :=
    fun x pointRand =>
      largeAnswerTesterAccepts (K := K) (F := F) (m := m)
        (d := readerPolynomialDegree d) f A (x, pointRand) ∧
        ppcptoPointMissesGlobalList f Qs x
  have hmono :
      eventProb (fun sample : Sample =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
          smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
              (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample)
              (finalTesterReaderInput (K := K) (F := F) sample)
              sample.2.2 0 =
            MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample)
              (localPoly (finalTesterView (K := K) (F := F) sample) i) ∧
          ppcptoPointMissesGlobalList f Qs sample.1) ≤
        eventProb (fun sample : Sample => LargeEvent sample.1 sample.2.1) := by
    apply eventProb_mono
    intro sample hsample
    rcases hsample with ⟨hfinal, houtput, hglobal⟩
    exact ⟨
      finalTesterAccepts_imp_largeAnswerTesterAccepts_of_readerOutput_eq_oracleEval
        (K := K) (F := F) (m := m) (d := d)
        readerScalars f O A sample houtput hfinal,
      hglobal⟩
  calc
    eventProb (fun sample : Sample =>
        finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          readerScalars f O sample ∧
          smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
              (k := 1) readerScalars
              (finalTesterSubspaceReader (K := K) (F := F) O sample)
              (finalTesterReaderInput (K := K) (F := F) sample)
              sample.2.2 0 =
            MvPolynomial.eval (finalTesterLocalPoint (K := K) (F := F) sample)
              (localPoly (finalTesterView (K := K) (F := F) sample) i) ∧
          ppcptoPointMissesGlobalList f Qs sample.1) ≤
        eventProb (fun sample : Sample => LargeEvent sample.1 sample.2.1) := hmono
    _ = eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m =>
          LargeEvent sample.1 sample.2) := by
          exact eventProb_prod_rightAssoc_ignore_last_eq
            (A := PpcptoPoint F m) (B := Theorem21PointRand K F m)
            (C := ReaderRand) LargeEvent
    _ ≤ η := hlargeSound A

/--
Lemma 6.2 of the paper.  The randomness-efficient final tester produces a
single list of degree-`3 d* d` candidates, independent of the auxiliary proof
oracles, with list size `18 / δ^2`.
-/
theorem lemma62_finalTester_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d : ℕ} (hm : 3 ≤ m) (hd : 4 ≤ d) (f : PpcptoPoint F m → F)
    (hbudgetTester : PaperTightDecodingBudget K m (readerPolynomialDegree d))
    (hbudgetReader : PaperTightDecodingBudget K (3 * degreeStar d) (3 * degreeStar d))
    (readerScalars : Fin 2 → F) (hreaderScalars : Function.Injective readerScalars)
    {δ : ℝ}
    (hδ : 3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs →
        Q.totalDegree ≤ readerPolynomialDegree d) ∧
        ((Qs.card : ℝ) ≤ 18 / δ ^ (2 : ℕ)) ∧
        ∀ O : FinalTesterOracle K F m d readerScalars,
          eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
              SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
              finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
                readerScalars f O sample ∧
                ppcptoPointMissesGlobalList f Qs sample.1) ≤
            δ + finalTesterErrorForDegree K m d := by
  classical
  by_cases htrivial : 1 ≤ δ + finalTesterErrorForDegree K m d
  · refine ⟨∅, ?_, ?_, ?_⟩
    · intro Q hQ
      simp at hQ
    · simp
      exact div_nonneg (by norm_num : (0 : ℝ) ≤ 18) (sq_nonneg δ)
    · intro O
      exact (eventProb_le_one _).trans htrivial
  · have hnontrivial : δ + finalTesterErrorForDegree K m d < 1 :=
      lt_of_not_ge htrivial
    have htesterThreshold :
        2 * Real.sqrt
            (((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ)) ≤
          δ ^ (2 : ℕ) / 9 :=
      lemma62_testerThreshold K hm hδ hnontrivial
    have hdPoly : 1 ≤ readerPolynomialDegree d := by
      have hstar : 3 ≤ degreeStar d := three_le_degreeStar_of_four_le hd
      unfold readerPolynomialDegree
      nlinarith [hstar, hd]
    rcases lemma35_largeAnswerTester_soundness (K := K) (m := m)
        (d := readerPolynomialDegree d) hm hdPoly f hbudgetTester
        (δ := δ ^ (2 : ℕ) / 9) htesterThreshold with
      ⟨Qs, hQsDeg, hQsCardTester, hQsTesterSound⟩
    refine ⟨Qs, hQsDeg, ?_, ?_⟩
    · calc
        (Qs.card : ℝ) ≤ 2 / (δ ^ (2 : ℕ) / 9) := hQsCardTester
        _ = 18 / δ ^ (2 : ℕ) := by ring
    · intro O
      have hlocalLists :
          ∀ view : ManifoldLDTView K F m,
            ∃ Cs : Finset (MvPolynomial (Fin 3) F),
              (∀ C : MvPolynomial (Fin 3) F, C ∈ Cs →
                C.totalDegree ≤ readerPolynomialDegree d) ∧
                ((Cs.card : ℝ) ≤ 6 / δ) ∧
                ∀ localPoint : PpcptoPoint F 3,
                  eventProb (fun rand :
                      SmallDimensionReaderRand K F 3 d
                        (scalars := readerScalars) =>
                      smallDimensionReaderAccepts (K := K) (F := F)
                          (m := 3) (d := d) (k := 1) readerScalars
                          (O.subspaceReader view)
                          (fun _ : Fin 1 => localPoint) rand ∧
                        ppcptoTupleOutputMissesGlobalList
                          (smallDimensionReaderOutput (K := K) (F := F)
                            (m := 3) (d := d) (k := 1) readerScalars
                            (O.subspaceReader view)
                            (fun _ : Fin 1 => localPoint) rand)
                          Cs (fun _ : Fin 1 => localPoint)) ≤
                    δ / 3 +
                      5 * largeAnswerTesterError K (3 * degreeStar d)
                        (3 * degreeStar d) :=
        lemma62_subspaceReader_soundness
          (K := K) (F := F) (m := m) (d := d)
          hm hd hbudgetReader readerScalars hreaderScalars hδ hnontrivial O
      let localList : ManifoldLDTView K F m → Finset (MvPolynomial (Fin 3) F) :=
        fun view => Classical.choose (hlocalLists view)
      have hlocalDeg :
          ∀ view (C : MvPolynomial (Fin 3) F), C ∈ localList view →
            C.totalDegree ≤ readerPolynomialDegree d := by
        intro view
        exact (Classical.choose_spec (hlocalLists view)).1
      have hlocalCard :
          ∀ view : ManifoldLDTView K F m,
            ((localList view).card : ℝ) ≤ 6 / δ := by
        intro view
        exact (Classical.choose_spec (hlocalLists view)).2.1
      have hlocalSound :
          ∀ (view : ManifoldLDTView K F m) (localPoint : PpcptoPoint F 3),
            eventProb (fun rand :
                SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
                smallDimensionReaderAccepts (K := K) (F := F) (m := 3)
                    (d := d) (k := 1) readerScalars (O.subspaceReader view)
                    (fun _ : Fin 1 => localPoint) rand ∧
                  ppcptoTupleOutputMissesGlobalList
                    (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                      (d := d) (k := 1) readerScalars (O.subspaceReader view)
                      (fun _ : Fin 1 => localPoint) rand)
                    (localList view) (fun _ : Fin 1 => localPoint)) ≤
              δ / 3 +
                5 * largeAnswerTesterError K (3 * degreeStar d)
                  (3 * degreeStar d) := by
        intro view
        exact (Classical.choose_spec (hlocalLists view)).2.2
      have hlocalMissFull :
          eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
              SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
              finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
                readerScalars f O sample ∧
                ppcptoTupleOutputMissesGlobalList
                  (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                    (d := d) (k := 1) readerScalars
                    (finalTesterSubspaceReader (K := K) (F := F) O sample)
                    (finalTesterReaderInput (K := K) (F := F) sample)
                    sample.2.2)
                  (localList (finalTesterView (K := K) (F := F) sample))
                  (finalTesterReaderInput (K := K) (F := F) sample)) ≤
            δ / 3 +
              5 * largeAnswerTesterError K (3 * degreeStar d)
                (3 * degreeStar d) :=
        finalTester_localListMiss_eventProb_le
          (K := K) (F := F) (m := m) (d := d)
          readerScalars f O localList hlocalSound
      let : Nonempty (ManifoldLDTView K F m) := ⟨(0, 0, 0)⟩
      let l' : ℕ := finsetFamilyMaxCard localList
      let localPoly :
          ManifoldLDTView K F m → Fin l' → MvPolynomial (Fin 3) F :=
        fun view => finsetPaddedEnumerator (localList view) l' 0
      have hlocalPolyDegree :
          ∀ (view : ManifoldLDTView K F m) (i : Fin l'),
            (localPoly view i).totalDegree ≤ readerPolynomialDegree d := by
        intro view i
        rcases finsetPaddedEnumerator_mem_or_eq_default
            (localList view) (0 : MvPolynomial (Fin 3) F) i with hmem | hzero
        · exact hlocalDeg view _ hmem
        · simp [localPoly, hzero]
      have hlocalPolyCard : ((l' : ℕ) : ℝ) ≤ 6 / δ := by
        exact finsetFamilyMaxCard_cast_le localList hlocalCard
      have hlocalPolyCovers :
          ∀ (view : ManifoldLDTView K F m) (C : MvPolynomial (Fin 3) F),
            C ∈ localList view → ∃ i : Fin l', localPoly view i = C := by
        intro view C hC
        exact finsetPaddedEnumerator_covers
          (localList view) (0 : MvPolynomial (Fin 3) F)
          (finsetFamilyMaxCard_le localList view) hC
      have hT1Bad_ge_sub :
          eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
              SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
              finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
                readerScalars f O sample ∧
                ppcptoPointMissesGlobalList f Qs sample.1) -
              (δ / 3 +
                5 * largeAnswerTesterError K (3 * degreeStar d)
                  (3 * degreeStar d)) ≤
            eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
              SmallDimensionReaderRand K F 3 d (scalars := readerScalars) =>
              finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
                readerScalars f O sample ∧
                ¬ ppcptoTupleOutputMissesGlobalList
                    (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                      (d := d) (k := 1) readerScalars
                      (finalTesterSubspaceReader (K := K) (F := F) O sample)
                      (finalTesterReaderInput (K := K) (F := F) sample)
                      sample.2.2)
                    (localList (finalTesterView (K := K) (F := F) sample))
                    (finalTesterReaderInput (K := K) (F := F) sample) ∧
                ppcptoPointMissesGlobalList f Qs sample.1) :=
        finalTester_localListExplained_globalMiss_eventProb_ge_sub
          (K := K) (F := F) (m := m) (d := d)
          readerScalars f O Qs localList hlocalMissFull
      let Sample := PpcptoPoint F m × Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := readerScalars)
      let TBad : Sample → Prop :=
        fun sample =>
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
            readerScalars f O sample ∧
            ppcptoPointMissesGlobalList f Qs sample.1
      let T1Bad : Sample → Prop :=
        fun sample =>
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
            readerScalars f O sample ∧
            ¬ ppcptoTupleOutputMissesGlobalList
                (smallDimensionReaderOutput (K := K) (F := F) (m := 3)
                  (d := d) (k := 1) readerScalars
                  (finalTesterSubspaceReader (K := K) (F := F) O sample)
                  (finalTesterReaderInput (K := K) (F := F) sample)
                  sample.2.2)
                (localList (finalTesterView (K := K) (F := F) sample))
                (finalTesterReaderInput (K := K) (F := F) sample) ∧
            ppcptoPointMissesGlobalList f Qs sample.1
      let T2Bad : Sample × Fin l' → Prop :=
        fun sample =>
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
            readerScalars f O sample.1 ∧
            smallDimensionReaderOutput (K := K) (F := F) (m := 3) (d := d)
                (k := 1) readerScalars
                (finalTesterSubspaceReader (K := K) (F := F) O sample.1)
                (finalTesterReaderInput (K := K) (F := F) sample.1)
                sample.1.2.2 0 =
              MvPolynomial.eval
                (finalTesterLocalPoint (K := K) (F := F) sample.1)
                (localPoly (finalTesterView (K := K) (F := F) sample.1)
                  sample.2) ∧
            ppcptoPointMissesGlobalList f Qs sample.1.1
      let ε : ℝ := largeAnswerTesterError K m (readerPolynomialDegree d)
      let εlocal : ℝ :=
        largeAnswerTesterError K (3 * degreeStar d) (3 * degreeStar d)
      let tail : ℝ :=
        (((readerPolynomialDegree d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ))
      let T : ℝ := eventProb TBad
      let T1 : ℝ := eventProb T1Bad
      let T2 : ℝ := eventProb T2Bad
      by_contra htarget
      have hT_gt : δ + (8 * Real.sqrt ε + 5 * εlocal) < T := by
        simpa [T, TBad, ε, εlocal, finalTesterErrorForDegree,
          finalTesterError, readerPolynomialDegree] using lt_of_not_ge htarget
      have hε_nonneg : 0 ≤ ε := by
        exact largeAnswerTesterError_nonneg K m (readerPolynomialDegree d)
      have hδ_nonneg : 0 ≤ δ := by
        have hleft : 0 ≤ 3 * Real.sqrt ε := by positivity
        exact hleft.trans (by simpa [ε] using hδ)
      have hT1_ge : T - (δ / 3 + 5 * εlocal) ≤ T1 := by
        simpa [T, T1, TBad, T1Bad, εlocal] using hT1Bad_ge_sub
      have hT1_pos : 0 < T1 := by
        have hT1_gt : 2 * δ / 3 + 8 * Real.sqrt ε < T1 := by
          nlinarith
        nlinarith [hδ_nonneg, Real.sqrt_nonneg ε, hT1_gt]
      have hlpos : 0 < l' := by
        by_contra hnotpos
        have hLzero : l' = 0 := Nat.eq_zero_of_not_pos hnotpos
        have hT1_le_zero : T1 ≤ 0 := by
          have hle :
              eventProb T1Bad ≤ eventProb (fun _sample : Sample => False) := by
            apply eventProb_mono
            intro sample hsample
            rcases hsample with ⟨_hfinal, hnotMiss, _hglobal⟩
            rw [ppcptoTupleOutputMissesGlobalList] at hnotMiss
            push Not at hnotMiss
            rcases hnotMiss with ⟨C, hCmem, _hCmatch⟩
            rcases hlocalPolyCovers
                (finalTesterView (K := K) (F := F) sample) C hCmem with
              ⟨i, _hi⟩
            exact Fin.elim0 (hLzero ▸ i)
          simpa [T1] using hle
        nlinarith
      have hreaderScalar_card : 1 < Fintype.card F := by
        have hcard :
            Fintype.card (Fin 2) ≤ Fintype.card F :=
          Fintype.card_le_of_injective readerScalars hreaderScalars
        simp at hcard
        omega
      let : Nonempty (PpcptoCurveBadScalars.NonForcedScalar (K := F)
          (ppcptoForcedScalars readerScalars)) :=
        ppcptoNonForcedScalarPoint_nonempty readerScalars hreaderScalars
          hreaderScalar_card
      let pointRand : Theorem21PointRand K F m :=
        { t₀ := 1
          y₁ := fun _ => 0
          y₂ := fun _ => 0
          t₁ := 0
          t₂ := 0 }
      let subspacePointRand : Theorem21PointRand K F (3 * ppcptoDegreeStar d) :=
        { t₀ := 1
          y₁ := fun _ => 0
          y₂ := fun _ => 0
          t₁ := 0
          t₂ := 0 }
      let readerRand : SmallDimensionReaderRand K F 3 d (scalars := readerScalars) :=
        ((fun _ => 0),
          Classical.choice
            (inferInstance : Nonempty
              (PpcptoCurveBadScalars.NonForcedScalar (K := F)
                (ppcptoForcedScalars readerScalars))),
          subspacePointRand)
      let : Nonempty (SmallDimensionReaderRand K F 3 d
          (scalars := readerScalars)) :=
        ⟨readerRand⟩
      let : Nonempty Sample := ⟨((fun _ => 0), pointRand, readerRand)⟩
      let : Nonempty (Fin l') := ⟨⟨0, hlpos⟩⟩
      have hT2_ge : T1 / ((l' : ℕ) : ℝ) ≤ T2 := by
        have h :=
          finalTester_indexedLocalPoly_globalMiss_eventProb_ge_div_card
            (K := K) (F := F) (m := m) (d := d) (L := l')
            readerScalars f O Qs localList localPoly hlocalPolyCovers
        simpa [T1, T2, T1Bad, T2Bad, Fintype.card_fin] using h
      have hreaderDegree_pos : 1 ≤ readerPolynomialDegree d := by
        unfold readerPolynomialDegree
        have hfactor : 1 ≤ 3 * degreeStar d := by
          nlinarith [three_le_degreeStar_of_four_le hd]
        exact hfactor.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hratioD_main :
          ((readerPolynomialDegree d : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 :=
        lemma62_readerPolynomialDegree_ratio_le_one K hm hδ hnontrivial
      have htail : tail ≤ ε := by
        simpa [tail, ε] using
          largeAnswerTesterError_absorbs_degree_tail_of_ratio_le_one
            (K := K) (F := F) (m := m) (d := readerPolynomialDegree d)
            hm hreaderDegree_pos hratioD_main
      have hT2_le : T2 ≤ δ ^ (2 : ℕ) / 9 + 3 * ε + tail := by
        have h :=
          finalTester_indexedLocalPoly_globalMiss_eventProb_le
            (K := K) (F := F) (m := m) (d := d) (L := l')
            readerScalars f O Qs localPoly
            (η := δ ^ (2 : ℕ) / 9 + 3 * ε + tail)
            hlocalPolyDegree
            (by
              intro A
              simpa [ε, tail] using hQsTesterSound A)
        simpa [T2, T2Bad] using h
      exact lemma62_numeric_contradiction
        (δ := δ) (ε := ε) (εlocal := εlocal) (tail := tail)
        (L := ((l' : ℕ) : ℝ)) (T := T) (T1 := T1) (T2 := T2)
        hδ_nonneg hε_nonneg hT_gt hT1_ge
        (Nat.cast_pos.mpr hlpos) hlocalPolyCard hT2_ge hT2_le htail
        (by simpa [ε] using hδ)

/--
Lemma 7.1 of the paper.  For any collection of `N` forced `k`-tuples and
distinct scalar nodes `t₁,…,tₖ₊₁`, one can deterministically choose anchor
points so that the distribution obtained by choosing a tuple and a non-forced
scalar is `ε`-close in `l₁` to uniform on `F^m`.
-/
theorem lemma71_balancing_curves
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (scalars : Fin (k + 1) → F) (hscalars : Function.Injective scalars)
    (tuplePoint : Fin N → Fin k → Fin m → F)
    {ε : ℝ}
    (hk_card : k < Fintype.card F)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) / ε ^ (2 : ℕ) ≤ (N : ℝ)) :
    ∃ anchorPoint : Fin N → Fin m → F,
      l1DistanceToUniform (fun x : Fin m → F =>
        eventProb (fun sample :
            Fin N × {t : F // t ∉ ppcptoForcedScalars scalars} =>
          ppcptoInterpolatingCurve
              (Finset.univ : Finset (Fin (k + 1))) scalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              sample.2.1 =
            x)) ≤ ε := by
  classical
  have hε_bounds : 0 < ε ∧ ε ≤ 1 := ⟨hε_pos, hε_le_one⟩
  have hnonforced : Nonempty {t : F // t ∉ ppcptoForcedScalars scalars} := by
    by_contra hnone
    have hall : ∀ t : F, t ∈ ppcptoForcedScalars scalars := by
      intro t
      by_contra ht
      exact hnone ⟨t, ht⟩
    have hforced_univ : ppcptoForcedScalars scalars = (Finset.univ : Finset F) := by
      ext t
      simp [hall t]
    have hcard_lt := ppcptoForcedScalars_card_lt scalars hscalars hk_card
    rw [hforced_univ, Finset.card_univ] at hcard_lt
    exact (lt_irrefl _ hcard_lt).elim
  let : Nonempty {t : F // t ∉ ppcptoForcedScalars scalars} := hnonforced
  let curve : Fin N → (Fin m → F) →
      {t : F // t ∉ ppcptoForcedScalars scalars} → (Fin m → F) :=
    fun i anchor t =>
      ppcptoInterpolatingCurve
        (Finset.univ : Finset (Fin (k + 1))) scalars
        (fun node => if hnode : (node : ℕ) < k then tuplePoint i ⟨node, hnode⟩ else anchor)
        t.1
  have huniform :
      ∀ i t x,
        eventProb (fun anchor : Fin m → F => curve i anchor t = x) =
          (1 : ℝ) / (Fintype.card (Fin m → F) : ℝ) := by
    intro i t x
    have hcurve :=
      balancedCurve_randomAnchor_eventProb_eq
        (F := F) (m := m) (k := k) (N := N)
        scalars hscalars tuplePoint i t (fun y : Fin m → F => y = x)
    calc
      eventProb (fun anchor : Fin m → F => curve i anchor t = x) =
          eventProb (fun y : Fin m → F => y = x) := by
            simpa [curve] using hcurve
      _ = (1 : ℝ) / (Fintype.card (Fin m → F) : ℝ) := by
            exact Probability.eventProb_singleton_eq_inv_card x
  have hN_pos : 0 < N := by
    have hcard_pos : 0 < (Fintype.card (Fin m → F) : ℝ) := by
      simp [Nat.cast_pos, Fintype.card_pos]
    have hεsq_pos : 0 < ε ^ (2 : ℕ) := sq_pos_of_pos hε_bounds.1
    have hleft_pos :
        0 < ((Fintype.card (Fin m → F) : ℕ) : ℝ) / ε ^ (2 : ℕ) :=
      div_pos hcard_pos hεsq_pos
    have hN_real_pos : 0 < (N : ℝ) := hleft_pos.trans_le hN
    exact_mod_cast hN_real_pos
  let : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  rcases exists_anchor_l1DistanceToUniform_le_sqrt_card_div
      (I := Fin N) (T := {t : F // t ∉ ppcptoForcedScalars scalars})
      (A := Fin m → F) (X := Fin m → F) curve huniform with
    ⟨anchorPoint, hanchor⟩
  refine ⟨anchorPoint, ?_⟩
  calc
    l1DistanceToUniform (fun x : Fin m → F =>
        eventProb (fun sample :
            Fin N × {t : F // t ∉ ppcptoForcedScalars scalars} =>
          ppcptoInterpolatingCurve
              (Finset.univ : Finset (Fin (k + 1))) scalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              sample.2.1 =
            x)) ≤
        Real.sqrt ((Fintype.card (Fin m → F) : ℝ) / (Fintype.card (Fin N) : ℝ)) := by
          change l1DistanceToUniform (fun x : Fin m → F =>
            eventProb (fun sample :
                Fin N × {t : F // t ∉ ppcptoForcedScalars scalars} =>
              curve sample.1 (anchorPoint sample.1) sample.2 = x)) ≤
            Real.sqrt ((Fintype.card (Fin m → F) : ℝ) / (Fintype.card (Fin N) : ℝ))
          exact hanchor
    _ ≤ ε := by
          simpa [Fintype.card_fin] using
            sqrt_card_div_le_of_card_div_sq_le
              (Ω := Fin m → F) (N := N) hε_bounds.1 hN

/--
Lemma 7.3's direct instantiation of Lemma 7.1 with
`ε = sqrt(|F^m| / N)`.
-/
theorem lemma73_balancingAnchors
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k N : ℕ}
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) ≤ (N : ℝ))
    (hk_card : k + 1 ≤ Fintype.card F / 2)
    (curveScalars : Fin (k + 1) → F) (hcurveScalars : Function.Injective curveScalars)
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m) :
    ∃ anchorPoint : Fin N → PpcptoPoint F m,
      l1DistanceToUniform (fun x : Fin m → F =>
        eventProb (fun sample :
            Fin N × {t : F // t ∉ ppcptoForcedScalars curveScalars} =>
          ppcptoInterpolatingCurve
              (Finset.univ : Finset (Fin (k + 1))) curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              sample.2.1 =
            x)) ≤ readerBalanceError F m N := by
  have hk_lt_card : k < Fintype.card F := by
    exact (Nat.lt_succ_self k).trans_le (hk_card.trans (Nat.div_le_self _ _))
  exact lemma71_balancing_curves curveScalars hcurveScalars tuplePoint hk_lt_card
    (readerBalanceError_pos_of_card_le F m hN)
    (readerBalanceError_le_one_of_card_le F m hN)
    (readerBalanceError_card_div_sq_le F m hN)

/--
Claim 7.3.1 of the paper.  If the curve-point marginal is balanced and the
global list satisfies Lemma 6.2's final-tester soundness at parameter `δ / 2`,
then the probability that step 3 accepts on a curve point outside the global
list is at most `δ / 2 + e_balance + e_tester`.
-/
theorem lemma73_finalTesterClaim
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d k N : ℕ}
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) ≤ (N : ℝ))
    (hk_card : k + 1 ≤ Fintype.card F / 2)
    (curveScalars : Fin (k + 1) → F) (hcurveScalars : Function.Injective curveScalars)
    (testerScalars : Fin 2 → F)
    (curveReaderScalars : Fin (k + 2) → F)
    (O : BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars)
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (Qs : Finset (MvPolynomial (Fin m) F)) {δ : ℝ}
    (hfinal :
      eventProb (fun sample : PpcptoPoint F m × Theorem21PointRand K F m ×
          SmallDimensionReaderRand K F 3 d (scalars := testerScalars) =>
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
            testerScalars O.pointOracle O.finalOracle sample ∧
            ppcptoPointMissesGlobalList O.pointOracle Qs sample.1) ≤
        δ / 2 + finalTesterErrorForDegree K m d)
    (hbalance :
      l1DistanceToUniform (fun x : Fin m → F =>
        eventProb (fun sample :
            Fin N × {t : F // t ∉ ppcptoForcedScalars curveScalars} =>
          ppcptoInterpolatingCurve
              (Finset.univ : Finset (Fin (k + 1))) curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              sample.2.1 =
            x)) ≤ readerBalanceError F m N) :
    eventProb (fun sample :
        (Fin N × {t : F // t ∉ ppcptoForcedScalars curveScalars}) ×
          (Theorem21PointRand K F m ×
            SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) =>
      let curvePoint :=
        ppcptoInterpolatingCurve
          (Finset.univ : Finset (Fin (k + 1))) curveScalars
          (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1.1)
          sample.1.2.1
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          testerScalars O.pointOracle O.finalOracle (curvePoint, sample.2) ∧
        ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint) ≤
      δ / 2 + readerBalanceError F m N + finalTesterErrorForDegree K m d := by
  classical
  have hk_lt_card : k < Fintype.card F := by
    exact (Nat.lt_succ_self k).trans_le (hk_card.trans (Nat.div_le_self _ _))
  let : Nonempty {t : F // t ∉ ppcptoForcedScalars curveScalars} :=
    ppcptoNonForcedScalars_nonempty curveScalars hcurveScalars hk_lt_card
  have hN_pos : 0 < N := by
    have hcard_pos : 0 < ((Fintype.card (Fin m → F) : ℕ) : ℝ) := by
      simp [Nat.cast_pos, Fintype.card_pos]
    have hN_real_pos : 0 < (N : ℝ) := hcard_pos.trans_le hN
    exact_mod_cast hN_real_pos
  let : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let point : Fin N × {t : F // t ∉ ppcptoForcedScalars curveScalars} →
      PpcptoPoint F m :=
    fun sample =>
      ppcptoInterpolatingCurve
        (Finset.univ : Finset (Fin (k + 1))) curveScalars
        (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
        sample.2.1
  let E : PpcptoPoint F m →
      (Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) → Prop :=
    fun x rand =>
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          testerScalars O.pointOracle O.finalOracle (x, rand) ∧
        ppcptoPointMissesGlobalList O.pointOracle Qs x
  have hpush := eventProb_sampledPoint_prod_le_uniform_add_l1DistanceToUniform point E
  calc
    eventProb (fun sample :
        (Fin N × {t : F // t ∉ ppcptoForcedScalars curveScalars}) ×
          (Theorem21PointRand K F m ×
            SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) =>
      let curvePoint :=
        ppcptoInterpolatingCurve
          (Finset.univ : Finset (Fin (k + 1))) curveScalars
          (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1.1)
          sample.1.2.1
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          testerScalars O.pointOracle O.finalOracle (curvePoint, sample.2) ∧
        ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint)
        ≤ eventProb (fun sample : PpcptoPoint F m ×
              (Theorem21PointRand K F m ×
                SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) =>
            E sample.1 sample.2) +
          l1DistanceToUniform
            (fun x : PpcptoPoint F m => eventProb (fun sample :
              Fin N × {t : F // t ∉ ppcptoForcedScalars curveScalars} =>
                point sample = x)) := by
          simpa [point, E] using hpush
    _ ≤ (δ / 2 + finalTesterErrorForDegree K m d) + readerBalanceError F m N := by
          nlinarith [hfinal, hbalance]
    _ = δ / 2 + readerBalanceError F m N + finalTesterErrorForDegree K m d := by
          ring

/--
The generic `globalOutputMatches` conclusion from `PpcptoReaderSoundness`
contradicts the concrete tuple-misses-global-list event used by the balanced
curve reader.
-/
theorem tupleOutputMisses_of_not_globalOutputMatches_univ
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m k : ℕ} {forbidden : Finset F}
    (point : Fin k → PpcptoPoint F m)
    (globalCandidates : Finset (MvPolynomial (Fin m) F))
    (nodeOutput :
      PpcptoReaderSoundness.ScalarSample (K := F) forbidden → Fin k → F)
    (x : PpcptoReaderSoundness.ScalarSample (K := F) forbidden)
    (hnotGlobal :
      ¬ PpcptoReaderSoundness.globalOutputMatches (K := F)
          (Finset.univ : Finset (Fin k)) point globalCandidates nodeOutput x) :
    ppcptoTupleOutputMissesGlobalList (nodeOutput x) globalCandidates point := by
  intro P hP
  by_contra hnone
  have hall : ∀ j : Fin k, nodeOutput x j = MvPolynomial.eval (point j) P := by
    intro j
    by_contra hne
    exact hnone ⟨j, hne⟩
  exact hnotGlobal ⟨P, hP, by intro i _hi; exact hall i⟩

/--
Pointwise split for the Section 7 balanced curve reader.

The curve is interpolated through the `k` tuple nodes and the anchor, but the
curve reader only checks the `k` tuple-node values together with the sampled
curve point.  This theorem keeps those two roles separate.  An accepting
reader output that is not explained by the global list is forced into the
final-tester outside-list event, the curve-reader outside-list event, or the
bad scalar collision between a curve-local candidate and the restriction of a
global candidate to the interpolating curve.
-/
theorem balancedCurveReader_bad_imp_finalOutside_or_curveOutside_or_badCurveScalar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d k N : ℕ}
    (curveScalars : Fin (k + 1) → F) (hcurveScalars : Function.Injective curveScalars)
    (testerScalars : Fin 2 → F)
    (curveReaderScalars : Fin (k + 2) → F)
    (O : BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars)
    (tuplePoint : Fin N → Fin k → PpcptoPoint F m)
    (anchorPoint : Fin N → PpcptoPoint F m)
    (curveCandidates : Fin N → Finset (MvPolynomial (Fin 1) F))
    (Qs : Finset (MvPolynomial (Fin m) F))
    (sample : Fin N × BalancedCurveReaderRand K F m
      (curveScalars := curveScalars) testerScalars curveReaderScalars d)
    (hbad :
      balancedCurveReaderAccepts (K := K) (F := F) (m := m) (d := d)
          (k := k) curveScalars testerScalars curveReaderScalars
          O tuplePoint anchorPoint sample ∧
        ppcptoTupleOutputMissesGlobalList
          (balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d)
            (k := k) curveScalars testerScalars curveReaderScalars
            O tuplePoint anchorPoint sample) Qs (tuplePoint sample.1)) :
      (finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
          testerScalars O.pointOracle O.finalOracle
          (ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
            curveScalars
            (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
            (sample.2.1.1 0), sample.2.2.1) ∧
        ppcptoPointMissesGlobalList O.pointOracle Qs
          (ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
            curveScalars
            (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
            (sample.2.1.1 0))) ∨
      (smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
          (d := k * d) (k := k + 1)
          curveReaderScalars
          (O.curveReader
            (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
          (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
          sample.2.2.2 ∧
        ppcptoTupleOutputMissesGlobalList
          (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
            (d := k * d) (k := k + 1)
            curveReaderScalars
            (O.curveReader
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
            (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
            sample.2.2.2)
          (curveCandidates sample.1)
          (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))) ∨
        PpcptoReaderSoundness.badCurveScalar
          (K := F) (Finset.univ : Finset (Fin (k + 1))) curveScalars
          (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
          (curveCandidates sample.1) Qs
          (forbidden := ppcptoForcedScalars curveScalars) sample.2.1 := by
  classical
  let nodePoint : Fin (k + 1) → PpcptoPoint F m :=
    ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1
  let curvePoint : PpcptoPoint F m :=
    ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
      curveScalars nodePoint (sample.2.1.1 0)
  let curveInput : Fin (k + 1) → PpcptoPoint F 1 :=
    ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0)
  let curveOutput : Fin (k + 1) → F :=
    smallDimensionReaderOutput (K := K) (F := F) (m := 1)
      (d := k * d) (k := k + 1)
      curveReaderScalars (O.curveReader nodePoint) curveInput sample.2.2.2
  have hfinalAccept :
      finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
        testerScalars O.pointOracle O.finalOracle (curvePoint, sample.2.2.1) := by
    simpa [balancedCurveReaderAccepts, nodePoint, curvePoint, curveInput] using hbad.1.1
  have hcurveAccept :
      smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
        (d := k * d) (k := k + 1)
        curveReaderScalars (O.curveReader nodePoint) curveInput sample.2.2.2 := by
    simpa [balancedCurveReaderAccepts, nodePoint, curvePoint, curveInput] using hbad.1.2.1
  have hcheck :
      curveOutput (Fin.last k) = O.pointOracle curvePoint := by
    simpa [balancedCurveReaderAccepts, nodePoint, curvePoint, curveInput, curveOutput] using
      hbad.1.2.2
  by_cases hpointMiss : ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint
  · left
    exact ⟨by simpa [curvePoint, nodePoint] using hfinalAccept,
      by simpa [curvePoint, nodePoint] using hpointMiss⟩
  · right
    rw [ppcptoPointMissesGlobalList] at hpointMiss
    push Not at hpointMiss
    rcases hpointMiss with ⟨Q, hQ, hQmatch⟩
    by_cases hcurveMiss :
        ppcptoTupleOutputMissesGlobalList curveOutput (curveCandidates sample.1) curveInput
    · left
      exact ⟨by simpa [nodePoint, curveInput] using hcurveAccept, hcurveMiss⟩
    · right
      rw [ppcptoTupleOutputMissesGlobalList] at hcurveMiss
      push Not at hcurveMiss
      rcases hcurveMiss with ⟨C, hC, hCmatchRaw⟩
      have hCmatch :
          ∀ j : Fin (k + 1), curveOutput j = MvPolynomial.eval (curveInput j) C := by
        intro j
        exact hCmatchRaw j
      let R : MvPolynomial (Fin 1) F :=
        ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1)))
          curveScalars nodePoint Q
      have hrestrictEval :
          MvPolynomial.eval sample.2.1.1 R = MvPolynomial.eval curvePoint Q := by
        change
          MvPolynomial.eval sample.2.1.1
              (ppcptoCurveRestriction (Finset.univ : Finset (Fin (k + 1)))
                curveScalars nodePoint Q) =
            MvPolynomial.eval curvePoint Q
        rw [PpcptoReaderSoundness.eval_ppcptoCurveRestriction_scalarSample]
        rfl
      have hscalarEq :
          MvPolynomial.eval sample.2.1.1 C = MvPolynomial.eval sample.2.1.1 R := by
        calc
          MvPolynomial.eval sample.2.1.1 C =
              MvPolynomial.eval (fun _ : Fin 1 => sample.2.1.1 0) C := by
                exact PpcptoReaderSoundness.eval_finOne_eq_scalar sample.2.1 C
          _ = MvPolynomial.eval (curveInput (Fin.last k)) C := by
                simp [curveInput]
          _ = curveOutput (Fin.last k) := (hCmatch (Fin.last k)).symm
          _ = O.pointOracle curvePoint := hcheck
          _ = MvPolynomial.eval curvePoint Q := hQmatch
          _ = MvPolynomial.eval sample.2.1.1 R := hrestrictEval.symm
      by_cases hsame : C = R
      · exfalso
        rcases hbad.2 Q hQ with ⟨j, hj⟩
        have hcoord :
            Set.InjOn curveScalars (Finset.univ : Finset (Fin (k + 1))) := by
          intro i _hi j _hj hij
          exact hcurveScalars hij
        apply hj
        calc
          balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d)
              (k := k) curveScalars testerScalars curveReaderScalars
              O tuplePoint anchorPoint sample j =
              curveOutput (Fin.castSucc j) := by
                rfl
          _ = MvPolynomial.eval (curveInput (Fin.castSucc j)) C :=
                hCmatch (Fin.castSucc j)
          _ = MvPolynomial.eval (fun _ : Fin 1 => curveScalars (Fin.castSucc j)) C := by
                simp [curveInput]
          _ = MvPolynomial.eval (fun _ : Fin 1 => curveScalars (Fin.castSucc j)) R := by
                rw [hsame]
          _ = MvPolynomial.eval (nodePoint (Fin.castSucc j)) Q := by
                exact eval_ppcptoCurveRestriction_node
                  (nodes := (Finset.univ : Finset (Fin (k + 1))))
                  (coord := curveScalars) (point := nodePoint)
                  hcoord (Finset.mem_univ (Fin.castSucc j)) Q
          _ = MvPolynomial.eval (tuplePoint sample.1 j) Q := by
                simp [nodePoint]
      · exact ⟨C, hC, Q, hQ, by simpa [R] using hsame, by simpa [R] using hscalarEq⟩

/--
Lemma 7.3 of the paper, as the balanced-curve reader conclusion.
The namespace `PpcptoReaderSoundness` (module `PCP.MRAlmostLinear.Reader.Soundness`) proves
the finite three-event union-bound core; this theorem combines it with balancing curves, the
final tester, and the curve-reader list.

This is the outermost use of the Lemma 3.5 decoding statement, so the
low-degree-test side conditions appear here.  Three instances of
`PaperTightDecodingBudget` are needed, one per place the chain reaches the low-degree-test
decoding:

* `hbudgetTester` at `(m, d_poly)` — the final tester's own point check
  (`lemma62_finalTester_soundness` → `lemma35_largeAnswerTester_soundness`);
* `hbudgetReader` at `(3 d*, 3 d*)` — the per-subspace local reader
  (`lemma62_subspaceReader_soundness` → `lemma53_smallDimensionReader_soundness` at `m = 3`);
* `hbudgetCurve` at `(d*(kd), d*(kd))` — the curve reader
  (`lemma53_smallDimensionReader_soundness` at `m = 1`, degree `k d`).

None of the three is derivable from the others: they constrain `|F|` against
different degree parameters and `patchedStable` at different `d`.
-/
theorem lemma73_balancedCurveReader_soundness
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : Subfield F) [Fintype K] [Fintype Fˣ]
    {m d k N : ℕ}
    (hm : 3 ≤ m) (hd_low : 4 ≤ d) (hd_card : d ≤ Fintype.card F)
    (hbudgetTester : PaperTightDecodingBudget K m (readerPolynomialDegree d))
    (hbudgetReader : PaperTightDecodingBudget K (3 * degreeStar d) (3 * degreeStar d))
    (hbudgetCurve :
      PaperTightDecodingBudget K (degreeStar (k * d)) (degreeStar (k * d)))
    (hk_pos : 1 ≤ k) (hk_card : k + 1 ≤ Fintype.card F / 2)
    (hN : ((Fintype.card (Fin m → F) : ℕ) : ℝ) ≤ (N : ℝ))
    (curveScalars : Fin (k + 1) → F) (hcurveScalars : Function.Injective curveScalars)
    (testerScalars : Fin 2 → F) (htesterScalars : Function.Injective testerScalars)
    (curveReaderScalars : Fin (k + 2) → F)
    (hcurveReaderScalars : Function.Injective curveReaderScalars)
    (O : BalancedCurveReaderOracle K F m d k testerScalars curveReaderScalars)
    {δ : ℝ}
    (hδ : readerSoundnessThreshold K m d k ≤ δ) :
    ∃ Qs : Finset (MvPolynomial (Fin m) F),
      (∀ Q : MvPolynomial (Fin m) F, Q ∈ Qs →
        Q.totalDegree ≤ readerPolynomialDegree d) ∧
        ((Qs.card : ℝ) ≤ 72 / δ ^ (2 : ℕ)) ∧
        ∀ tuplePoint : Fin N → Fin k → PpcptoPoint F m,
          ∃ anchorPoint : Fin N → PpcptoPoint F m,
            eventProb (fun sample : Fin N × BalancedCurveReaderRand K F m
                (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
              balancedCurveReaderAccepts (K := K) (F := F) (m := m) (d := d)
                  (k := k) curveScalars testerScalars curveReaderScalars
                  O tuplePoint anchorPoint sample ∧
                ppcptoTupleOutputMissesGlobalList
                  (balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d)
                    (k := k) curveScalars testerScalars curveReaderScalars
                  O tuplePoint anchorPoint sample) Qs (tuplePoint sample.1)) ≤
            δ + readerSoundnessError K m d k N := by
  classical
  have hd_pos : 1 ≤ d := le_trans (by norm_num : 1 ≤ (4 : ℕ)) hd_low
  have hkd_low : 4 ≤ k * d := by
    nlinarith [hk_pos, hd_low]
  have hfinalThreshold :
      3 * Real.sqrt (largeAnswerTesterError K m (readerPolynomialDegree d)) ≤ δ / 2 :=
    readerSoundness_finalTesterThreshold (K := K) (m := m) (d := d) (k := k) hδ
  have hcurveReaderThreshold :
      smallDimensionReaderThreshold F 1 (k * d) ≤ δ / 2 :=
    readerSoundness_curveReaderThreshold (K := K) (m := m) (d := d) (k := k)
      hd_pos hd_card hk_pos hk_card hδ
  have hcurveReaderLists :=
    lemma53_smallDimensionReader_soundness (K := K) (F := F)
      (m := 1) (d := k * d) (k := k + 1)
      (by norm_num : 1 ≤ (1 : ℕ)) hkd_low (by simpa using hbudgetCurve) hk_card
      curveReaderScalars hcurveReaderScalars (δ := δ / 2) hcurveReaderThreshold
  rcases lemma62_finalTester_soundness (K := K) (m := m) (d := d)
      hm hd_low O.pointOracle hbudgetTester hbudgetReader testerScalars htesterScalars
      (δ := δ / 2) hfinalThreshold with
    ⟨Qs, hQsDeg, hQsCardHalf, hQsSound⟩
  have hQsCardFull : (Qs.card : ℝ) ≤ 72 / δ ^ (2 : ℕ) := by
    calc
      (Qs.card : ℝ) ≤ 18 / (δ / 2) ^ (2 : ℕ) := hQsCardHalf
      _ = 72 / δ ^ (2 : ℕ) := by ring
  refine ⟨Qs, hQsDeg, ?_, ?_⟩
  · exact hQsCardFull
  · intro tuplePoint
    rcases lemma73_balancingAnchors hN hk_card curveScalars hcurveScalars tuplePoint with
      ⟨anchorPoint, hbalance⟩
    refine ⟨anchorPoint, ?_⟩
    have hfinalClaim :=
      lemma73_finalTesterClaim (K := K) (m := m) (d := d) (k := k) (N := N)
        hN hk_card curveScalars hcurveScalars testerScalars curveReaderScalars O
        tuplePoint anchorPoint Qs (hfinal := hQsSound O.finalOracle) hbalance
    have hcurveListsAtTuple :
        ∀ i : Fin N,
          ∃ Cs : Finset (MvPolynomial (Fin 1) F),
            (∀ C : MvPolynomial (Fin 1) F, C ∈ Cs →
              C.totalDegree ≤ smallDimensionReaderDegree 1 (k * d)) ∧
              ((Cs.card : ℝ) ≤ 2 / (δ / 2)) ∧
              ∀ sampleScalar : F,
                eventProb (fun rand :
                    SmallDimensionReaderRand K F 1 (k * d)
                      (scalars := curveReaderScalars) =>
                  smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
                      (d := k * d) (k := k + 1)
                      curveReaderScalars
                      (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i))
                      (ppcptoCurveReaderScalarInput curveScalars sampleScalar)
                      rand ∧
                    ppcptoTupleOutputMissesGlobalList
                      (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
                        (d := k * d) (k := k + 1)
                        curveReaderScalars
                        (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i))
                        (ppcptoCurveReaderScalarInput curveScalars sampleScalar)
                        rand) Cs
                      (ppcptoCurveReaderScalarInput curveScalars sampleScalar)) ≤
                  δ / 2 + readerCurveListError K k d := by
      intro i
      rcases hcurveReaderLists
          (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i)) with
        ⟨Cs, hCsDeg, hCsCard, hCsSound⟩
      refine ⟨Cs, hCsDeg, hCsCard, ?_⟩
      intro sampleScalar
      simpa [smallDimensionReaderError_curve_eq_readerCurveListError] using
        hCsSound
          (ppcptoCurveReaderScalarInput curveScalars sampleScalar)
    let curveCandidates : Fin N → Finset (MvPolynomial (Fin 1) F) :=
      fun i => Classical.choose (hcurveListsAtTuple i)
    have hcurveCandidatesDeg :
        ∀ i : Fin N, ∀ C : MvPolynomial (Fin 1) F, C ∈ curveCandidates i →
          C.totalDegree ≤ readerCurveDegree k d := by
      intro i C hC
      have hdeg :=
        (Classical.choose_spec (hcurveListsAtTuple i)).1 C hC
      exact hdeg.trans (smallDimensionReaderDegree_one_mul_le_readerCurveDegree k d)
    have hcurveCandidatesCard :
        ∀ i : Fin N, ((curveCandidates i).card : ℝ) ≤ 4 / δ := by
      intro i
      exact card_le_four_div_of_card_le_two_div_half
        (Cs := curveCandidates i)
        (Classical.choose_spec (hcurveListsAtTuple i)).2.1
    have hcurveCandidatesSound :
        ∀ i : Fin N, ∀ sampleScalar : F,
          eventProb (fun rand :
              SmallDimensionReaderRand K F 1 (k * d)
                (scalars := curveReaderScalars) =>
            smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
                (d := k * d) (k := k + 1)
                curveReaderScalars
                (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i))
                (ppcptoCurveReaderScalarInput curveScalars sampleScalar)
                rand ∧
              ppcptoTupleOutputMissesGlobalList
                (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
                  (d := k * d) (k := k + 1)
                  curveReaderScalars
                  (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i))
                  (ppcptoCurveReaderScalarInput curveScalars sampleScalar)
                  rand) (curveCandidates i)
                (ppcptoCurveReaderScalarInput curveScalars sampleScalar)) ≤
            δ / 2 + readerCurveListError K k d := by
      intro i sampleScalar
      exact (Classical.choose_spec (hcurveListsAtTuple i)).2.2 sampleScalar
    have hk_lt_card : k < Fintype.card F := by
      exact (Nat.lt_succ_self k).trans_le (hk_card.trans (Nat.div_le_self _ _))
    let : Nonempty (PpcptoCurveBadScalars.NonForcedScalar (K := F)
        (ppcptoForcedScalars curveScalars)) :=
      ppcptoNonForcedScalarPoint_nonempty curveScalars hcurveScalars hk_lt_card
    have htester_card : 1 < Fintype.card F := by
      have hcard :
          Fintype.card (Fin 2) ≤ Fintype.card F :=
        Fintype.card_le_of_injective testerScalars htesterScalars
      simp at hcard
      omega
    let : Nonempty (PpcptoCurveBadScalars.NonForcedScalar (K := F)
        (ppcptoForcedScalars testerScalars)) :=
      ppcptoNonForcedScalarPoint_nonempty testerScalars htesterScalars htester_card
    have hcurveReader_card : k + 1 < Fintype.card F := by
      have hcard :
          Fintype.card (Fin (k + 2)) ≤ Fintype.card F :=
        Fintype.card_le_of_injective curveReaderScalars hcurveReaderScalars
      simp at hcard
      omega
    let : Nonempty (PpcptoCurveBadScalars.NonForcedScalar (K := F)
        (ppcptoForcedScalars curveReaderScalars)) :=
      ppcptoNonForcedScalarPoint_nonempty curveReaderScalars hcurveReaderScalars
        hcurveReader_card
    let pointRand : Theorem21PointRand K F m :=
      { t₀ := 1
        y₁ := fun _ => 0
        y₂ := fun _ => 0
        t₁ := 0
        t₂ := 0 }
    let subspacePointRand : Theorem21PointRand K F (3 * ppcptoDegreeStar d) :=
      { t₀ := 1
        y₁ := fun _ => 0
        y₂ := fun _ => 0
        t₁ := 0
        t₂ := 0 }
    let finalReaderRand : SmallDimensionReaderRand K F 3 d (scalars := testerScalars) :=
      ((fun _ => 0),
        Classical.choice
          (inferInstance : Nonempty
            (PpcptoCurveBadScalars.NonForcedScalar (K := F)
              (ppcptoForcedScalars testerScalars))),
        subspacePointRand)
    let curvePointRand :
        Theorem21PointRand K F (1 * ppcptoDegreeStar (k * d)) :=
      { t₀ := 1
        y₁ := fun _ => 0
        y₂ := fun _ => 0
        t₁ := 0
        t₂ := 0 }
    let curveReaderRand : SmallDimensionReaderRand K F 1 (k * d)
        (scalars := curveReaderScalars) :=
      ((fun _ => 0),
        Classical.choice
          (inferInstance : Nonempty
            (PpcptoCurveBadScalars.NonForcedScalar (K := F)
              (ppcptoForcedScalars curveReaderScalars))),
        curvePointRand)
    let : Nonempty (Theorem21PointRand K F m ×
        SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) :=
      ⟨(pointRand, finalReaderRand)⟩
    let : Nonempty (SmallDimensionReaderRand K F 1 (k * d)
        (scalars := curveReaderScalars)) :=
      ⟨curveReaderRand⟩
    have hN_pos : 0 < N := by
      have hcard_pos : 0 < ((Fintype.card (Fin m → F) : ℕ) : ℝ) := by
        simp [Nat.cast_pos, Fintype.card_pos]
      have hN_real_pos : 0 < (N : ℝ) := hcard_pos.trans_le hN
      exact_mod_cast hN_real_pos
    let : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    have hfinalOutsideFull :
        eventProb (fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          let curvePoint :=
            ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
              curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              (sample.2.1.1 0)
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
              testerScalars O.pointOracle O.finalOracle
              (curvePoint, sample.2.2.1) ∧
            ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint) ≤
          δ / 2 + readerBalanceError F m N + finalTesterErrorForDegree K m d := by
      let Scalar :=
        PpcptoCurveBadScalars.NonForcedScalar (K := F)
          (ppcptoForcedScalars curveScalars)
      let BareScalar := {t : F // t ∉ ppcptoForcedScalars curveScalars}
      let FinalAux :=
        Theorem21PointRand K F m ×
          SmallDimensionReaderRand K F 3 d (scalars := testerScalars)
      let CurveRand :=
        SmallDimensionReaderRand K F 1 (k * d) (scalars := curveReaderScalars)
      let scalarEquiv : Scalar ≃ BareScalar :=
      {
        toFun := fun x => ⟨x.1 0, x.2⟩
        invFun := fun t => ⟨fun _ : Fin 1 => t.1, t.2⟩
        left_inv := by
          intro x
          apply Subtype.ext
          funext i
          fin_cases i
          rfl
        right_inv := by
          intro t
          rfl
      }
      let sampleEquiv : (Fin N × Scalar) × FinalAux ≃ (Fin N × BareScalar) × FinalAux :=
        Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin N)) scalarEquiv)
          (Equiv.refl FinalAux)
      let E : Fin N → Scalar → FinalAux → Prop :=
        fun i sampleScalar finalRand =>
          let curvePoint :=
            ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
              curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint i)
              (sampleScalar.1 0)
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
              testerScalars O.pointOracle O.finalOracle
              (curvePoint, finalRand) ∧
            ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint
      have hscalar :
          eventProb (fun sample : (Fin N × Scalar) × FinalAux =>
            E sample.1.1 sample.1.2 sample.2) ≤
            δ / 2 + readerBalanceError F m N + finalTesterErrorForDegree K m d := by
        have heq :
            eventProb (fun sample : (Fin N × Scalar) × FinalAux =>
              E sample.1.1 sample.1.2 sample.2) =
              eventProb (fun sample : (Fin N × BareScalar) × FinalAux =>
                let curvePoint :=
                  ppcptoInterpolatingCurve
                    (Finset.univ : Finset (Fin (k + 1))) curveScalars
                    (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1.1)
                    sample.1.2.1
                finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
                    testerScalars O.pointOracle O.finalOracle
                    (curvePoint, sample.2) ∧
                  ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint) := by
          exact eventProb_equiv sampleEquiv _ _ (by intro sample; rfl)
        rw [heq]
        exact hfinalClaim
      have hignore :=
        eventProb_prod_fourth_ignore_last_eq
          (A := Fin N) (B := Scalar) (C := FinalAux) (D := CurveRand) E
      simpa [BalancedCurveReaderRand, E, Scalar, FinalAux, CurveRand] using
        hignore.trans_le hscalar
    have hcurveOutsideFull :
        eventProb (fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
              (d := k * d) (k := k + 1)
              curveReaderScalars
              (O.curveReader
                (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
              (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
              sample.2.2.2 ∧
            ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
                (d := k * d) (k := k + 1)
                curveReaderScalars
                (O.curveReader
                  (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
                (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
                sample.2.2.2)
              (curveCandidates sample.1)
              (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))) ≤
          δ / 2 + readerCurveListError K k d := by
      let E :
          Fin N → PpcptoCurveBadScalars.NonForcedScalar (K := F)
              (ppcptoForcedScalars curveScalars) →
            SmallDimensionReaderRand K F 1 (k * d)
              (scalars := curveReaderScalars) → Prop :=
        fun i sampleScalar rand =>
          smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
              (d := k * d) (k := k + 1)
              curveReaderScalars
              (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i))
              (ppcptoCurveReaderScalarInput curveScalars (sampleScalar.1 0))
              rand ∧
            ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
                (d := k * d) (k := k + 1)
                curveReaderScalars
                (O.curveReader (ppcptoBalancedNodePoint tuplePoint anchorPoint i))
                (ppcptoCurveReaderScalarInput curveScalars (sampleScalar.1 0))
                rand)
              (curveCandidates i)
              (ppcptoCurveReaderScalarInput curveScalars (sampleScalar.1 0))
      have hfiber :
          ∀ i sampleScalar,
            eventProb (fun rand :
                SmallDimensionReaderRand K F 1 (k * d)
                  (scalars := curveReaderScalars) =>
              E i sampleScalar rand) ≤ δ / 2 + readerCurveListError K k d := by
        intro i sampleScalar
        exact hcurveCandidatesSound i (sampleScalar.1 0)
      simpa [BalancedCurveReaderRand, E] using
        eventProb_prod_fourth_fiber_le
          (A := Fin N)
          (B := PpcptoCurveBadScalars.NonForcedScalar (K := F)
            (ppcptoForcedScalars curveScalars))
          (C :=
            Theorem21PointRand K F m ×
              SmallDimensionReaderRand K F 3 d (scalars := testerScalars))
          (D :=
            SmallDimensionReaderRand K F 1 (k * d)
              (scalars := curveReaderScalars))
          E hfiber
    have hreaderAgreementBranch :
        9 * Real.rpow
          (((readerCurveDegree k d : ℕ) : ℝ) / (Fintype.card F : ℝ))
          (1 / 6 : ℝ) ≤ δ := by
      have hbranch :
          9 * Real.rpow
            (((readerCurveDegree k d : ℕ) : ℝ) / (Fintype.card F : ℝ))
            (1 / 6 : ℝ) ≤ readerSoundnessThreshold K m d k := by
        unfold readerSoundnessThreshold
        exact le_max_right _ _
      exact hbranch.trans hδ
    have hcollisionNumeric :
        ∀ i : Fin N,
          (((curveCandidates i).card * Qs.card : ℕ) : ℝ) *
              (((readerCurveDegree k d : ℕ) : ℝ) /
                ((Fintype.card F - k : ℕ) : ℝ)) ≤
            readerAgreementError F k d := by
      intro i
      exact readerCollisionTerm_le_readerAgreementError
        (F := F) (k := k) (d := d)
        (curveCard := (curveCandidates i).card) (globalCard := Qs.card)
        hk_pos hd_pos hk_card hreaderAgreementBranch
        (hcurveCandidatesCard i) hQsCardFull
    have hcollisionFull :
        eventProb (fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          PpcptoReaderSoundness.badCurveScalar
            (K := F) (Finset.univ : Finset (Fin (k + 1))) curveScalars
            (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
            (curveCandidates sample.1) Qs
            (forbidden := ppcptoForcedScalars curveScalars) sample.2.1) ≤
          readerAgreementError F k d := by
      let Scalar :=
        PpcptoCurveBadScalars.NonForcedScalar (K := F)
          (ppcptoForcedScalars curveScalars)
      let RestRand :=
        (Theorem21PointRand K F m ×
          SmallDimensionReaderRand K F 3 d (scalars := testerScalars)) ×
          SmallDimensionReaderRand K F 1 (k * d) (scalars := curveReaderScalars)
      let Collision : Fin N → Scalar → Prop :=
        fun i sampleScalar =>
          PpcptoReaderSoundness.badCurveScalar
            (K := F) (Finset.univ : Finset (Fin (k + 1))) curveScalars
            (ppcptoBalancedNodePoint tuplePoint anchorPoint i)
            (curveCandidates i) Qs
            (forbidden := ppcptoForcedScalars curveScalars) sampleScalar
      have hforbidden : (ppcptoForcedScalars curveScalars).card < Fintype.card F := by
        rw [ppcptoForcedScalars_card curveScalars hcurveScalars]
        exact hk_lt_card
      have hcoord :
          Set.InjOn curveScalars (Finset.univ : Finset (Fin (k + 1))) := by
        intro i _hi j _hj hij
        exact hcurveScalars hij
      have hdegreeBudget :
          readerPolynomialDegree d *
              ((Finset.univ : Finset (Fin (k + 1))).card - 1) ≤
            readerCurveDegree k d := by
        simpa using
          readerPolynomialDegree_mul_forced_le_readerCurveDegree
            (k := k) (d := d) hk_pos
      have hfiber :
          ∀ i : Fin N,
            eventProb (fun sampleScalar : Scalar => Collision i sampleScalar) ≤
              readerAgreementError F k d := by
        intro i
        have hraw :=
          PpcptoReaderSoundness.badCurveScalar_prob_le_card_mul_degree_div_card_sub_card
            (K := F)
            (nodes := (Finset.univ : Finset (Fin (k + 1))))
            (coord := curveScalars)
            (point := ppcptoBalancedNodePoint tuplePoint anchorPoint i)
            hcoord (ppcptoForcedScalars curveScalars)
            (dpoly := readerPolynomialDegree d)
            (dcurve := readerCurveDegree k d)
            hforbidden hdegreeBudget (curveCandidates i) Qs
            (hcurveCandidatesDeg i) hQsDeg
        have hraw' :
            eventProb (fun sampleScalar : Scalar => Collision i sampleScalar) ≤
              (((curveCandidates i).card * Qs.card : ℕ) : ℝ) *
                (((readerCurveDegree k d : ℕ) : ℝ) /
                  ((Fintype.card F - k : ℕ) : ℝ)) := by
          simpa [Scalar, Collision, ppcptoForcedScalars_card curveScalars hcurveScalars]
            using hraw
        exact hraw'.trans (hcollisionNumeric i)
      have hlift :
          eventProb (fun sample : Fin N × (Scalar × RestRand) =>
            Collision sample.1 sample.2.1) ≤ readerAgreementError F k d := by
        apply eventProb_prod_rightAssoc_le_of_middle_fiber_bound
        intro i _rest
        exact hfiber i
      simpa [BalancedCurveReaderRand, Scalar, RestRand, Collision] using hlift
    have hpartition :
        ∀ sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d,
          (balancedCurveReaderAccepts (K := K) (F := F) (m := m) (d := d)
              (k := k) curveScalars testerScalars curveReaderScalars
              O tuplePoint anchorPoint sample ∧
            ppcptoTupleOutputMissesGlobalList
              (balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d)
                (k := k) curveScalars testerScalars curveReaderScalars
                O tuplePoint anchorPoint sample) Qs (tuplePoint sample.1)) →
          (let curvePoint :=
            ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
              curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              (sample.2.1.1 0)
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
              testerScalars O.pointOracle O.finalOracle
              (curvePoint, sample.2.2.1) ∧
            ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint) ∨
          (smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
              (d := k * d) (k := k + 1)
              curveReaderScalars
              (O.curveReader
                (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
              (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
              sample.2.2.2 ∧
            ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
                (d := k * d) (k := k + 1)
                curveReaderScalars
                (O.curveReader
                  (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
                (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
                sample.2.2.2)
              (curveCandidates sample.1)
              (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))) ∨
            PpcptoReaderSoundness.badCurveScalar
              (K := F) (Finset.univ : Finset (Fin (k + 1))) curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              (curveCandidates sample.1) Qs
              (forbidden := ppcptoForcedScalars curveScalars) sample.2.1 := by
      intro sample hbad
      exact
        balancedCurveReader_bad_imp_finalOutside_or_curveOutside_or_badCurveScalar
          (K := K) curveScalars hcurveScalars testerScalars curveReaderScalars
          O tuplePoint anchorPoint curveCandidates Qs sample hbad
    have hmain :=
      eventProb_union3_le_of_bounds
        (Bad := fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          balancedCurveReaderAccepts (K := K) (F := F) (m := m) (d := d)
              (k := k) curveScalars testerScalars curveReaderScalars
              O tuplePoint anchorPoint sample ∧
            ppcptoTupleOutputMissesGlobalList
              (balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d)
                (k := k) curveScalars testerScalars curveReaderScalars
                O tuplePoint anchorPoint sample) Qs (tuplePoint sample.1))
        (A := fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          let curvePoint :=
            ppcptoInterpolatingCurve (Finset.univ : Finset (Fin (k + 1)))
              curveScalars
              (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
              (sample.2.1.1 0)
          finalTesterAccepts (K := K) (F := F) (m := m) (d := d)
              testerScalars O.pointOracle O.finalOracle
              (curvePoint, sample.2.2.1) ∧
            ppcptoPointMissesGlobalList O.pointOracle Qs curvePoint)
        (B := fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          smallDimensionReaderAccepts (K := K) (F := F) (m := 1)
              (d := k * d) (k := k + 1)
              curveReaderScalars
              (O.curveReader
                (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
              (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
              sample.2.2.2 ∧
            ppcptoTupleOutputMissesGlobalList
              (smallDimensionReaderOutput (K := K) (F := F) (m := 1)
                (d := k * d) (k := k + 1)
                curveReaderScalars
                (O.curveReader
                  (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1))
                (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0))
                sample.2.2.2)
              (curveCandidates sample.1)
              (ppcptoCurveReaderScalarInput curveScalars (sample.2.1.1 0)))
        (C := fun sample : Fin N × BalancedCurveReaderRand K F m
            (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
          PpcptoReaderSoundness.badCurveScalar
            (K := F) (Finset.univ : Finset (Fin (k + 1))) curveScalars
            (ppcptoBalancedNodePoint tuplePoint anchorPoint sample.1)
            (curveCandidates sample.1) Qs
            (forbidden := ppcptoForcedScalars curveScalars) sample.2.1)
        (δA := δ / 2 + readerBalanceError F m N + finalTesterErrorForDegree K m d)
        (δB := δ / 2 + readerCurveListError K k d)
        (δC := readerAgreementError F k d)
        hpartition hfinalOutsideFull hcurveOutsideFull hcollisionFull
    calc
      eventProb (fun sample : Fin N × BalancedCurveReaderRand K F m
          (curveScalars := curveScalars) testerScalars curveReaderScalars d =>
        balancedCurveReaderAccepts (K := K) (F := F) (m := m) (d := d)
            (k := k) curveScalars testerScalars curveReaderScalars
            O tuplePoint anchorPoint sample ∧
          ppcptoTupleOutputMissesGlobalList
            (balancedCurveReaderOutput (K := K) (F := F) (m := m) (d := d)
              (k := k) curveScalars testerScalars curveReaderScalars
              O tuplePoint anchorPoint sample) Qs (tuplePoint sample.1))
          ≤
            (δ / 2 + readerBalanceError F m N + finalTesterErrorForDegree K m d) +
              (δ / 2 + readerCurveListError K k d) +
                readerAgreementError F k d := hmain
      _ = δ + readerSoundnessError K m d k N := by
            unfold readerSoundnessError
            ring

/-!
## Theorem 2

Theorem 2 of the paper is not stated in this file.  The structure `Theorem2VerifierFamily`
records only *extensional* behaviour (`validProof_iff_satisfiable`, `CompletenessOne`,
`Soundness`) plus asymptotic size inequalities, with no constraint that `verifier n` arises
from an actual polynomial-time construction.  So `Nonempty Theorem2VerifierFamily` is
provable by a verifier that decides satisfiability directly: take a single-cell proof type,
`acceptLocal`/`validProof` both equal to "`φ` is satisfiable", and all seven queries pointing
at the same dummy cell.  Every field of the structure holds for that construction, with no
low-degree extensions, readers, list decoding or Section 8 content, so that proposition is not
a statement of Theorem 2.

The reader-soundness analysis above (`lemma73_balancedCurveReader_soundness` and its
dependents) bounds the acceptance/list-decoding error of a given reader oracle, and
`PCP.MRAlmostLinear.HonestCompletenessFinal` proves honest reader completeness
(Lemma 7.2).  A statement of Theorem 2 additionally needs the Section 8 construction:

1. a fixed-parameter Section 8 oracle reduction (taking a
   `PCP.MRTwoQuery.Theorem7LowErrorPCPFamily η` source rather than the
   Dinur constraint graph, whose proof-size profile is the wrong shape here);
2. a finite serialization of `BalancedCurveReaderOracle` into a canonical,
   proof-independent finite address type;
3. an exact seven-query `QueryPCPVerifier` realization from that serialization;
4. the asymptotic parameter choice translating `readerSoundnessError` into the
   paper's `error n ≤ 2 ^ (-c * (log n)^α)` bound;
5. a theorem assembling these into a concrete verifier family built by that construction.

Such a construction has to supply the `PaperTightDecodingBudget` side conditions at the three
parameter instantiations named in `lemma73_balancedCurveReader_soundness`.
-/

end

end
end PCP.MRAlmostLinear
