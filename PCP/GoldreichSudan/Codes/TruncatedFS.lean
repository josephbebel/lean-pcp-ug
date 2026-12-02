import PCP.GoldreichSudan.Codes.FSCode
import PCP.GoldreichSudan.Codes.BlockCode
import PCP.GoldreichSudan.Codes.FriedlSudan
import PCP.ALMSS.Lemma66
import PCP.ALMSS.LineLocal
import PCP.BSVW03.LowDegree.IterationArithmetic
import Probability.Events.Zero
import Probability.Events.PoissonBinomial
import PCP.RobustLTC.CBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Bertrand
import Probability.Average.Fubini
import Probability.Average.Sigma
import Probability.Average.GroupDensity

/-!
# Goldreich–Sudan §3.2 — random truncation of the FS-code

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §3.2, "Random Truncation of the FS-Code": the code
`𝒞^{R_m}` obtained by keeping only the `n = O(|F|^m log|F|)` coordinates of the FS-code that
correspond to a randomly chosen family `R_m` of lines, its `F`-linearity, the two parameter
settings of GS §3.2, and Lemma 3.1 with the double-counting
argument of footnote 4 that carries its first stage.

## Modeling choices

* **`R_m` is an indexed family `R : Fin n → Line F m`, not a `Finset`.** GS's analysis is i.i.d.
  sampling of `n` lines ("a random subset of `O(|F|^m log|F|)` lines", GS §3.2, with
  Chernoff bounds over the sample), and the uniform distribution over
  `Fin n → Line F m` is exactly that. A `Finset` would make `n` itself a random variable and
  would force subtype `Fintype` instances on every downstream statement.
* **"Marked entries" are pairs `(j, t) ∈ Fin n × F`, not incidence pairs `(r, ℓ)`.** Footnote 4
  builds a table whose rows are the lines of `R_m` and whose columns are the
  points of `F^m`, marking `(r, ℓ)` when `r` lies on `ℓ`, and uses "exactly `|F|` entries in
  each row are marked". For a *parameterized* line that count is exact only when the line is
  nondegenerate (`dir ≠ 0`); indexing a marked entry by the parameter `t` at which the line
  hits the point makes the row count exactly `|F|` unconditionally, and is what the sampling of
  `f` uses ("`f(r) = w_ℓ(t)` where `r = ℓ(t)`").
* **`expectedDistFromPoly` is the expectation of `Δ(f, p)` computed by linearity of
  expectation**: since `f` is defined independently at each point, the
  expected fraction of points where `f` disagrees with `p` is the average over points `r` of the
  probability that the marked entry chosen in column `r` disagrees with `p`. That average is what
  footnote 4 computes, and `mem_colDisagreeSet_iff` ties it back to a sampled `f`.
* **The `o(1)` slack of Lemma 3.1 is carried by `LinearCodewordTester.RejectsFar`'s additive
  parameter** (`PCP.GoldreichSudan.Basic`), which exists precisely for GS's `Ω(ε) − o(1)`
  shape.

## Main definitions

* `truncEncode`, `truncCodewords`, `truncCode` — `𝒞^{R_m}`.
* `markedAt`, `UniformCover` — footnote 4's table and its uniformity hypothesis.
* `pointValue`, `PointChoice`, `randomFn` — GS's random function `f`.
* `colDisagreeSet`, `colDisagree`, `expectedDistFromPoly` — the expected distance of `f` from a
  fixed `p ∈ P_{m,d}` (footnote 4).
* `TruncRand`, `truncTester` — the codeword test for `𝒞^{R_m}`.
* `lineDisagree`, `distToLowDegree` — `D_ℓ(f)` and `Δ(f, P_{m,d})` of the second stage.

## Main results

* `truncEncode_linear`, `truncCode_isLinearCode` — `F`-linearity of the truncated code.
* `truncTester_perfectCompleteness` — the codeword test of GS §3.2 accepts every
  codeword with probability one.
* `footnote4` — **the double-counting bound `(1 − d/|F|)·ε ≤ E[Δ(f, p)]`**,
  from `card_agree_le` (a degree-`≤ d` polynomial identity)
  and the row/column counts of the marked table.
* `parameterSetting_one`, `parameterSetting_two` — the two parameter settings.
  Stated with the corrected eventual bounds (`ERRATA.md` E150) and proved by
  explicit binomial/Stirling estimates.
* `avg_lineDisagree_eq_bestLineFailRate` — the exact identification of GS's
  coefficient-vector minimum with Friedl--Sudan/ALMSS's canonical best-line
  failure rate.
* `pointVsLine_lowDegree` — the low-degree analysis of [1, 2, 17] at `|F| = Ω(d)`,
  proved through the Friedl--Sudan correction argument.
* The internal steps of GS Lemma 3.1 — point-first covered-point sampling, almost-uniform
  incidence tails, varying-fiber Chernoff bounds, finite polynomial/function unions, the
  sampled-line lower tail, and the four-tail-budget assembly — are proved below.
* `lemma3_1` — **Lemma 3.1**, proved in the corrected finite-rate form
  whose four tail hypotheses make the paper's two asymptotic `o(1)` terms explicit.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators
open scoped Topology

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d n : ℕ}

/-! ### The truncated code `𝒞^{R_m}` -/

/-- **The randomly truncated FS-code**: the projection of `𝒞` onto the `n`
lines listed by `R`, i.e. `𝒞^{R_m}(p)_ℓ = 𝒞(p)_ℓ` for `ℓ ∈ R_m`. -/
def truncEncode (d : ℕ) (R : Fin n → Line F m) (p : MvPolynomial (Fin m) F) :
    Fin n → Sym F (d + 1) :=
  fun j => fsEncode d p (R j)

/-- The set of codewords of `𝒞^{R_m}`. -/
def truncCodewords (d : ℕ) (R : Fin n → Line F m) : Set (Fin n → Sym F (d + 1)) :=
  {w | ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧ w = truncEncode d R p}

omit [Fintype F] [DecidableEq F] in
/-- **`F`-linearity of the truncated code**, inherited coordinatewise from
the FS-code: `𝒞^{R_m}(α'p' + α''p'')_ℓ = α'𝒞^{R_m}(p')_ℓ + α''𝒞^{R_m}(p'')_ℓ`. -/
theorem truncEncode_linear (R : Fin n → Line F m) (a b : F) (p q : MvPolynomial (Fin m) F) :
    truncEncode d R (a • p + b • q) = a • truncEncode d R p + b • truncEncode d R q := by
  funext j
  have := congrFun (fsEncode_linear (d := d) a b p q) (R j)
  simpa [truncEncode] using this

/-! ### The truncated code as a block code -/

/-- The truncated FS map with coefficient-vector messages and block-word outputs.  Its message
alphabet is `F`, while its output alphabet is `Sym F (d+1)`; this is the granularity used by the
two-query tester and is intentionally not the flattened `Code` below. -/
noncomputable def truncBlockCode (d : ℕ) (R : Fin n → Line F m) :
    BlockCode F (d + 1) (Fintype.card (ExpLE m d)) n where
  encode c :=
    truncEncode d R (msgPoly d fun e => c (Fintype.equivFin (ExpLE m d) e))

/-- The truncated block code is block-linear: a linear combination of coefficient vectors is
formed first (`msgPoly_linear`), and its polynomial is then evaluated on every retained line
(`truncEncode_linear`). -/
theorem truncBlockCode_isBlockLinearCode (d : ℕ) (R : Fin n → Line F m) :
    BlockCode.IsBlockLinearCode (truncBlockCode d R) := by
  intro a b p q
  have hc : (fun e =>
      (a • p + b • q) (Fintype.equivFin (ExpLE m d) e)) =
      a • (fun e => p (Fintype.equivFin (ExpLE m d) e)) +
        b • (fun e => q (Fintype.equivFin (ExpLE m d) e)) := by
    funext e
    simp
  change truncEncode d R (msgPoly d (fun e =>
      (a • p + b • q) (Fintype.equivFin (ExpLE m d) e))) =
    a • truncEncode d R (msgPoly d (fun e => p (Fintype.equivFin (ExpLE m d) e))) +
      b • truncEncode d R (msgPoly d (fun e => q (Fintype.equivFin (ExpLE m d) e)))
  rw [hc, msgPoly_linear, truncEncode_linear]

/-- The codewords of the truncated block code are exactly `truncCodewords`.  The
coefficient/monomial equivalence gives the reverse inclusion: every polynomial in `P_{m,d}` is
represented by exactly one coefficient vector. -/
theorem truncBlockCode_codewords_eq (d : ℕ) (R : Fin n → Line F m) :
    (BlockCode.codewords (truncBlockCode d R)) = truncCodewords d R := by
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨msgPoly d (fun e => c (Fintype.equivFin (ExpLE m d) e)),
      msgPoly_totalDegree_le _, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    let c₀ : ExpLE m d → F :=
      polySpaceCoeffEquiv (F := F) (m := m) (d := d)
        ⟨p, mem_polySpace.mpr hp⟩
    let c : Fin (Fintype.card (ExpLE m d)) → F :=
      fun i => c₀ ((Fintype.equivFin (ExpLE m d)).symm i)
    refine ⟨c, ?_⟩
    change truncEncode d R (msgPoly d (fun e => c (Fintype.equivFin (ExpLE m d) e))) =
      truncEncode d R p
    have hc : (fun e => c (Fintype.equivFin (ExpLE m d) e)) = c₀ := by
      funext e
      simp [c]
    rw [hc]
    have hp' : (msgPoly d c₀ : MvPolynomial (Fin m) F) = p := by
      exact congrArg Subtype.val
        ((polySpaceCoeffEquiv (F := F) (m := m) (d := d)).left_inv
          ⟨p, mem_polySpace.mpr hp⟩)
    rw [hp']

/-- The truncated code as a `Code` over the alphabet `F`, in the same coordinates as `fsCode`:
messages are the `binom(m+d, d)` coefficients of `p ∈ P_{m,d}`, codewords the `n·(d+1)` field
elements of `𝒞^{R_m}(p)`. -/
def truncCode (d : ℕ) (R : Fin n → Line F m) :
    Code F (Fintype.card (ExpLE m d)) (Fintype.card (Fin n × Fin (d + 1))) where
  encode c := fun j =>
    truncEncode d R (msgPoly d fun e => c (Fintype.equivFin (ExpLE m d) e))
      ((Fintype.equivFin (Fin n × Fin (d + 1))).symm j).1
      ((Fintype.equivFin (Fin n × Fin (d + 1))).symm j).2

omit [Fintype F] [DecidableEq F] in
/-- **`F`-linearity of the truncated code**, in the repository's
`IsLinearCode` form. -/
theorem truncCode_isLinearCode (R : Fin n → Line F m) : IsLinearCode (truncCode d R) := by
  intro a b p q
  funext j
  have hc : (fun e => a * p (Fintype.equivFin (ExpLE m d) e)
        + b * q (Fintype.equivFin (ExpLE m d) e))
      = a • (fun e => p (Fintype.equivFin (ExpLE m d) e))
        + b • (fun e => q (Fintype.equivFin (ExpLE m d) e)) := by
    funext e; simp
  simp only [truncCode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hc, msgPoly_linear, truncEncode_linear]
  simp

/-! ### The two parameter settings -/

/-- GS's `k = log|P_{m,d}| / log|Σ| = binom(m+d, m)/(d+1)` (Eq. (1)), as a
real number: it is in general not an integer. -/
def messageLength (m d : ℕ) : ℝ := (Nat.choose (m + d) m : ℝ) / (d + 1)

/-- GS's `n = |R_m| = O(|F|^m log|F|)`, with the implied constant explicit. -/
def truncLength (C : ℝ) (q m : ℕ) : ℝ := C * (q : ℝ) ^ m * Real.log q

/-! #### Asymptotic tools for the parameter settings

The two settings of GS §3.2 are estimates on `messageLength` (GS's `k`) and
`truncLength` (GS's `n`), and both rest on the binomial estimate `binom(m+d, m) ≈ (e·d/m)^m`.
The tools below are the division-free ingredients: Stirling's upper bound on `m!`, the resulting
lower bound on `messageLength`, and two soft facts (geometric decay beats polynomial growth, and
an eventual bound upgrades to a bound with a constant for every `m ≥ 2`). -/

/-- **Stirling's upper bound** (from mathlib's `Stirling.stirlingSeq'_antitone`), in the crude
division-free form used below: `k! · e^k ≤ e · k^{k+1}` (a weakening of `k! ≤ e·√k·(k/e)^k`). -/
theorem factorial_mul_exp_pow_le {k : ℕ} (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) * Real.exp 1 ^ k ≤ Real.exp 1 * (k : ℝ) ^ (k + 1) := by
  have hst : (Nat.factorial k : ℝ)
      ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpos : (0 : ℝ) <
        Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
      refine mul_pos ?_ ?_
      · exact Real.sqrt_pos.2 (by positivity)
      · positivity
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
    simp only [Function.comp_apply, Stirling.stirlingSeq_one] at h
    rw [Stirling.stirlingSeq] at h
    rw [div_le_iff₀ hpos] at h
    refine h.trans_eq ?_
    have h2 : Real.sqrt (2 * ((j + 1 : ℕ) : ℝ))
        = Real.sqrt 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
    have h3 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [h2]
    field_simp
  have hsqrt : Real.sqrt k ≤ (k : ℝ) :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hk))
  have hexp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  calc (Nat.factorial k : ℝ) * Real.exp 1 ^ k
      ≤ (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) * Real.exp 1 ^ k :=
        mul_le_mul_of_nonneg_right hst (by positivity)
    _ = Real.exp 1 * Real.sqrt k * (k : ℝ) ^ k := by
        rw [div_pow]
        field_simp
    _ ≤ Real.exp 1 * (k : ℝ) * (k : ℝ) ^ k := by
        have : (0 : ℝ) ≤ (k : ℝ) ^ k := by positivity
        have := mul_le_mul_of_nonneg_left hsqrt hexp.le
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) k]
    _ = Real.exp 1 * (k : ℝ) ^ (k + 1) := by ring

/-- GS's `k` is positive. -/
theorem messageLength_pos (m d : ℕ) : 0 < messageLength m d := by
  have hc : (0 : ℝ) < ((m + d).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right m d)
  exact div_pos hc (by positivity)

/-! ### The exact degree used by the inner concatenation -/

/-- The paper's asymptotic `d = m^e` parameter can be replaced by the exact
concatenation-compatible degree `d = m^e - 1` without changing the outer message scale by more
than a factor of two.  This is the finite arithmetic correction needed because
`InnerMultilinear.concatEncode` requires `d + 1 = h^d'`. -/
theorem messageLength_pred_compare (m e : ℕ) (hm : 2 ≤ m) (he : 1 < e) :
    messageLength m (m ^ e - 1) ≤ messageLength m (m ^ e) ∧
      messageLength m (m ^ e) ≤ 2 * messageLength m (m ^ e - 1) := by
  let D : ℕ := m ^ e
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_pow₀ (by omega)
  have hchoose := Nat.choose_mul_succ_eq (m + D - 1) m
  have hidx : m + D - 1 + 1 = m + D := by omega
  have hsub : m + D - m = D := by omega
  rw [hidx, hsub] at hchoose
  have hchooseR :
      (Nat.choose (m + D - 1) m : ℝ) * (m + D) =
        (Nat.choose (m + D) m : ℝ) * D := by
    exact_mod_cast hchoose
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (Nat.zero_lt_of_lt hD)
  have hD1pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hsum : m + (D - 1) = m + D - 1 := by omega
  have hDm : D - 1 + 1 = D := by omega
  have hDmR : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast hDm
  have hratio :
      messageLength m D = messageLength m (D - 1) * ((m : ℝ) + D) / (D + 1) := by
    unfold messageLength
    rw [hsum, hDmR]
    field_simp [hDpos.ne', hD1pos.ne']
    nlinarith [hchooseR]
  have hratio_lower : (1 : ℝ) ≤ ((m : ℝ) + D) / (D + 1) := by
    apply (le_div_iff₀ hD1pos).2
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hratio_upper : ((m : ℝ) + D) / (D + 1) ≤ 2 := by
    apply (div_le_iff₀ hD1pos).2
    have hmD : (m : ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (Nat.le_pow (show 0 < e by omega))
    linarith
  have hleft : messageLength m (D - 1) ≤ messageLength m D := by
    rw [hratio]
    have hM : 0 ≤ messageLength m (D - 1) := (messageLength_pos _ _).le
    have hmul := mul_le_mul_of_nonneg_left hratio_lower hM
    have hmul' : messageLength m (D - 1) ≤
        messageLength m (D - 1) * (((m : ℝ) + D) / (D + 1)) := by
      simpa using hmul
    exact hmul'.trans_eq (by ring)
  have hright : messageLength m D ≤ 2 * messageLength m (D - 1) := by
    rw [hratio]
    have hM : 0 ≤ messageLength m (D - 1) := (messageLength_pos _ _).le
    have hmul := mul_le_mul_of_nonneg_right hratio_upper hM
    calc
      messageLength m (D - 1) * ((m : ℝ) + D) / (D + 1) =
          (((m : ℝ) + D) / (D + 1)) * messageLength m (D - 1) := by ring
      _ ≤ 2 * messageLength m (D - 1) := by exact hmul
  have hpred : m ^ e - 1 = D - 1 := by simp [D]
  have hbase : m ^ e = D := by rfl
  constructor
  · simpa [hbase, hpred] using hleft
  · simpa [hbase, hpred] using hright

/-- **The binomial lower bound behind GS's `k ≈ (d/m)^m`**, in the
division-free form used below: `d^m · e^m ≤ e · (d+1) · m^{m+1} · k`.

This is `binom(m+d, m) ≥ (d+1)^m / m!` (descending-factorial bound) combined with Stirling's
`m! ≤ e·m^{m+1}/e^m`. -/
theorem messageLength_lower_bound {m d : ℕ} (hm : 1 ≤ m) :
    (d : ℝ) ^ m * Real.exp 1 ^ m
      ≤ Real.exp 1 * ((d : ℝ) + 1) * (m : ℝ) ^ (m + 1) * messageLength m d := by
  have hchooseN : (d + 1) ^ m ≤ Nat.factorial m * (m + d).choose m := by
    have h1 := Nat.pow_sub_le_descFactorial (m + d) m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    have hsub : m + d + 1 - m = d + 1 := by omega
    rwa [hsub] at h1
  have hchoose : ((d : ℝ) + 1) ^ m ≤ (Nat.factorial m : ℝ) * ((m + d).choose m : ℝ) := by
    exact_mod_cast hchooseN
  have hd : (d : ℝ) ^ m ≤ ((d : ℝ) + 1) ^ m := by
    gcongr
    linarith
  have hcnn : (0 : ℝ) ≤ ((m + d).choose m : ℝ) := by positivity
  have hml : Real.exp 1 * ((d : ℝ) + 1) * (m : ℝ) ^ (m + 1) * messageLength m d
      = Real.exp 1 * (m : ℝ) ^ (m + 1) * ((m + d).choose m : ℝ) := by
    unfold messageLength
    field_simp
  rw [hml]
  calc (d : ℝ) ^ m * Real.exp 1 ^ m
      ≤ ((Nat.factorial m : ℝ) * ((m + d).choose m : ℝ)) * Real.exp 1 ^ m :=
        mul_le_mul_of_nonneg_right (hd.trans hchoose) (by positivity)
    _ = ((Nat.factorial m : ℝ) * Real.exp 1 ^ m) * ((m + d).choose m : ℝ) := by ring
    _ ≤ (Real.exp 1 * (m : ℝ) ^ (m + 1)) * ((m + d).choose m : ℝ) :=
        mul_le_mul_of_nonneg_right (factorial_mul_exp_pow_le hm) hcnn
    _ = Real.exp 1 * (m : ℝ) ^ (m + 1) * ((m + d).choose m : ℝ) := by ring

/-- Geometric decay beats polynomial growth: `B·m^N·ρ^m ≤ 1` for all large `m`. -/
theorem eventually_pow_mul_geom_le_one (B : ℝ) (N : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop, B * (m : ℝ) ^ N * ρ ^ m ≤ 1 := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ N * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  have htend : Filter.Tendsto (fun n : ℕ => B * ((n : ℝ) ^ N * ρ ^ n))
      Filter.atTop (nhds (B * 0)) := (hsum.tendsto_atTop_zero).const_mul B
  rw [mul_zero] at htend
  filter_upwards [htend.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with m hm
  simpa [mul_assoc] using hm

/-! #### The first-stage tail at GS's parameter-setting-one scale -/

/-- The first polynomial-union budget in the proof of GS Lemma 3.1.

At the corrected finite field scale `8192 * m^m ≤ q ≤ 16384 * m^m`, the complete union over
all degree-`≤ m^m` polynomials is eventually bounded by `1/2`.  This is the first-stage
specialization of the finite budget exposed by `lemma3_1_of_tail_budget`; it keeps the full
polynomial union and the exponential Chernoff factor, rather than replacing the paper's
aggregate tail by a pointwise estimate. -/
theorem eventually_firstStageBudget_parameter_one (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      (q : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) ≤ 1 / 2 := by
  have hgeom := eventually_pow_mul_geom_le_one (60 / γ) 2
    (ρ := (1 / 4096 : ℝ)) (by positivity) (by norm_num)
  have hpow : ∀ᶠ m : ℕ in Filter.atTop,
      30 * Real.log 2 / γ ≤ (8192 : ℝ) ^ m := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 8192 by norm_num)
    exact ht.eventually_ge_atTop _
  filter_upwards [hgeom, hpow, Filter.eventually_ge_atTop 14] with m hgeom hmPow hm14
  intro q hm2 hqLower hqUpper
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hmRpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1R
  have hlogm_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmRpos
    linarith
  have hmlepow : (m : ℝ) ≤ (m : ℝ) ^ m := by
    calc
      (m : ℝ) = (m : ℝ) ^ 1 := by simp
      _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ hm1R hm1
  have hmsum : (m : ℝ) + (m : ℝ) ^ m ≤ 2 * (m : ℝ) ^ m := by
    nlinarith
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℝ) < 8192 * (m : ℝ) ^ m := by positivity
    exact lt_of_lt_of_le this hqLowerR
  have hqone : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have hchoose : Nat.choose (m + m ^ m) (m ^ m) ≤ (m + m ^ m) ^ m := by
    calc
      Nat.choose (m + m ^ m) (m ^ m) = Nat.choose (m + m ^ m) m := by
        simpa using (Nat.choose_symm (n := m + m ^ m) (k := m) (by omega))
      _ ≤ (m + m ^ m) ^ m := Nat.choose_le_pow _ _
  have hchooseR :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) ≤
        ((m : ℝ) + (m : ℝ) ^ m) ^ m := by
    exact_mod_cast hchoose
  have hA :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) ≤
        (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
    calc
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ)
          ≤ ((m : ℝ) + (m : ℝ) ^ m) ^ m := hchooseR
      _ ≤ (2 * (m : ℝ) ^ m) ^ m :=
        pow_le_pow_left₀ (by positivity) hmsum m
      _ = (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
        rw [mul_pow, ← pow_mul]
  have hlog16384 : Real.log (16384 : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (16384 : ℝ) = Real.log ((2 : ℝ) ^ 14) := by norm_num
      _ = (14 : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * Real.log (m : ℝ) := by
        gcongr
      _ ≤ (m : ℝ) * Real.log (m : ℝ) := by
        gcongr
        exact_mod_cast hm14
  have hlogq : Real.log (q : ℝ) ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (q : ℝ) ≤ Real.log (16384 * (m : ℝ) ^ m) :=
        Real.log_le_log hqpos hqUpperR
      _ = Real.log (16384 : ℝ) + (m : ℝ) * Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
        nlinarith [hlog16384]
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  have hU0 : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by positivity
  have hlogfactor : 2 * (m : ℝ) * Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    nlinarith [hlogm_le_m, hmRpos]
  have hAlog :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) ≤
        2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) := by
    calc
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ)
          ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hA hlogq0
      _ ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) *
          (2 * (m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogq hU0
      _ ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) * (2 * (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlogfactor hU0
      _ = 2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) := by ring
  have h4096pos : (0 : ℝ) < (4096 : ℝ) ^ m := by positivity
  have hgeom' : (60 / γ) * (m : ℝ) ^ 2 ≤ (4096 : ℝ) ^ m := by
    calc
      (60 / γ) * (m : ℝ) ^ 2 =
          ((60 / γ) * (m : ℝ) ^ 2 * (1 / 4096 : ℝ) ^ m) *
            (4096 : ℝ) ^ m := by
        rw [one_div_pow]
        field_simp
      _ ≤ 1 * (4096 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hgeom (le_of_lt h4096pos)
      _ = (4096 : ℝ) ^ m := by ring
  have hgeom'' : 2 * (m : ℝ) ^ 2 ≤ (γ / 30) * (4096 : ℝ) ^ m := by
    calc
      2 * (m : ℝ) ^ 2 = (γ / 30) * ((60 / γ) * (m : ℝ) ^ 2) := by
        field_simp
        ring
      _ ≤ (γ / 30) * (4096 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hgeom' (by positivity)
  have hbase : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by positivity
  have hbaseBudget :
      2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) ≤
        (γ / 30) * (4096 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) :=
    mul_le_mul_of_nonneg_right hgeom'' hbase
  have hqPow :
      (8192 : ℝ) ^ m * (m : ℝ) ^ (m * m) ≤ (q : ℝ) ^ m := by
    calc
      (8192 : ℝ) ^ m * (m : ℝ) ^ (m * m) =
          (8192 * (m : ℝ) ^ m) ^ m := by
            rw [mul_pow, ← pow_mul]
      _ ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqLowerR m
  have h4096two : (4096 : ℝ) ^ m * (2 : ℝ) ^ m = (8192 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  have hbudget :
      2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) ≤
        (γ / 30) * (q : ℝ) ^ m := by
    calc
      2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) ≤
          (γ / 30) * (4096 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ (m * m)) :=
        hbaseBudget
      _ = (γ / 30) * ((4096 : ℝ) ^ m * (2 : ℝ) ^ m *
          (m : ℝ) ^ (m * m)) := by ring
      _ = (γ / 30) * ((8192 : ℝ) ^ m * (m : ℝ) ^ (m * m)) := by
        rw [h4096two]
      _ ≤ (γ / 30) * (q : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hqPow (by positivity)
  have hexponent :
      (Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) -
          (1 / 15 : ℝ) * γ * (q : ℝ) ^ m ≤
        -Real.log 2 := by
    have hqPow8192 : (8192 : ℝ) ^ m ≤ (q : ℝ) ^ m := by
      have hq8192 : (8192 : ℝ) ≤ (q : ℝ) := by
        have hmPowOne : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ hm1R
        nlinarith [hqLowerR]
      exact pow_le_pow_left₀ (by norm_num) hq8192 m
    have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2le : Real.log 2 ≤ (γ / 30) * (q : ℝ) ^ m := by
      calc
        Real.log 2 = (γ / 30) * (30 * Real.log 2 / γ) := by field_simp
        _ ≤ (γ / 30) * (8192 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hmPow (by positivity)
        _ ≤ (γ / 30) * (q : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hqPow8192 (by positivity)
    nlinarith [hAlog, hbudget, hlog2le]
  have hqpow_exp :
      (q : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) =
        Real.exp ((Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
    ring
  have hwhole :
      (q : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) =
        Real.exp ((Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) -
          (1 / 15 : ℝ) * γ * (q : ℝ) ^ m) := by
    rw [hqpow_exp, ← Real.exp_add]
    congr 1
  rw [hwhole]
  calc
    Real.exp ((Nat.choose (m + m ^ m) (m ^ m) : ℝ) * Real.log (q : ℝ) -
        (1 / 15 : ℝ) * γ * (q : ℝ) ^ m) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr hexponent
    _ = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num

/-! #### The first-stage tail at the fixed-exponent parameter-setting-two scale -/

/-- The first polynomial-union budget for the Part 2 degree `d = m^e - 1`.

This is the same complete union used by `lemma3_1_of_tail_budget`, now with fixed `e > 1`
rather than the parameter-one specialization `e = m`.  The binomial symmetry leaves the fixed
`m` index, so the exponential field window dominates the union uniformly over every
`8192 * m^e ≤ q ≤ 16384 * m^e`. -/
theorem eventually_firstStageBudget_parameter_two (e : ℕ) (he : 1 < e) (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ e ≤ q → q ≤ 16384 * m ^ e →
      (q : ℝ) ^ Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) ≤ 1 / 2 := by
  have hgeom := eventually_pow_mul_geom_le_one
    (30 * ((e : ℝ) + 14) / γ) 1 (ρ := (1 / 4096 : ℝ))
    (by positivity) (by norm_num)
  have hpow : ∀ᶠ m : ℕ in Filter.atTop,
      30 * Real.log 2 / γ ≤ (8192 : ℝ) ^ m := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 8192 by norm_num)
    exact ht.eventually_ge_atTop _
  filter_upwards [hgeom, hpow, Filter.eventually_ge_atTop 14] with
      m hgeom hmPow hm14
  intro q hm2' hqLower hqUpper
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
  have hmRpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1R
  have hlogm_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmRpos
    linarith
  have hmpow : m ≤ m ^ e := by
    have hnat : m ^ 1 ≤ m ^ e := pow_le_pow_right₀ (show 1 ≤ m by omega) (by omega)
    simpa using hnat
  have hDpos : 1 ≤ m ^ e := by
    exact one_le_pow₀ (show 1 ≤ m by omega)
  have hsumNat : m + (m ^ e - 1) ≤ 2 * m ^ e := by omega
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ e ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ e := by
    exact_mod_cast hqUpper
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have hqLowerPos : (0 : ℝ) < 8192 * (m : ℝ) ^ e := by positivity
    exact lt_of_lt_of_le hqLowerPos hqLowerR
  have hDposR : (1 : ℝ) ≤ (m : ℝ) ^ e := by exact_mod_cast hDpos
  have hqone : (1 : ℝ) ≤ (q : ℝ) := by
    nlinarith [hqLowerR, hDposR]
  have hchoose : Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) ≤
      (m + (m ^ e - 1)) ^ m := by
    calc
      Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) =
          Nat.choose (m + (m ^ e - 1)) m := by
        simpa using (Nat.choose_symm (n := m + (m ^ e - 1)) (k := m) (by omega))
      _ ≤ (m + (m ^ e - 1)) ^ m := Nat.choose_le_pow _ _
  have hchooseR :
      (Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) ≤
        ((m + (m ^ e - 1) : ℕ) : ℝ) ^ m := by
    exact_mod_cast hchoose
  have hsumR : ((m + (m ^ e - 1) : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ e := by
    exact_mod_cast hsumNat
  have hA :
      (Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) ≤
        (2 : ℝ) ^ m * (m : ℝ) ^ (e * m) := by
    calc
      (Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ)
          ≤ ((m + (m ^ e - 1) : ℕ) : ℝ) ^ m := hchooseR
      _ ≤ (2 * (m : ℝ) ^ e) ^ m :=
        pow_le_pow_left₀ (by positivity) hsumR m
      _ = (2 : ℝ) ^ m * (m : ℝ) ^ (e * m) := by
        rw [mul_pow, ← pow_mul]
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 * Real.log (m : ℝ) := by
    calc
      Real.log (16384 : ℝ) = Real.log ((2 : ℝ) ^ 14) := by norm_num
      _ = (14 : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * Real.log (m : ℝ) := by
        gcongr
  have hlogq : Real.log (q : ℝ) ≤ ((e : ℝ) + 14) * Real.log (m : ℝ) := by
    calc
      Real.log (q : ℝ) ≤ Real.log (16384 * (m : ℝ) ^ e) :=
        Real.log_le_log hqpos hqUpperR
      _ = Real.log (16384 : ℝ) + (e : ℝ) * Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ ((e : ℝ) + 14) * Real.log (m : ℝ) := by
        nlinarith [hlog16384]
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqone
  have hU0 : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (e * m) := by positivity
  have hlogfactor : ((e : ℝ) + 14) * Real.log (m : ℝ) ≤
      ((e : ℝ) + 14) * (m : ℝ) := by
    exact mul_le_mul_of_nonneg_left hlogm_le_m (by positivity)
  have hAlog :
      (Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) * Real.log (q : ℝ) ≤
        ((e : ℝ) + 14) * (m : ℝ) *
          ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) := by
    calc
      (Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) * Real.log (q : ℝ)
          ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hA hlogq0
      _ ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) *
          (((e : ℝ) + 14) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogq hU0
      _ ≤ ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) *
          (((e : ℝ) + 14) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogfactor hU0
      _ = ((e : ℝ) + 14) * (m : ℝ) *
          ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) := by ring
  have hgeom' : ((e : ℝ) + 14) * (m : ℝ) ≤
      (γ / 30) * (4096 : ℝ) ^ m := by
    calc
      ((e : ℝ) + 14) * (m : ℝ) =
          ((30 * ((e : ℝ) + 14) / γ) * (m : ℝ) *
            (1 / 4096 : ℝ) ^ m) * ((γ / 30) * (4096 : ℝ) ^ m) := by
        rw [one_div_pow]
        field_simp
      _ ≤ 1 * ((γ / 30) * (4096 : ℝ) ^ m) := by
        have hgeom1 :
            (30 * ((e : ℝ) + 14) / γ) * (m : ℝ) *
              (1 / 4096 : ℝ) ^ m ≤ 1 := by
          simpa using hgeom
        exact mul_le_mul_of_nonneg_right hgeom1 (by positivity)
      _ = (γ / 30) * (4096 : ℝ) ^ m := by ring
  have hbase : 0 ≤ (2 : ℝ) ^ m * (m : ℝ) ^ (e * m) := by positivity
  have hbaseBudget :
      ((e : ℝ) + 14) * (m : ℝ) * ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) ≤
        (γ / 30) * (4096 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) :=
    mul_le_mul_of_nonneg_right hgeom' hbase
  have hqPow :
      (8192 : ℝ) ^ m * (m : ℝ) ^ (e * m) ≤ (q : ℝ) ^ m := by
    calc
      (8192 : ℝ) ^ m * (m : ℝ) ^ (e * m) =
          (8192 * (m : ℝ) ^ e) ^ m := by
            rw [mul_pow, ← pow_mul]
      _ ≤ (q : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqLowerR m
  have h4096two : (4096 : ℝ) ^ m * (2 : ℝ) ^ m = (8192 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  have hbudget :
      ((e : ℝ) + 14) * (m : ℝ) * ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) ≤
        (γ / 30) * (q : ℝ) ^ m := by
    calc
      ((e : ℝ) + 14) * (m : ℝ) * ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) ≤
          (γ / 30) * (4096 : ℝ) ^ m * ((2 : ℝ) ^ m * (m : ℝ) ^ (e * m)) :=
        hbaseBudget
      _ = (γ / 30) * ((4096 : ℝ) ^ m * (2 : ℝ) ^ m *
          (m : ℝ) ^ (e * m)) := by ring
      _ = (γ / 30) * ((8192 : ℝ) ^ m * (m : ℝ) ^ (e * m)) := by
        rw [h4096two]
      _ ≤ (γ / 30) * (q : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hqPow (by positivity)
  have hexponent :
      (Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) * Real.log (q : ℝ) -
          (1 / 15 : ℝ) * γ * (q : ℝ) ^ m ≤ -Real.log 2 := by
    have hqPow8192 : (8192 : ℝ) ^ m ≤ (q : ℝ) ^ m := by
      have hq8192 : (8192 : ℝ) ≤ (q : ℝ) := by
        have hmPowOne : (1 : ℝ) ≤ (m : ℝ) ^ e := one_le_pow₀ hm1R
        nlinarith [hqLowerR]
      exact pow_le_pow_left₀ (by norm_num) hq8192 m
    have hlog2le : Real.log 2 ≤ (γ / 30) * (q : ℝ) ^ m := by
      calc
        Real.log 2 = (γ / 30) * (30 * Real.log 2 / γ) := by field_simp
        _ ≤ (γ / 30) * (8192 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hmPow (by positivity)
        _ ≤ (γ / 30) * (q : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hqPow8192 (by positivity)
    nlinarith [hAlog, hbudget, hlog2le]
  have hqpow_exp :
      (q : ℝ) ^ Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) =
        Real.exp ((Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) *
          Real.log (q : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
    ring
  have hwhole :
      (q : ℝ) ^ Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) *
          Real.exp (-((1 / 15 : ℝ) * γ * (q : ℝ) ^ m)) =
        Real.exp ((Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) *
            Real.log (q : ℝ) - (1 / 15 : ℝ) * γ * (q : ℝ) ^ m) := by
    rw [hqpow_exp, ← Real.exp_add]
    congr 1
  rw [hwhole]
  calc
    Real.exp ((Nat.choose (m + (m ^ e - 1)) (m ^ e - 1) : ℝ) * Real.log (q : ℝ) -
        (1 / 15 : ℝ) * γ * (q : ℝ) ^ m) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr hexponent
    _ = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num

/-- Eventually, every field size in the corrected parameter-one window satisfies
`q < exp(m^m)`, the field-size hypothesis of GS Lemma 3.1. -/
theorem eventually_fieldSize_parameter_one :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      (q : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  filter_upwards [Filter.eventually_ge_atTop 14] with m hm14
  intro q hm2 hqLower hqUpper
  have hm1 : 1 ≤ m := by omega
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm14R : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm14
  have hmRpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have : (0 : ℝ) < 8192 * (m : ℝ) ^ m := by positivity
    exact lt_of_lt_of_le this hqLowerR
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1R
  have hlogm_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmRpos
    linarith
  have hlog16384 : Real.log (16384 : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (16384 : ℝ) = Real.log ((2 : ℝ) ^ 14) := by norm_num
      _ = (14 : ℝ) * Real.log 2 := by
        rw [Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * Real.log (m : ℝ) := by
        gcongr
      _ ≤ (m : ℝ) * Real.log (m : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm14) hlogm0
  have hlogq : Real.log (q : ℝ) ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
    calc
      Real.log (q : ℝ) ≤ Real.log (16384 * (m : ℝ) ^ m) :=
        Real.log_le_log hqpos hqUpperR
      _ = Real.log (16384 : ℝ) + (m : ℝ) * Real.log (m : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 2 * (m : ℝ) * Real.log (m : ℝ) := by
        nlinarith [hlog16384]
  have hlogfactor : 2 * (m : ℝ) * Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    nlinarith [hlogm_le_m, hmRpos]
  have hm3lt : 2 * (m : ℝ) ^ 2 < (m : ℝ) ^ 3 := by
    have hdiff : 0 < (m : ℝ) - 2 := by linarith [hm14R]
    have hmul : 0 < ((m : ℝ) - 2) * (m : ℝ) ^ 2 :=
      mul_pos hdiff (by positivity)
    nlinarith [hmul]
  have hm3le : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ m := by
    exact pow_le_pow_right₀ hm1R (by omega)
  have hlogq_lt : Real.log (q : ℝ) < (m : ℝ) ^ m := by
    nlinarith [hlogq, hlogfactor, hm3lt, hm3le]
  exact Real.lt_exp_of_log_lt hlogq_lt

/-- Eventually, Bertrand's theorem supplies a prime field size in the corrected parameter-one
window, and the resulting size satisfies the field-size hypothesis of GS Lemma 3.1. -/
theorem eventually_primeField_parameter_one :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, Nat.Prime q ∧
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) := by
  filter_upwards [eventually_fieldSize_parameter_one, Filter.eventually_ge_atTop 2] with m hfield hm2
  have hbase : 0 < 8192 * m ^ m := by positivity
  obtain ⟨q, hqprime, hqLower, hqUpper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (8192 * m ^ m) (Nat.ne_of_gt hbase)
  have hqLower' : 8192 * m ^ m ≤ q := Nat.le_of_lt hqLower
  have hqUpper' : q ≤ 16384 * m ^ m := by
    calc
      q ≤ 2 * (8192 * m ^ m) := hqUpper
      _ = 16384 * m ^ m := by ring
  refine ⟨q, hqprime, hqLower', hqUpper', ?_⟩
  exact hfield q hm2 hqLower' hqUpper'

/-- An eventual bound upgrades to a bound with a multiplicative constant valid for every
`m ≥ 2`: the finitely many exceptional `m` are absorbed into the constant. -/
theorem exists_const_of_eventually_le {f g : ℕ → ℝ} (hg : ∀ m, 2 ≤ m → 0 < g m)
    (h : ∀ᶠ m in Filter.atTop, f m ≤ g m) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ m, 2 ≤ m → f m ≤ C' * g m := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
  refine ⟨1 + ∑ i ∈ Finset.range M, |f i / g i|, by positivity, ?_⟩
  intro m hm
  have hgm := hg m hm
  have hsum : (0 : ℝ) ≤ ∑ i ∈ Finset.range M, |f i / g i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  rcases le_or_gt M m with hmM | hmM
  · have h1 : f m ≤ g m := hM m hmM
    nlinarith
  · rw [← div_le_iff₀ hgm]
    calc f m / g m ≤ |f m / g m| := le_abs_self _
      _ ≤ ∑ i ∈ Finset.range M, |f i / g i| :=
          Finset.single_le_sum (f := fun i => |f i / g i|) (fun i _ => abs_nonneg _)
            (Finset.mem_range.mpr hmM)
      _ ≤ 1 + ∑ i ∈ Finset.range M, |f i / g i| := by linarith

/-- Taking `a`-th roots: `A^a ≤ k^{a+1}` gives `A ≤ k^{(a+1)/a}`. -/
theorem le_rpow_div_of_pow_le {A k : ℝ} {a : ℕ} (ha : 1 ≤ a) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (h : A ^ a ≤ k ^ (a + 1)) : A ≤ k ^ (((a : ℝ) + 1) / (a : ℝ)) := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hAeq : A = (A ^ a) ^ ((a : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast A a, ← Real.rpow_mul hA, mul_inv_cancel₀ hapos.ne', Real.rpow_one]
  have hkeq : (k ^ (a + 1)) ^ ((a : ℝ)⁻¹) = k ^ (((a : ℝ) + 1) / (a : ℝ)) := by
    rw [← Real.rpow_natCast k (a + 1), ← Real.rpow_mul hk]
    push_cast
    rw [div_eq_mul_inv]
  calc A = (A ^ a) ^ ((a : ℝ)⁻¹) := hAeq
    _ ≤ (k ^ (a + 1)) ^ ((a : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = k ^ (((a : ℝ) + 1) / (a : ℝ)) := hkeq

/-- The block length `n = C·q^m·log q` at `|F| = q = Θ(d)`, `d = m^e`, is at most
`C·(1+e)·2^m·m^{em+1}`: `q ≤ 2m^e` gives the `2^m·m^{em}`, and
`log q ≤ (1+e)·m` absorbs the logarithm. -/
theorem truncLength_le_bound {C : ℝ} (hC : 0 < C) {e m q : ℕ} (hm : 2 ≤ m)
    (hq1 : m ^ e ≤ q) (hq2 : q ≤ 2 * m ^ e) :
    truncLength C q m ≤ C * (1 + (e : ℝ)) * 2 ^ m * (m : ℝ) ^ (e * m + 1) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_of_lt hm
  have hq0 : 1 ≤ q := le_trans (Nat.one_le_pow _ _ (by omega)) hq1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  have hqR : (q : ℝ) ≤ 2 * (m : ℝ) ^ e := by exact_mod_cast hq2
  have hlognn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
  have hlog : Real.log q ≤ (1 + (e : ℝ)) * (m : ℝ) := by
    have h1 : Real.log q ≤ Real.log (2 * (m : ℝ) ^ e) := Real.log_le_log hqpos hqR
    have h2 : Real.log (2 * (m : ℝ) ^ e) = Real.log 2 + (e : ℝ) * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    have h4 : Real.log m ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (m : ℝ) by linarith)
      linarith
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    nlinarith
  have hpow : (q : ℝ) ^ m ≤ 2 ^ m * (m : ℝ) ^ (e * m) := by
    calc (q : ℝ) ^ m ≤ (2 * (m : ℝ) ^ e) ^ m := by
          exact pow_le_pow_left₀ (le_of_lt hqpos) hqR m
      _ = 2 ^ m * ((m : ℝ) ^ e) ^ m := by rw [mul_pow]
      _ = 2 ^ m * (m : ℝ) ^ (e * m) := by rw [← pow_mul]
  calc truncLength C q m = C * ((q : ℝ) ^ m * Real.log q) := by
        rw [truncLength]; ring
    _ ≤ C * ((2 ^ m * (m : ℝ) ^ (e * m)) * ((1 + (e : ℝ)) * (m : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact mul_le_mul hpow hlog hlognn (by positivity)
    _ = C * (1 + (e : ℝ)) * 2 ^ m * (m : ℝ) ^ (e * m + 1) := by
        rw [pow_succ]; ring

/-- Eventually, in the corrected parameter-one window, the block length has the explicit bound
`C * 2 * 16384^m * m^(m*m+2)`.  The window enlarges `|F| = Θ(m^m)` by a constant factor whose
logarithm is quadratic in `m`, which is where the extra factor `m^2` over
`truncLength_le_bound` comes from. -/
theorem truncLength_parameter_one_window_bound {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      truncLength C q m ≤ C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := by
  filter_upwards [Filter.eventually_ge_atTop 14] with m hm14
  intro q hmq hqLower hqUpper
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmq
  have hmR14 : (14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm14
  have hqposN : 0 < q := lt_of_lt_of_le (by positivity) hqLower
  have hq1 : 1 ≤ q := hqposN
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqposN
  have hqR : (q : ℝ) ≤ 16384 * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hmR
    linarith
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 := by
    calc
      Real.log (16384 : ℝ) = (14 : ℝ) * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      _ = 14 := by norm_num
  have hlogq : Real.log (q : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
    have h := Real.log_le_log hqpos hqR
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    have hprod : (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hlogm (by positivity)
    have hsum : Real.log (16384 : ℝ) + (m : ℝ) * Real.log (m : ℝ)
        ≤ 14 + (m : ℝ) * (m : ℝ) := add_le_add hlog16384 hprod
    have hfinal : 14 + (m : ℝ) * (m : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      nlinarith [hmR14]
    exact h.trans (hsum.trans hfinal)
  have hpow : (q : ℝ) ^ m ≤ (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
    calc
      (q : ℝ) ^ m ≤ (16384 * (m : ℝ) ^ m) ^ m :=
        pow_le_pow_left₀ (le_of_lt hqpos) hqR m
      _ = (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m) := by
        rw [mul_pow, ← pow_mul]
  calc
    truncLength C q m = C * ((q : ℝ) ^ m * Real.log q) := by
      rw [truncLength]
      ring
    _ ≤ C * (((16384 : ℝ) ^ m * (m : ℝ) ^ (m * m)) * (2 * (m : ℝ) ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      exact mul_le_mul hpow hlogq (by positivity) (by positivity)
    _ = C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := by
      rw [pow_add]
      ring

/-- The algebraic core of parameter setting 2, with `e = a + 1`: once the
lower bound on `k` is cleared of denominators, the required comparison of powers is a single
polynomial-versus-geometric inequality in `m`. -/
theorem paramTwo_core {c M E : ℝ} {a m : ℕ} (hc : 0 ≤ c) (hM : 1 ≤ M) (hE : 0 < E)
    (hgeom : c ^ a * 2 ^ (a + 1) * E ^ (a + 1) * M ^ (a * a + 4 * a + 2) * (2 ^ a) ^ m
      ≤ (E ^ (a + 1)) ^ m) :
    (c * 2 ^ m * M ^ ((a + 1) * m + 1)) ^ a * (E * (M ^ (a + 1) + 1) * M ^ (m + 1)) ^ (a + 1)
      ≤ (M ^ ((a + 1) * m) * E ^ m) ^ (a + 1) := by
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM
  have hMa : (1 : ℝ) ≤ M ^ (a + 1) := one_le_pow₀ hM
  have hstep : (E * (M ^ (a + 1) + 1) * M ^ (m + 1)) ^ (a + 1)
      ≤ (E * (2 * M ^ (a + 1)) * M ^ (m + 1)) ^ (a + 1) := by
    gcongr (E * ?_ * M ^ (m + 1)) ^ (a + 1)
    linarith
  have hleft : (0 : ℝ) ≤ (c * 2 ^ m * M ^ ((a + 1) * m + 1)) ^ a := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left hstep hleft) ?_
  have hexpand : (c * 2 ^ m * M ^ ((a + 1) * m + 1)) ^ a
        * (E * (2 * M ^ (a + 1)) * M ^ (m + 1)) ^ (a + 1)
      = (c ^ a * 2 ^ (a + 1) * E ^ (a + 1) * M ^ (a * a + 4 * a + 2) * (2 ^ a) ^ m)
        * M ^ ((a + 1) * (a + 1) * m) := by
    have h1 : (c * 2 ^ m * M ^ ((a + 1) * m + 1)) ^ a
        = c ^ a * (2 ^ a) ^ m * M ^ (((a + 1) * m + 1) * a) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m a, pow_mul]
    have h2 : (E * (2 * M ^ (a + 1)) * M ^ (m + 1)) ^ (a + 1)
        = E ^ (a + 1) * 2 ^ (a + 1) * M ^ ((a + 1) * (a + 1)) * M ^ ((m + 1) * (a + 1)) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      ring
    have h3 : M ^ (((a + 1) * m + 1) * a)
          * (M ^ ((a + 1) * (a + 1)) * M ^ ((m + 1) * (a + 1)))
        = M ^ (a * a + 4 * a + 2) * M ^ ((a + 1) * (a + 1) * m) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [h1, h2]
    calc c ^ a * (2 ^ a) ^ m * M ^ (((a + 1) * m + 1) * a)
            * (E ^ (a + 1) * 2 ^ (a + 1) * M ^ ((a + 1) * (a + 1)) * M ^ ((m + 1) * (a + 1)))
        = (c ^ a * (2 ^ a) ^ m * E ^ (a + 1) * 2 ^ (a + 1))
            * (M ^ (((a + 1) * m + 1) * a)
              * (M ^ ((a + 1) * (a + 1)) * M ^ ((m + 1) * (a + 1)))) := by ring
      _ = (c ^ a * (2 ^ a) ^ m * E ^ (a + 1) * 2 ^ (a + 1))
            * (M ^ (a * a + 4 * a + 2) * M ^ ((a + 1) * (a + 1) * m)) := by rw [h3]
      _ = (c ^ a * 2 ^ (a + 1) * E ^ (a + 1) * M ^ (a * a + 4 * a + 2) * (2 ^ a) ^ m)
            * M ^ ((a + 1) * (a + 1) * m) := by ring
  have hright : (M ^ ((a + 1) * m) * E ^ m) ^ (a + 1)
      = (E ^ (a + 1)) ^ m * M ^ ((a + 1) * (a + 1) * m) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show (a + 1) * m * (a + 1) = (a + 1) * (a + 1) * m by ring,
      show m * (a + 1) = (a + 1) * m by ring]
    ring
  rw [hexpand, hright]
  exact mul_le_mul_of_nonneg_right hgeom (by positivity)

/-- **Stirling's lower bound** (from mathlib's `Stirling.le_factorial_stirling`), in the crude
division-free form used below: `k^k ≤ k!·e^k` (a weakening of `√(2πk)·(k/e)^k ≤ k!`). -/
theorem pow_le_factorial_mul_exp_pow (k : ℕ) :
    (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp 1 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * k) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (1 : ℝ) ≤ 2 * Real.pi * k := by
      nlinarith [Real.pi_gt_three]
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (2 * Real.pi * k) := Real.sqrt_le_sqrt this
  have hst := Stirling.le_factorial_stirling k
  have hbase : (0 : ℝ) ≤ ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have h1 : ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
    refine le_trans ?_ hst
    nlinarith
  have h2 : ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 ^ k = (k : ℝ) ^ k := by
    rw [div_pow]
    field_simp
  calc (k : ℝ) ^ k = ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 ^ k := h2.symm
    _ ≤ (Nat.factorial k : ℝ) * Real.exp 1 ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **The binomial upper bound behind GS's `k ≈ (d/m)^m`**, in the
division-free form used below: `d·m^m·k ≤ (m+d)^m·e^m`.

This is `binom(m+d, m) ≤ (m+d)^m/m!` (descending-factorial bound) combined with Stirling's
`m! ≤ m^m·e^m/m^m`, i.e. `m^m ≤ m!·e^m`. It is the direction that refutes the literal reading of
GS §3.2 (see `parameterSetting_one_literal_false`). -/
theorem messageLength_upper_bound (m d : ℕ) :
    (d : ℝ) * (m : ℝ) ^ m * messageLength m d ≤ ((m : ℝ) + (d : ℝ)) ^ m * Real.exp 1 ^ m := by
  have hchooseN : Nat.factorial m * (m + d).choose m ≤ (m + d) ^ m := by
    have h1 := Nat.descFactorial_le_pow (m + d) m
    rwa [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hchoose : (Nat.factorial m : ℝ) * ((m + d).choose m : ℝ) ≤ ((m : ℝ) + (d : ℝ)) ^ m := by
    have := (Nat.cast_le (α := ℝ)).mpr hchooseN
    push_cast at this
    exact this
  have hcnn : (0 : ℝ) ≤ ((m + d).choose m : ℝ) := by positivity
  have hkd : (d : ℝ) * messageLength m d ≤ ((m + d).choose m : ℝ) := by
    unfold messageLength
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hcnn]
  calc (d : ℝ) * (m : ℝ) ^ m * messageLength m d
      = ((m : ℝ) ^ m) * ((d : ℝ) * messageLength m d) := by ring
    _ ≤ ((m : ℝ) ^ m) * ((m + d).choose m : ℝ) :=
        mul_le_mul_of_nonneg_left hkd (by positivity)
    _ ≤ ((Nat.factorial m : ℝ) * Real.exp 1 ^ m) * ((m + d).choose m : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_factorial_mul_exp_pow m) hcnn
    _ = ((Nat.factorial m : ℝ) * ((m + d).choose m : ℝ)) * Real.exp 1 ^ m := by ring
    _ ≤ ((m : ℝ) + (d : ℝ)) ^ m * Real.exp 1 ^ m :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)

/-- **`log k ≤ m² log m − 2m log m + 2m`** at GS's setting-1 parameters `d = m^m`,
i.e. `k ≤ (2e)^m·m^{m²−2m}`. -/
theorem logK_upper {m : ℕ} (hm : 2 ≤ m) :
    Real.log (messageLength m (m ^ m))
      ≤ (m : ℝ) * (m : ℝ) * Real.log m - 2 * (m : ℝ) * Real.log m + 2 * (m : ℝ) := by
  have hM : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hk : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hup := messageLength_upper_bound m (m ^ m)
  have hcast : ((m ^ m : ℕ) : ℝ) = (m : ℝ) ^ m := by push_cast; ring
  rw [hcast] at hup
  have hmm : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hsum : (m : ℝ) + (m : ℝ) ^ m ≤ 2 * (m : ℝ) ^ m := by
    have : (m : ℝ) ≤ (m : ℝ) ^ m := le_self_pow₀ (by linarith) (by omega)
    linarith
  have hup2 : (m : ℝ) ^ m * (m : ℝ) ^ m * messageLength m (m ^ m)
      ≤ (2 * (m : ℝ) ^ m) ^ m * Real.exp 1 ^ m := by
    refine hup.trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum m) (by positivity)
  have hlogle := Real.log_le_log (by positivity) hup2
  have hlhs : Real.log ((m : ℝ) ^ m * (m : ℝ) ^ m * messageLength m (m ^ m))
      = 2 * ((m : ℝ) * Real.log m) + Real.log (messageLength m (m ^ m)) := by
    rw [Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  have hrhs : Real.log ((2 * (m : ℝ) ^ m) ^ m * Real.exp 1 ^ m)
      = (m : ℝ) * (Real.log 2 + (m : ℝ) * Real.log m) + (m : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
    ring
  rw [hlhs, hrhs] at hlogle
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  nlinarith

/-- **`log k ≥ m² log m − (2m+1) log m − 2`** at GS's setting-1 parameters `d = m^m`,
i.e. `k ≥ e^{m−1}·m^{m²−2m−1}/2`. -/
theorem logK_lower {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * (m : ℝ) * Real.log m - (2 * (m : ℝ) + 1) * Real.log m - 2
      ≤ Real.log (messageLength m (m ^ m)) := by
  have hM : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hk : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hlow := messageLength_lower_bound (m := m) (d := m ^ m) (by omega)
  have hcast : ((m ^ m : ℕ) : ℝ) = (m : ℝ) ^ m := by push_cast; ring
  rw [hcast, ← pow_mul] at hlow
  have hlogle := Real.log_le_log (by positivity) hlow
  have hmm : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hlhs : Real.log ((m : ℝ) ^ (m * m) * Real.exp 1 ^ m)
      = (m : ℝ) * (m : ℝ) * Real.log m + (m : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hrhs : Real.log (Real.exp 1 * ((m : ℝ) ^ m + 1) * (m : ℝ) ^ (m + 1)
        * messageLength m (m ^ m))
      = 1 + Real.log ((m : ℝ) ^ m + 1) + ((m : ℝ) + 1) * Real.log m
        + Real.log (messageLength m (m ^ m)) := by
    rw [Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
    push_cast
    ring
  rw [hlhs, hrhs] at hlogle
  have hlogsum : Real.log ((m : ℝ) ^ m + 1) ≤ 1 + (m : ℝ) * Real.log m := by
    have h1 : (m : ℝ) ^ m + 1 ≤ 2 * (m : ℝ) ^ m := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  nlinarith

/-! #### The literal reading of GS §3.2 is false (`ERRATA.md` E150)

GS §3.2 prints, for `d = m^m`, "`k ≈ m^{m²−2m}` and `n = m^{m²+o(m)}`, which yields
`n ≈ exp(√(log k))·k`". The last step does **not** follow from the two estimates preceding it,
and `n ≤ exp(C'·√(log k))·k` is false for every constant `C'`:

* by the paper's own numbers `n/k = m^{2m+o(m)} = exp(Θ(m log m))`, while `log k ≍ m² log m`, so
  `exp(√(log k)) = exp(m·√(log m))`, and `m log m / (m√(log m)) = √(log m) → ∞`;
* quantitatively (`paramOne_literal_violated`): at `q = d = m^m`,
  `binom(m+d, m) ≤ (m+d)^m·e^m/m^m` and `m + m^m ≤ 2m^m` give `k ≤ (2e)^m·m^{m²−2m}`
  (`logK_upper`), hence `√(log k) ≤ 2m√(log m)`, while `n ≥ C·m^{m²}·m log m`; comparing
  logarithms, the required constant is `C' ≳ 2√(log m)`, already above `3.2` at `m = 20`.

This is the same defect shape as `PCP/GoldreichSudan/ERRATA.md`'s **E34** (see
`PCP.GoldreichSudan.PCPComposition`) and **E35** (Theorem 5.7): a
correction quantity that belongs *inside* `exp(·)` beside a standalone factor `k` is printed as
if it were the whole story. The repaired reading formalized below,
`n ≤ exp(C'·√(log k)·log log k)·k`, is exactly the shape that **E35** settles on, and exactly
what BSVW03's Theorem 5.2 attributes to this paper when it cites it
as `n = k·2^{Õ(√log k)}`; that two independent readings agree is strong evidence that
`exp(Õ(√log k))·k` is what GS meant. Note that **Theorem 2.2 Part 1 is unaffected**: it
asks for `exp((log k)^c)·k` with `c > 1/2`, and `√(log k)·log log k ≤ (log k)^c` for every such
`c` and all large `k`. -/

/-- **The literal reading of GS §3.2 fails for every constant `C'`**: at the setting-1
parameters `d = q = m^m`, the block length eventually *exceeds* `exp(C'·√(log k))·k`. -/
theorem paramOne_literal_violated (C : ℝ) (hC : 0 < C) (C' : ℝ) (hC' : 0 < C') :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m)
        < truncLength C (m ^ m) m := by
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogtend.eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (-Real.log C),
    (Real.tendsto_sqrt_atTop.comp hlogtend).eventually_ge_atTop (2 * C' + 4),
    Filter.eventually_ge_atTop 2] with m hL hM hlogC hsq hm2
  have hM0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hL0 : (0 : ℝ) < Real.log m := by linarith
  have hk : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hcast : ((m ^ m : ℕ) : ℝ) = (m : ℝ) ^ m := by push_cast; ring
  -- the block length at `q = d = m^m`
  have htl : truncLength C (m ^ m) m = C * (m : ℝ) ^ (m * m) * ((m : ℝ) * Real.log m) := by
    unfold truncLength
    rw [hcast, ← pow_mul, Real.log_pow]
  have hpos : (0 : ℝ) < C * (m : ℝ) ^ (m * m) * ((m : ℝ) * Real.log m) := by positivity
  have hlogRHS : Real.log (C * (m : ℝ) ^ (m * m) * ((m : ℝ) * Real.log m))
      = Real.log C + (m : ℝ) * (m : ℝ) * Real.log m + Real.log m
        + Real.log (Real.log m) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
      Real.log_mul hM0.ne' hL0.ne', Real.log_pow]
    push_cast
    ring
  -- `√(log k) ≤ 2m√(log m)`, from the upper bound on `log k`
  have hSupper := logK_upper hm2
  have hSle : Real.log (messageLength m (m ^ m)) ≤ (2 * (m : ℝ) * Real.sqrt (Real.log m)) ^ 2 := by
    have hsq2 : (2 * (m : ℝ) * Real.sqrt (Real.log m)) ^ 2
        = 4 * ((m : ℝ) * (m : ℝ)) * Real.log m := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hL0.le]
      ring
    rw [hsq2]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) by linarith)]
  have hsqrtS : Real.sqrt (Real.log (messageLength m (m ^ m)))
      ≤ 2 * (m : ℝ) * Real.sqrt (Real.log m) := by
    calc Real.sqrt (Real.log (messageLength m (m ^ m)))
        ≤ Real.sqrt ((2 * (m : ℝ) * Real.sqrt (Real.log m)) ^ 2) := Real.sqrt_le_sqrt hSle
      _ = 2 * (m : ℝ) * Real.sqrt (Real.log m) := Real.sqrt_sq (by positivity)
  -- the arithmetic: `2C'm√L + 3m < 2m·L`, since `√L ≥ 2C' + 4` and `√L ≥ 2`
  simp only [Function.comp_apply] at hsq
  have hsq2 : Real.sqrt (Real.log m) * Real.sqrt (Real.log m) = Real.log m :=
    Real.mul_self_sqrt hL0.le
  have hsqge2 : (2 : ℝ) ≤ Real.sqrt (Real.log m) := by linarith
  have hkey : 2 * C' * (m : ℝ) * Real.sqrt (Real.log m) + 3 * (m : ℝ)
      < 2 * (m : ℝ) * Real.log m := by
    have e1 : (2 * C' + 4) * (2 * (m : ℝ) * Real.sqrt (Real.log m))
        ≤ Real.sqrt (Real.log m) * (2 * (m : ℝ) * Real.sqrt (Real.log m)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have e2 : Real.sqrt (Real.log m) * (2 * (m : ℝ) * Real.sqrt (Real.log m))
        = 2 * (m : ℝ) * Real.log m := by
      linear_combination (2 * (m : ℝ)) * hsq2
    have e3 : 8 * (m : ℝ) * 2 ≤ 8 * (m : ℝ) * Real.sqrt (Real.log m) :=
      mul_le_mul_of_nonneg_left hsqge2 (by positivity)
    have e4 : 0 ≤ C' * ((m : ℝ) * Real.sqrt (Real.log m)) := by positivity
    nlinarith [e1, e2, e3, e4]
  have hlogL : 0 ≤ Real.log (Real.log m) := Real.log_nonneg (by linarith)
  have hexp_eq : Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m))))
        * messageLength m (m ^ m)
      = Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m)))
          + Real.log (messageLength m (m ^ m))) := by
    rw [Real.exp_add, Real.exp_log hk]
  rw [hexp_eq, htl, ← Real.exp_log hpos]
  refine Real.exp_lt_exp.mpr ?_
  rw [hlogRHS]
  have hC'S : C' * Real.sqrt (Real.log (messageLength m (m ^ m)))
      ≤ C' * (2 * (m : ℝ) * Real.sqrt (Real.log m)) :=
    mul_le_mul_of_nonneg_left hsqrtS hC'.le
  nlinarith [hSupper, hC'S, hkey, hlogC, hlogL]

/-- **GS §3.2 as printed is false**: there is *no* constant `C'` with
`n ≤ exp(C'·√(log k))·k` at the setting-1 parameters. This is the exact negation of the printed
claim; `parameterSetting_one` proves the repaired `exp(C'·√(log k)·log log k)·k` reading. -/
theorem parameterSetting_one_literal_false (C : ℝ) (hC : 0 < C) :
    ¬ ∃ C' : ℝ, 0 < C' ∧ ∀ m q : ℕ, 2 ≤ m → m ^ m ≤ q → q ≤ 2 * m ^ m →
      truncLength C q m ≤
        Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
  rintro ⟨C', hC'pos, h⟩
  obtain ⟨m, hviol, hm2⟩ := ((paramOne_literal_violated C hC C' hC'pos).and
    (Filter.eventually_ge_atTop 2)).exists
  exact absurd (h m (m ^ m) hm2 le_rfl (Nat.le_mul_of_pos_left _ (by norm_num)))
    (not_le.mpr hviol)

/-- **Parameter setting 1**, in its repaired form: with `d = m^m` and
`|F| = Θ(d)`, the block length satisfies `n ≤ exp(C'·√(log k)·log log k)·k`, i.e.
`n = exp(Õ(√(log k)))·k` — "almost linear" in `k`.

**The statement is the repaired one**; the literal `n ≤ exp(C'·√(log k))·k` of GS §3.2
is false, which `paramOne_literal_violated` above proves. See the section comment there for the
argument, its agreement with BSVW03's Theorem 5.2 (`n = k·2^{Õ(√log k)}`) and with
`PCP/GoldreichSudan/ERRATA.md` entries E150 and E35, and for why Theorem 2.2 Part 1
(`exp((log k)^c)·k` for `c > 1/2`) is unaffected.

Stated for all large `m`, like `BinaryCode.consecutive_K_ratio`: GS's
estimates are asymptotic, and `log log k` is not even positive for the smallest `m`. -/
theorem parameterSetting_one (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, m ^ m ≤ q → q ≤ 2 * m ^ m →
      truncLength C q m ≤
        Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
  refine ⟨8, by norm_num, ?_⟩
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogtend.eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log C),
    Filter.eventually_ge_atTop 2] with m hL hM hlogC hm2 q hq1 hq2
  have hM0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hL0 : (0 : ℝ) < Real.log m := by linarith
  have hk : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hsq2 : Real.sqrt (Real.log m) * Real.sqrt (Real.log m) = Real.log m :=
    Real.mul_self_sqrt hL0.le
  have hsqge2 : (2 : ℝ) ≤ Real.sqrt (Real.log m) := by nlinarith [Real.sqrt_nonneg (Real.log m)]
  -- the block length is at most `N = C(1+m)·2^m·m^{m²+1}`
  have hn := truncLength_le_bound (C := C) hC (e := m) hm2 hq1 hq2
  have hNpos : (0 : ℝ) < C * (1 + (m : ℝ)) * 2 ^ m * (m : ℝ) ^ (m * m + 1) := by positivity
  have hlogN : Real.log (C * (1 + (m : ℝ)) * 2 ^ m * (m : ℝ) ^ (m * m + 1))
      = Real.log C + Real.log (1 + (m : ℝ)) + (m : ℝ) * Real.log 2
        + ((m : ℝ) * (m : ℝ) + 1) * Real.log m := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog1M : Real.log (1 + (m : ℝ)) ≤ 1 + Real.log m := by
    have h1 : (1 : ℝ) + (m : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hM0.ne'] at h2
    linarith
  -- two-sided information about `S = log k`
  have hSlow := logK_lower hm2
  have hShalf : (m : ℝ) * (m : ℝ) * Real.log m / 2
      ≤ Real.log (messageLength m (m ^ m)) := by
    have h1 : (2 * (m : ℝ) + 1) * Real.log m ≤ ((m : ℝ) * (m : ℝ) / 3) * Real.log m :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL0.le
    have h2 : (2 : ℝ) ≤ (m : ℝ) * (m : ℝ) * Real.log m / 6 := by nlinarith
    nlinarith [hSlow, h1, h2]
  have hSpos : 0 < Real.log (messageLength m (m ^ m)) := by nlinarith
  -- `√S ≥ m√L/2` and `log S ≥ 2 log m`
  have hsqrtS : (m : ℝ) * Real.sqrt (Real.log m) / 2
      ≤ Real.sqrt (Real.log (messageLength m (m ^ m))) := by
    rw [show (m : ℝ) * Real.sqrt (Real.log m) / 2
        = Real.sqrt (((m : ℝ) * Real.sqrt (Real.log m) / 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have : ((m : ℝ) * Real.sqrt (Real.log m) / 2) ^ 2
        = (m : ℝ) * (m : ℝ) * Real.log m / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL0.le]
      ring
    rw [this]
    nlinarith
  have hlogS : 2 * Real.log m ≤ Real.log (Real.log (messageLength m (m ^ m))) := by
    have hsq : (m : ℝ) * (m : ℝ) ≤ Real.log (messageLength m (m ^ m)) := by nlinarith
    have := Real.log_le_log (by positivity) hsq
    rw [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring, Real.log_pow] at this
    push_cast at this
    linarith
  -- the correction term dominates the surplus
  have hX : 16 * ((m : ℝ) * Real.log m)
      ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
        * Real.log (Real.log (messageLength m (m ^ m))) := by
    have h1 : 8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)
        ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m))) := by linarith
    have hA : (8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)) * (2 * Real.log m)
        ≤ (8 * Real.sqrt (Real.log (messageLength m (m ^ m))))
          * Real.log (Real.log (messageLength m (m ^ m))) :=
      mul_le_mul h1 hlogS (by positivity) (by positivity)
    have hB : 16 * ((m : ℝ) * Real.log m)
        ≤ (8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)) * (2 * Real.log m) := by
      nlinarith [mul_nonneg (mul_nonneg hM0.le hL0.le) (sub_nonneg.mpr hsqge2)]
    linarith [hA, hB]
  have hkey : Real.log (C * (1 + (m : ℝ)) * 2 ^ m * (m : ℝ) ^ (m * m + 1))
      ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
          * Real.log (Real.log (messageLength m (m ^ m)))
        + Real.log (messageLength m (m ^ m)) := by
    rw [hlogN]
    nlinarith [hSlow, hX, hlogC, hlog1M, hlog2]
  calc truncLength C q m ≤ C * (1 + (m : ℝ)) * 2 ^ m * (m : ℝ) ^ (m * m + 1) := hn
    _ = Real.exp (Real.log (C * (1 + (m : ℝ)) * 2 ^ m * (m : ℝ) ^ (m * m + 1))) :=
        (Real.exp_log hNpos).symm
    _ ≤ Real.exp (8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m)))
          + Real.log (messageLength m (m ^ m))) := Real.exp_le_exp.mpr hkey
    _ = Real.exp (8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
        rw [Real.exp_add, Real.exp_log hk]

/-- Parameter setting 1 in the corrected finite field window.  The constant-factor enlargement
of `|F| = Θ(m^m)` changes the explicit length bound but not the almost-linear asymptotic rate.
This is the repaired `exp(O(√log k · log log k)) · k` bound, not the false literal bound
shown by `parameterSetting_one_literal_false`. -/
theorem parameterSetting_one_window (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ,
      2 ≤ m → 8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      truncLength C q m ≤
        Real.exp (C' * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
  refine ⟨8, by norm_num, ?_⟩
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogtend.eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log C),
    Filter.eventually_ge_atTop 14,
    truncLength_parameter_one_window_bound hC] with m hL hM hlogC hm14 hbound
  intro q hmq hq1 hq2
  have hm2 : 2 ≤ m := by omega
  have hM0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hL0 : 0 < Real.log m := by linarith
  have hk : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hsq2 : Real.sqrt (Real.log m) * Real.sqrt (Real.log m) = Real.log m :=
    Real.mul_self_sqrt hL0.le
  have hsqge2 : (2 : ℝ) ≤ Real.sqrt (Real.log m) :=
    by nlinarith [Real.sqrt_nonneg (Real.log m)]
  have hn := hbound q hmq hq1 hq2
  have hNpos : (0 : ℝ) < C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := by
    positivity
  have hlogN : Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))
      = Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
        + ((m : ℝ) * (m : ℝ) + 2) * Real.log m := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2mul : (m : ℝ) * Real.log 2 ≤ (m : ℝ) := by
    simpa using
      (mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 := by
    calc
      Real.log (16384 : ℝ) = (14 : ℝ) * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by norm_num)
      _ = 14 := by norm_num
  have hlog16384mul : (m : ℝ) * Real.log 16384 ≤ 14 * (m : ℝ) := by
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hlog16384 (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hL' : (4 : ℝ) ≤ Real.log (m : ℝ) := by exact hL
  have hM' : (8 : ℝ) ≤ (m : ℝ) := by exact hM
  have hML4 : 4 * (m : ℝ) ≤ (m : ℝ) * Real.log m := by
    simpa [mul_comm] using
      (mul_le_mul_of_nonneg_left hL' (show (0 : ℝ) ≤ (m : ℝ) by positivity))
  have hL8 : 8 * Real.log m ≤ (m : ℝ) * Real.log m :=
    mul_le_mul_of_nonneg_right hM' hL0.le
  have hML32 : (32 : ℝ) ≤ (m : ℝ) * Real.log m := by
    calc
      (32 : ℝ) = 8 * 4 := by norm_num
      _ ≤ (m : ℝ) * Real.log m :=
        mul_le_mul hM' hL' (by norm_num) (by positivity)
  have hsurplus : Real.log C + 3 + 14 * (m : ℝ) + 3 * Real.log m
      ≤ 14 * ((m : ℝ) * Real.log m) := by
    nlinarith [hlogC, hML4, hL8, hML32]
  have hSlow := logK_lower hm2
  have hShalf : (m : ℝ) * (m : ℝ) * Real.log m / 2
      ≤ Real.log (messageLength m (m ^ m)) := by
    have h1 : (2 * (m : ℝ) + 1) * Real.log m ≤ ((m : ℝ) * (m : ℝ) / 3) * Real.log m :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL0.le
    have h2 : (2 : ℝ) ≤ (m : ℝ) * (m : ℝ) * Real.log m / 6 := by nlinarith
    nlinarith [hSlow, h1, h2]
  have hSpos : 0 < Real.log (messageLength m (m ^ m)) := by nlinarith
  have hsqrtS : (m : ℝ) * Real.sqrt (Real.log m) / 2
      ≤ Real.sqrt (Real.log (messageLength m (m ^ m))) := by
    rw [show (m : ℝ) * Real.sqrt (Real.log m) / 2
        = Real.sqrt (((m : ℝ) * Real.sqrt (Real.log m) / 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    have : ((m : ℝ) * Real.sqrt (Real.log m) / 2) ^ 2
        = (m : ℝ) * (m : ℝ) * Real.log m / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL0.le]
      ring
    rw [this]
    nlinarith
  have hlogS : 2 * Real.log m ≤ Real.log (Real.log (messageLength m (m ^ m))) := by
    have hsq : (m : ℝ) * (m : ℝ) ≤ Real.log (messageLength m (m ^ m)) := by nlinarith
    have := Real.log_le_log (by positivity) hsq
    rw [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring, Real.log_pow] at this
    push_cast at this
    linarith
  have hX : 16 * ((m : ℝ) * Real.log m)
      ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
        * Real.log (Real.log (messageLength m (m ^ m))) := by
    have h1 : 8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)
        ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m))) := by linarith
    have hA : (8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)) * (2 * Real.log m)
        ≤ (8 * Real.sqrt (Real.log (messageLength m (m ^ m))))
          * Real.log (Real.log (messageLength m (m ^ m))) :=
      mul_le_mul h1 hlogS (by positivity) (by positivity)
    have hB : 16 * ((m : ℝ) * Real.log m)
        ≤ (8 * ((m : ℝ) * Real.sqrt (Real.log m) / 2)) * (2 * Real.log m) := by
      nlinarith [mul_nonneg (mul_nonneg hM0.le hL0.le) (sub_nonneg.mpr hsqge2)]
    linarith [hA, hB]
  have hNstep : Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
        + ((m : ℝ) * (m : ℝ) + 2) * Real.log m
      ≤ Real.log C + 1 + 14 * (m : ℝ) + 2 * Real.log m
        + (m : ℝ) * (m : ℝ) * Real.log m := by
    calc
      Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
          + ((m : ℝ) * (m : ℝ) + 2) * Real.log m
          = Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
              + ((m : ℝ) * (m : ℝ) * Real.log m + 2 * Real.log m) := by ring
      _ ≤ Real.log C + 1 + 14 * (m : ℝ) + 2 * Real.log m
          + (m : ℝ) * (m : ℝ) * Real.log m := by
        linarith only [hlog2, hlog16384mul]
  have hkey : Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))
      ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
          * Real.log (Real.log (messageLength m (m ^ m)))
        + Real.log (messageLength m (m ^ m)) := by
    calc
      Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))
          = Real.log C + Real.log 2 + (m : ℝ) * Real.log 16384
              + ((m : ℝ) * (m : ℝ) + 2) * Real.log m := hlogN
      _ ≤ Real.log C + 1 + 14 * (m : ℝ) + 2 * Real.log m
          + (m : ℝ) * (m : ℝ) * Real.log m := hNstep
      _ ≤ 8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m)))
          + Real.log (messageLength m (m ^ m)) := by
        linarith only [hSlow, hX, hsurplus]
  calc
    truncLength C q m ≤ C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2) := hn
    _ = Real.exp (Real.log (C * 2 * (16384 : ℝ) ^ m * (m : ℝ) ^ (m * m + 2))) :=
      (Real.exp_log hNpos).symm
    _ ≤ Real.exp (8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m)))
          + Real.log (messageLength m (m ^ m))) := Real.exp_le_exp.mpr hkey
    _ = Real.exp (8 * Real.sqrt (Real.log (messageLength m (m ^ m)))
            * Real.log (Real.log (messageLength m (m ^ m))))
          * messageLength m (m ^ m) := by
      rw [Real.exp_add, Real.exp_log hk]

/-- **Parameter setting 2**: with `d = m^e` for a constant `e > 1` and
`|F| = Θ(d)`, the block length satisfies `n ≈ k^{e/(e−1)}`.

This is the estimate `k ≈ m^{(e−1)m}`, `n ≈ m^{em}` of GS §3.2, proved through
`messageLength_lower_bound` (`binom(m+d, m) ≥ (e·d/m)^m/(e·m)`, from Stirling) and
`paramTwo_core`: writing `e = a + 1`, the bound `n ≤ k^{e/(e−1)}` is equivalent to
`n^a ≤ k^{a+1}`, where the surplus `2^{am}` of `n` (from `|F| ≤ 2d`) is beaten by the surplus
`exp(1)^{(a+1)m}` of `k^{a+1}` (from Stirling), leaving only a polynomial factor in `m`, which
is absorbed for large `m`; the finitely many small `m` are absorbed into `C'`. -/
theorem paramTwo_eventually (C : ℝ) (hC : 0 < C) (a : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ m : ℕ in Filter.atTop,
      C * (1 + ((a : ℝ) + 1)) * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1)
        ≤ (messageLength m (m ^ (a + 1))) ^ (((a : ℝ) + 1) / (a : ℝ)) := by
  set c : ℝ := C * (1 + ((a : ℝ) + 1)) with hc_def
  have hc : 0 ≤ c := by positivity
  have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hE2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) (by norm_num)
    linarith
  have hden : (0 : ℝ) < Real.exp 1 ^ (a + 1) := by positivity
  have hnum : (2 : ℝ) ^ a < Real.exp 1 ^ (a + 1) := by
    calc (2 : ℝ) ^ a < 2 ^ (a + 1) := by
          exact pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ Real.exp 1 ^ (a + 1) := by
          exact pow_le_pow_left₀ (by norm_num) hE2.le _
  have hρ1 : (2 : ℝ) ^ a / Real.exp 1 ^ (a + 1) < 1 := (div_lt_one hden).mpr hnum
  have hρeq : ((2 : ℝ) ^ a / Real.exp 1 ^ (a + 1)) * Real.exp 1 ^ (a + 1) = 2 ^ a :=
    div_mul_cancel₀ _ hden.ne'
  filter_upwards [eventually_pow_mul_geom_le_one
      (c ^ a * 2 ^ (a + 1) * Real.exp 1 ^ (a + 1)) (a * a + 4 * a + 2)
      (by positivity) hρ1, Filter.eventually_ge_atTop 2] with m hgeom hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_of_lt hm
  have hk : 0 < messageLength m (m ^ (a + 1)) := messageLength_pos _ _
  have hlow : (m : ℝ) ^ ((a + 1) * m) * Real.exp 1 ^ m
      ≤ Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1)
        * messageLength m (m ^ (a + 1)) := by
    have h := messageLength_lower_bound (m := m) (d := m ^ (a + 1)) (by omega)
    have hcast : ((m ^ (a + 1) : ℕ) : ℝ) = (m : ℝ) ^ (a + 1) := by push_cast; ring
    rw [hcast, ← pow_mul] at h
    exact h
  have hgeom' : c ^ a * 2 ^ (a + 1) * Real.exp 1 ^ (a + 1) * (m : ℝ) ^ (a * a + 4 * a + 2)
      * (2 ^ a) ^ m ≤ (Real.exp 1 ^ (a + 1)) ^ m := by
    calc c ^ a * 2 ^ (a + 1) * Real.exp 1 ^ (a + 1) * (m : ℝ) ^ (a * a + 4 * a + 2)
            * (2 ^ a) ^ m
        = (c ^ a * 2 ^ (a + 1) * Real.exp 1 ^ (a + 1) * (m : ℝ) ^ (a * a + 4 * a + 2)
            * ((2 : ℝ) ^ a / Real.exp 1 ^ (a + 1)) ^ m) * (Real.exp 1 ^ (a + 1)) ^ m := by
          rw [mul_assoc _ (((2 : ℝ) ^ a / Real.exp 1 ^ (a + 1)) ^ m), ← mul_pow, hρeq]
      _ ≤ 1 * (Real.exp 1 ^ (a + 1)) ^ m :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = (Real.exp 1 ^ (a + 1)) ^ m := one_mul _
  have hcore := paramTwo_core (c := c) (M := (m : ℝ)) (E := Real.exp 1) (a := a) (m := m)
    hc hm1 hE hgeom'
  have hWpos : (0 : ℝ) < Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1) := by
    positivity
  have h3 : (c * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1)) ^ a
        * (Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1)) ^ (a + 1)
      ≤ (messageLength m (m ^ (a + 1))) ^ (a + 1)
        * (Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1)) ^ (a + 1) := by
    calc (c * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1)) ^ a
            * (Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1)) ^ (a + 1)
        ≤ ((m : ℝ) ^ ((a + 1) * m) * Real.exp 1 ^ m) ^ (a + 1) := hcore
      _ ≤ ((Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1))
            * messageLength m (m ^ (a + 1))) ^ (a + 1) :=
          pow_le_pow_left₀ (by positivity) hlow (a + 1)
      _ = (messageLength m (m ^ (a + 1))) ^ (a + 1)
            * (Real.exp 1 * ((m : ℝ) ^ (a + 1) + 1) * (m : ℝ) ^ (m + 1)) ^ (a + 1) := by
          rw [mul_pow]; ring
  have h4 : (c * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1)) ^ a
      ≤ (messageLength m (m ^ (a + 1))) ^ (a + 1) :=
    le_of_mul_le_mul_right h3 (by positivity)
  exact le_rpow_div_of_pow_le ha (by positivity) hk.le h4

/-- **Parameter setting 2**: with `d = m^e` for a constant `e > 1` and
`|F| = Θ(d)`, the block length satisfies `n ≈ k^{e/(e−1)}`. -/
theorem parameterSetting_two (C : ℝ) (hC : 0 < C) (e : ℕ) (he : 1 < e) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ m q : ℕ, 2 ≤ m → m ^ e ≤ q → q ≤ 2 * m ^ e →
      truncLength C q m ≤
        C' * (messageLength m (m ^ e)) ^ ((e : ℝ) / (e - 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, e = a + 1 := ⟨e - 1, by omega⟩
  have ha : 1 ≤ a := by omega
  have hexp : (((a + 1 : ℕ) : ℝ) / (((a + 1 : ℕ) : ℝ) - 1)) = ((a : ℝ) + 1) / (a : ℝ) := by
    push_cast
    ring_nf
  obtain ⟨C', hC'pos, hC'⟩ := exists_const_of_eventually_le
    (f := fun m => C * (1 + ((a : ℝ) + 1)) * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1))
    (g := fun m => (messageLength m (m ^ (a + 1))) ^ (((a : ℝ) + 1) / (a : ℝ)))
    (fun m _ => Real.rpow_pos_of_pos (messageLength_pos _ _) _)
    (paramTwo_eventually C hC a ha)
  refine ⟨C', hC'pos, fun m q hm hq1 hq2 => ?_⟩
  have h1 := truncLength_le_bound hC hm hq1 hq2
  have heq : C * (1 + ((a + 1 : ℕ) : ℝ)) * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1)
      = C * (1 + ((a : ℝ) + 1)) * 2 ^ m * (m : ℝ) ^ ((a + 1) * m + 1) := by
    push_cast
    ring
  rw [hexp]
  exact (h1.trans_eq heq).trans (hC' m hm)

/-- Parameter setting 2 at the exact degree required by concatenation.  The paper writes
`d = m^e` only at asymptotic precision, while `binaryEncode` needs `d + 1 = h^d'`; this theorem
uses `d = m^e - 1` and transfers `parameterSetting_two` through `messageLength_pred_compare`. -/
theorem parameterSetting_two_degree_compatible (C : ℝ) (hC : 0 < C) (e : ℕ) (he : 1 < e) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ m q : ℕ, 2 ≤ m → m ^ e ≤ q → q ≤ 2 * m ^ e →
      truncLength C q m ≤
        C' * (messageLength m (m ^ e - 1)) ^ ((e : ℝ) / (e - 1)) := by
  obtain ⟨C₀, hC₀, hC₀bound⟩ := parameterSetting_two C hC e he
  let r : ℝ := (e : ℝ) / ((e : ℝ) - 1)
  have hr : 0 ≤ r := by
    dsimp [r]
    have heR : (1 : ℝ) < e := by exact_mod_cast he
    positivity
  have hC' : 0 < C₀ * (2 : ℝ) ^ r := by positivity
  refine ⟨C₀ * (2 : ℝ) ^ r, hC', ?_⟩
  intro m q hm hq1 hq2
  have hbase := hC₀bound m q hm hq1 hq2
  have hcmp := messageLength_pred_compare m e hm he
  have hpow :
      (messageLength m (m ^ e)) ^ r ≤
        (2 * messageLength m (m ^ e - 1)) ^ r := by
    apply Real.rpow_le_rpow (messageLength_pos _ _).le hcmp.2 hr
  calc
    truncLength C q m ≤ C₀ * (messageLength m (m ^ e)) ^ r := by
      simpa [r] using hbase
    _ ≤ C₀ * (2 * messageLength m (m ^ e - 1)) ^ r :=
      mul_le_mul_of_nonneg_left hpow hC₀.le
    _ = (C₀ * (2 : ℝ) ^ r) *
          (messageLength m (m ^ e - 1)) ^ r := by
      rw [Real.mul_rpow (by positivity) (messageLength_pos _ _).le]
      ring

/-! ### Footnote 4's table: marked entries, rows and columns -/

/-- **A column of footnote 4's table**: the marked entries over the point
`r`, i.e. the pairs `(j, t)` with `R j` passing through `r` at parameter `t`.

Entries are indexed by `(line index, parameter)` rather than by `(point, line)`, so that "exactly
`|F|` entries in each row are marked" holds unconditionally — see the module docstring. -/
def markedAt (R : Fin n → Line F m) (r : Fin m → F) : Finset (Fin n × F) :=
  Finset.univ.filter fun jt => (R jt.1).eval jt.2 = r

@[simp] theorem mem_markedAt {R : Fin n → Line F m} {r : Fin m → F} {jt : Fin n × F} :
    jt ∈ markedAt R r ↔ (R jt.1).eval jt.2 = r := by
  simp [markedAt]

/-- The number of parameters at which one indexed line passes through a
fixed point.  Summing this multiplicity over the sampled lines gives exactly
the corresponding column size in footnote 4's marked-entry table. -/
def lineMultiplicity (r : Fin m → F) (ℓ : Line F m) : ℕ :=
  ((Finset.univ : Finset F).filter fun t => ℓ.eval t = r).card

/-- A marked column is the sum of its per-line parameter multiplicities. -/
theorem card_markedAt_eq_sum_lineMultiplicity (R : Fin n → Line F m)
    (r : Fin m → F) :
    (markedAt R r).card = ∑ j : Fin n, lineMultiplicity r (R j) := by
  classical
  rw [markedAt, Finset.card_filter]
  unfold lineMultiplicity
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Finset.card_filter]

/-- For a fixed point, the total parameter multiplicity over all indexed
lines is `|F|^m * |F|`: choose the direction and the parameter, after which
the base point of the parameterized line is forced. -/
theorem sum_lineMultiplicity (r : Fin m → F) :
    ∑ ℓ : Line F m, lineMultiplicity r ℓ =
      Fintype.card F ^ m * Fintype.card F := by
  classical
  let throughAt : (Fin m → F) × F →
      {z : Line F m × F // z.1.eval z.2 = r} :=
    fun ht => ⟨(Line.through r ht.1 ht.2, ht.2), Line.through_eval r ht.1 ht.2⟩
  let directionParameter :
      {z : Line F m × F // z.1.eval z.2 = r} → (Fin m → F) × F :=
    fun z => (z.1.1.dir, z.1.2)
  let incidenceEquiv :
      {z : Line F m × F // z.1.eval z.2 = r} ≃ (Fin m → F) × F :=
  {
    toFun := directionParameter
    invFun := throughAt
    left_inv := by
      intro z
      apply Subtype.ext
      apply Prod.ext
      · apply (Line.equivProd (F := F) (m := m)).injective
        apply Prod.ext
        · funext i
          have hz := congrFun z.2 i
          exact (eq_sub_of_add_eq hz).symm
        · rfl
      · rfl
    right_inv := by
      intro ht
      rfl
  }
  calc
    ∑ ℓ : Line F m, lineMultiplicity r ℓ =
        Fintype.card {z : Line F m × F // z.1.eval z.2 = r} := by
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ℓ _hℓ
      unfold lineMultiplicity
      rw [Finset.card_filter]
    _ = Fintype.card ((Fin m → F) × F) :=
      Fintype.card_congr incidenceEquiv
    _ = Fintype.card F ^ m * Fintype.card F := by
      simp [Fintype.card_fun]

/-- The normalized multiplicity of a fixed point on a uniform indexed line
has mean exactly `1 / |F|^m`.  This is the mean used in the footnote 5
Chernoff estimate. -/
theorem avg_normalized_lineMultiplicity (r : Fin m → F) :
    Probability.avg (fun ℓ : Line F m =>
        (lineMultiplicity r ℓ : ℝ) / Fintype.card F) =
      1 / (Fintype.card F : ℝ) ^ m := by
  classical
  have hq : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
  unfold Probability.avg
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_lineMultiplicity, Nat.cast_mul,
    Nat.cast_pow, Line.card_eq]
  rw [two_mul, pow_add]
  field_simp
  norm_cast
  exact pow_two _

/-- For one fixed point, the normalized marked-column size of `n`
independent indexed lines lies outside the interval from one half to three
halves of its mean with at most twice the multiplicative Chernoff tail. -/
theorem randomLines_markedAt_normalized_card_tail_le (r : Fin m → F) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ((markedAt R r).card : ℝ) / Fintype.card F <
            (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
          (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
            ((markedAt R r).card : ℝ) / Fintype.card F) ≤
      2 * Real.exp (-((1 / 10 : ℝ) *
        (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) := by
  classical
  let g : Line F m → ℝ := fun ℓ =>
    (lineMultiplicity r ℓ : ℝ) / Fintype.card F
  have hqpos : (0 : ℝ) < Fintype.card F := by positivity
  have hg (ℓ : Line F m) : g ℓ ∈ Set.Icc (0 : ℝ) 1 := by
    have hcard : lineMultiplicity r ℓ ≤ Fintype.card F := by
      unfold lineMultiplicity
      exact Finset.card_le_card (Finset.filter_subset _ _)
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hqpos.le
    · apply (div_le_one hqpos).2
      exact_mod_cast hcard
  have hgMean : Probability.avg g = 1 / (Fintype.card F : ℝ) ^ m := by
    exact avg_normalized_lineMultiplicity r
  have hsum (R : Fin n → Line F m) :
      ∑ j : Fin n, g (R j) =
        ((markedAt R r).card : ℝ) / Fintype.card F := by
    dsimp [g]
    rw [← Finset.sum_div, ← Nat.cast_sum,
      ← card_markedAt_eq_sum_lineMultiplicity]
  have hmeanSum :
      ∑ _j : Fin n, Probability.avg g =
        (n : ℝ) * (1 / (Fintype.card F : ℝ) ^ m) := by
    rw [hgMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlower :
      Probability.eventProb (fun R : Fin n → Line F m =>
          ((markedAt R r).card : ℝ) / Fintype.card F <
            (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
        Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) := by
    have htail := Probability.Chernoff.eventProb_sum_lt_half_sum_avg_le
      (fun _j : Fin n => g) (fun _j ℓ => hg ℓ)
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ((markedAt R r).card : ℝ) / Fintype.card F <
            (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m) =
          Probability.eventProb (fun R : Fin n → Line F m =>
            ∑ j : Fin n, g (R j) <
              (1 / 2 : ℝ) * ∑ j : Fin n, Probability.avg g) := by
        apply congrArg Probability.eventProb
        funext R
        apply propext
        rw [hsum, hmeanSum]
        ring_nf
      _ ≤ Real.exp (-((1 / 10 : ℝ) *
            ∑ _j : Fin n, Probability.avg g)) := htail
      _ = Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) := by
        rw [hmeanSum]
        congr 2
        ring
  have hupper :
      Probability.eventProb (fun R : Fin n → Line F m =>
          (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
            ((markedAt R r).card : ℝ) / Fintype.card F) ≤
        Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) := by
    have htail := Probability.Chernoff.eventProb_sum_gt_three_halves_le
      (N := n) g hg (μ := 1 / (Fintype.card F : ℝ) ^ m) hgMean.le
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
            ((markedAt R r).card : ℝ) / Fintype.card F) =
          Probability.eventProb (fun R : Fin n → Line F m =>
            (3 / 2 : ℝ) * (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ) <
              ∑ j : Fin n, g (R j)) := by
        apply congrArg Probability.eventProb
        funext R
        apply propext
        rw [hsum]
        ring_nf
      _ ≤ Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) := htail
  calc
    Probability.eventProb (fun R : Fin n → Line F m =>
        ((markedAt R r).card : ℝ) / Fintype.card F <
            (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
          (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
            ((markedAt R r).card : ℝ) / Fintype.card F) ≤
        Probability.eventProb (fun R : Fin n → Line F m =>
          ((markedAt R r).card : ℝ) / Fintype.card F <
            (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m) +
        Probability.eventProb (fun R : Fin n → Line F m =>
          (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
            ((markedAt R r).card : ℝ) / Fintype.card F) :=
      Probability.eventProb_or_le _ _
    _ ≤ Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) +
        Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) :=
      add_le_add hlower hupper
    _ = 2 * Real.exp (-((1 / 10 : ℝ) *
        (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ))) := by ring

/-- The factor-three exceptional event remains exponentially small after
weighting by the normalized marked-column size.  This is the fixed-point
weighted estimate needed to discard exceptional columns in GS footnote 5. -/
theorem avg_randomLines_normalizedIncidence_bad_le (r : Fin m → F) :
    Probability.avg (fun R : Fin n → Line F m =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
      (2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
        Real.exp (-((1 / 10 : ℝ) *
          ((n : ℝ) / (Fintype.card F : ℝ) ^ m))) := by
  classical
  let g : Line F m → ℝ := fun ℓ =>
    (lineMultiplicity r ℓ : ℝ) / Fintype.card F
  let μ : ℝ := (n : ℝ) / (Fintype.card F : ℝ) ^ m
  let S : (Fin n → Line F m) → ℝ := fun R => ∑ j : Fin n, g (R j)
  have hqpos : (0 : ℝ) < Fintype.card F := by positivity
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    positivity
  have hg (ℓ : Line F m) : g ℓ ∈ Set.Icc (0 : ℝ) 1 := by
    have hcard : lineMultiplicity r ℓ ≤ Fintype.card F := by
      unfold lineMultiplicity
      exact Finset.card_le_card (Finset.filter_subset _ _)
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hqpos.le
    · apply (div_le_one hqpos).2
      exact_mod_cast hcard
  have hgMean : Probability.avg g = 1 / (Fintype.card F : ℝ) ^ m :=
    avg_normalized_lineMultiplicity r
  have hS (R : Fin n → Line F m) :
      S R = ((markedAt R r).card : ℝ) / Fintype.card F := by
    dsimp [S, g]
    rw [← Finset.sum_div, ← Nat.cast_sum,
      ← card_markedAt_eq_sum_lineMultiplicity]
  have hmeanSum : (∑ _j : Fin n, Probability.avg g) = μ := by
    rw [hgMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [μ]
    ring
  let lower : (Fin n → Line F m) → Prop := fun R => S R < (1 / 2 : ℝ) * μ
  let upper : (Fin n → Line F m) → Prop := fun R => (3 / 2 : ℝ) * μ < S R
  let tail : ℝ := Real.exp (-((1 / 10 : ℝ) * μ))
  have hlowerProb : Probability.eventProb lower ≤ tail := by
    have hchernoff := Probability.Chernoff.eventProb_sum_lt_half_sum_avg_le
      (fun _j : Fin n => g) (fun _j ℓ => hg ℓ)
    calc
      Probability.eventProb lower =
          Probability.eventProb (fun R : Fin n → Line F m =>
            ∑ j : Fin n, g (R j) <
              (1 / 2 : ℝ) * ∑ _j : Fin n, Probability.avg g) := by
        apply congrArg Probability.eventProb
        funext R
        apply propext
        simp only [lower, S, hmeanSum]
      _ ≤ Real.exp (-((1 / 10 : ℝ) * ∑ _j : Fin n, Probability.avg g)) := hchernoff
      _ = tail := by rw [hmeanSum]
  have hlowerWeighted :
      Probability.avg (fun R : Fin n → Line F m =>
        if lower R then S R else 0) ≤ (1 / 2 : ℝ) * μ * tail := by
    calc
      Probability.avg (fun R : Fin n → Line F m =>
          if lower R then S R else 0) ≤
          Probability.avg (fun R : Fin n → Line F m =>
            (1 / 2 : ℝ) * μ * if lower R then (1 : ℝ) else 0) := by
        apply Probability.avg_le_avg
        intro R
        by_cases hR : lower R
        · simp only [hR, ite_true, mul_one]
          exact le_of_lt hR
        · simp [hR]
      _ = (1 / 2 : ℝ) * μ * Probability.eventProb lower := by
        rw [Probability.avg_mul_left]
        rfl
      _ ≤ (1 / 2 : ℝ) * μ * tail := by
        exact mul_le_mul_of_nonneg_left hlowerProb (mul_nonneg (by norm_num) hμ)
  have hmgf :
      Probability.avg (fun R : Fin n → Line F m =>
          Real.exp ((2 / 5 : ℝ) * S R)) ≤
        Real.exp ((Real.exp (2 / 5 : ℝ) - 1) * μ) := by
    have h := Probability.Chernoff.avg_exp_mul_sum_le (N := n) g hg (2 / 5 : ℝ)
    calc
      Probability.avg (fun R : Fin n → Line F m =>
          Real.exp ((2 / 5 : ℝ) * S R)) =
          Probability.avg (fun R : Fin n → Line F m =>
            Real.exp ((2 / 5 : ℝ) * ∑ j : Fin n, g (R j))) := by rfl
      _ ≤ Real.exp ((Real.exp (2 / 5 : ℝ) - 1) * Probability.avg g * (n : ℝ)) := h
      _ = Real.exp ((Real.exp (2 / 5 : ℝ) - 1) * μ) := by
        rw [hgMean]
        dsimp [μ]
        congr 1
        ring
  have hupperPoint (R : Fin n → Line F m) :
      (if upper R then S R else 0) ≤
        ((3 / 2 : ℝ) * μ + 5 / 2) * Real.exp (-((3 / 5 : ℝ) * μ)) *
          Real.exp ((2 / 5 : ℝ) * S R) := by
    by_cases hR : upper R
    · rw [ite_eq_left hR]
      have hu : 0 < S R - (3 / 2 : ℝ) * μ := sub_pos.mpr hR
      have hexp := Real.add_one_le_exp ((2 / 5 : ℝ) *
        (S R - (3 / 2 : ℝ) * μ))
      have hscaled :
          S R ≤ ((3 / 2 : ℝ) * μ + 5 / 2) *
            Real.exp ((2 / 5 : ℝ) * (S R - (3 / 2 : ℝ) * μ)) := by
        have hone : (1 : ℝ) ≤ Real.exp ((2 / 5 : ℝ) *
            (S R - (3 / 2 : ℝ) * μ)) := by
          exact Real.one_le_exp (mul_nonneg (by norm_num) hu.le)
        nlinarith
      calc
        S R ≤ ((3 / 2 : ℝ) * μ + 5 / 2) *
            Real.exp ((2 / 5 : ℝ) * (S R - (3 / 2 : ℝ) * μ)) := hscaled
        _ = ((3 / 2 : ℝ) * μ + 5 / 2) * Real.exp (-((3 / 5 : ℝ) * μ)) *
            Real.exp ((2 / 5 : ℝ) * S R) := by
          have hexpShift :
              Real.exp ((2 / 5 : ℝ) * (S R - (3 / 2 : ℝ) * μ)) =
                Real.exp (-((3 / 5 : ℝ) * μ)) *
                  Real.exp ((2 / 5 : ℝ) * S R) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexpShift]
          ring
    · rw [ite_eq_right hR]
      positivity
  have hupperWeighted :
      Probability.avg (fun R : Fin n → Line F m =>
        if upper R then S R else 0) ≤
        ((3 / 2 : ℝ) * μ + 5 / 2) * tail := by
    have hprefactor : 0 ≤ (3 / 2 : ℝ) * μ + 5 / 2 := by positivity
    have hexpFactor : 0 ≤ Real.exp (-((3 / 5 : ℝ) * μ)) := Real.exp_nonneg _
    calc
      Probability.avg (fun R : Fin n → Line F m =>
          if upper R then S R else 0) ≤
          Probability.avg (fun R : Fin n → Line F m =>
            ((3 / 2 : ℝ) * μ + 5 / 2) * Real.exp (-((3 / 5 : ℝ) * μ)) *
              Real.exp ((2 / 5 : ℝ) * S R)) := Probability.avg_le_avg hupperPoint
      _ = (((3 / 2 : ℝ) * μ + 5 / 2) * Real.exp (-((3 / 5 : ℝ) * μ))) *
            Probability.avg (fun R : Fin n → Line F m =>
              Real.exp ((2 / 5 : ℝ) * S R)) := by
        rw [Probability.avg_mul_left]
      _ ≤ (((3 / 2 : ℝ) * μ + 5 / 2) * Real.exp (-((3 / 5 : ℝ) * μ))) *
            Real.exp ((Real.exp (2 / 5 : ℝ) - 1) * μ) := by
        exact mul_le_mul_of_nonneg_left hmgf (mul_nonneg hprefactor hexpFactor)
      _ ≤ ((3 / 2 : ℝ) * μ + 5 / 2) * tail := by
        dsimp [tail]
        have hE := Probability.Chernoff.exp_two_fifths_le
        have hexponents :
            Real.exp (-((3 / 5 : ℝ) * μ)) *
                Real.exp ((Real.exp (2 / 5 : ℝ) - 1) * μ) ≤
              Real.exp (-((1 / 10 : ℝ) * μ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        nlinarith [Real.exp_nonneg (-((1 / 10 : ℝ) * μ))]
  have hsplit (R : Fin n → Line F m) :
      (if lower R ∨ upper R then S R else 0) =
        (if lower R then S R else 0) + (if upper R then S R else 0) := by
    by_cases hl : lower R <;> by_cases hu : upper R
    · have : False := by
        dsimp [lower, upper] at hl hu
        nlinarith
      exact this.elim
    · simp [hl, hu]
    · simp [hl, hu]
    · simp [hl, hu]
  have hlowerScale :
      (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m =
        (1 / 2 : ℝ) * μ := by
    dsimp [μ]
    ring
  have hupperScale :
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m =
        (3 / 2 : ℝ) * μ := by
    dsimp [μ]
    ring
  calc
    Probability.avg (fun R : Fin n → Line F m =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) =
        Probability.avg (fun R : Fin n → Line F m =>
          if lower R ∨ upper R then S R else 0) := by
      apply congrArg Probability.avg
      funext R
      rw [hlowerScale, hupperScale]
      have hx := congrArg (fun x : ℝ =>
        if x < (1 / 2 : ℝ) * μ ∨ (3 / 2 : ℝ) * μ < x then x else 0)
        (hS R).symm
      simpa only [lower, upper] using hx
    _ = Probability.avg (fun R : Fin n → Line F m =>
          (if lower R then S R else 0) + (if upper R then S R else 0)) := by
      apply congrArg Probability.avg
      funext R
      exact hsplit R
    _ = Probability.avg (fun R : Fin n → Line F m =>
          if lower R then S R else 0) +
        Probability.avg (fun R : Fin n → Line F m =>
          if upper R then S R else 0) := Probability.avg_add _ _
    _ ≤ (1 / 2 : ℝ) * μ * tail +
          ((3 / 2 : ℝ) * μ + 5 / 2) * tail :=
      add_le_add hlowerWeighted hupperWeighted
    _ = (2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
        Real.exp (-((1 / 10 : ℝ) *
          ((n : ℝ) / (Fintype.card F : ℝ) ^ m))) := by
      dsimp [μ, tail]
      ring

/-- **GS footnote 5's size-weighted exceptional-incidence estimate.**  With
high probability, at most a `ρ` fraction of all marked incidences lie over
point-columns outside the factor-three window.  The normalization uses the
exact mean marked-column size `μ = n / |F|^m`. -/
theorem randomLines_exceptionalIncidenceMass_tail_le
    (ρ : ℝ) (hρ : 0 < ρ) (hn : 0 < n) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
          Probability.avg (fun r : Fin m → F =>
            let x := ((markedAt R r).card : ℝ) / Fintype.card F
            if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
              then x else 0)) ≤
      ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
          Real.exp (-((1 / 10 : ℝ) *
            ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
        (ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) := by
  classical
  let μ : ℝ := (n : ℝ) / (Fintype.card F : ℝ) ^ m
  let bad (R : Fin n → Line F m) (r : Fin m → F) : Prop :=
    ((markedAt R r).card : ℝ) / Fintype.card F <
        (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
        ((markedAt R r).card : ℝ) / Fintype.card F
  let badIncidenceMass (R : Fin n → Line F m) : ℝ :=
    Probability.avg (fun r : Fin m → F =>
      if bad R r then ((markedAt R r).card : ℝ) / Fintype.card F else 0)
  let tail : ℝ := (2 * μ + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * μ))
  have hμ : 0 < μ := by
    dsimp [μ]
    positivity
  have hmassNonneg (R : Fin n → Line F m) : 0 ≤ badIncidenceMass R := by
    apply Probability.avg_nonneg
    intro r
    split
    · positivity
    · norm_num
  have havgMass : Probability.avg badIncidenceMass ≤ tail := by
    calc
      Probability.avg badIncidenceMass = Probability.avg (fun r : Fin m → F =>
          Probability.avg (fun R : Fin n → Line F m =>
            if bad R r then
              ((markedAt R r).card : ℝ) / Fintype.card F else 0)) := by
        dsimp [badIncidenceMass]
        exact Probability.avg_avg_comm _
      _ ≤ Probability.avg (fun _r : Fin m → F => tail) := by
        apply Probability.avg_le_avg
        intro r
        simpa only [bad, μ, tail] using
          (avg_randomLines_normalizedIncidence_bad_le (n := n) r)
      _ = tail := Probability.avg_const tail
  have hthreshold : 0 < ρ * μ := mul_pos hρ hμ
  have hmarkov :
      Probability.eventProb (fun R : Fin n → Line F m =>
          ρ * μ ≤ badIncidenceMass R) ≤ tail / (ρ * μ) := by
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ρ * μ ≤ badIncidenceMass R) =
          Probability.avg (fun R : Fin n → Line F m =>
            if ρ * μ ≤ badIncidenceMass R then (1 : ℝ) else 0) := rfl
      _ ≤ Probability.avg badIncidenceMass / (ρ * μ) :=
        Probability.avg_indicator_ge_le_div_avg badIncidenceMass hmassNonneg
          (ρ * μ) hthreshold
      _ ≤ tail / (ρ * μ) :=
        div_le_div_of_nonneg_right havgMass hthreshold.le
  simpa only [μ, bad, badIncidenceMass, tail] using hmarkov

/-- **GS footnote 5's exceptional-point incidence estimate.**  Instead of
union-bounding over every point, average the fixed-point Chernoff tail and
apply Markov: except with the displayed probability, fewer than a `rho`
fraction of points have marked-column size outside the factor-three window. -/
theorem randomLines_exceptionalPointMass_tail_le (ρ : ℝ) (hρ : 0 < ρ) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ρ ≤ Probability.avg (fun r : Fin m → F =>
          if ((markedAt R r).card : ℝ) / Fintype.card F <
                (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
                ((markedAt R r).card : ℝ) / Fintype.card F
            then (1 : ℝ) else 0)) ≤
      (2 * Real.exp (-((1 / 10 : ℝ) *
        (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ)))) / ρ := by
  classical
  let bad (R : Fin n → Line F m) (r : Fin m → F) : Prop :=
    ((markedAt R r).card : ℝ) / Fintype.card F <
        (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
        ((markedAt R r).card : ℝ) / Fintype.card F
  let badMass (R : Fin n → Line F m) : ℝ :=
    Probability.avg (fun r : Fin m → F => if bad R r then (1 : ℝ) else 0)
  let tail : ℝ := 2 * Real.exp (-((1 / 10 : ℝ) *
    (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ)))
  have hbadMassNonneg (R : Fin n → Line F m) : 0 ≤ badMass R := by
    apply Probability.avg_nonneg
    intro r
    split <;> norm_num
  have havgBadMass : Probability.avg badMass ≤ tail := by
    calc
      Probability.avg badMass = Probability.avg (fun r : Fin m → F =>
          Probability.avg (fun R : Fin n → Line F m =>
            if bad R r then (1 : ℝ) else 0)) := by
        dsimp [badMass]
        exact Probability.avg_avg_comm _
      _ ≤ Probability.avg (fun _r : Fin m → F => tail) := by
        apply Probability.avg_le_avg
        intro r
        calc
          Probability.avg (fun R : Fin n → Line F m =>
              if bad R r then (1 : ℝ) else 0) =
              Probability.eventProb (fun R : Fin n → Line F m => bad R r) := by
            unfold Probability.eventProb
            apply congrArg Probability.avg
            funext R
            by_cases hbad : bad R r <;> simp [hbad]
          _ ≤ tail := by
            simpa only [bad, tail] using
              (randomLines_markedAt_normalized_card_tail_le (n := n) r)
      _ = tail := Probability.avg_const tail
  change Probability.eventProb (fun R : Fin n → Line F m => ρ ≤ badMass R) ≤ tail / ρ
  calc
    Probability.eventProb (fun R : Fin n → Line F m => ρ ≤ badMass R) =
        Probability.avg (fun R : Fin n → Line F m =>
          if ρ ≤ badMass R then (1 : ℝ) else 0) := rfl
    _ ≤ Probability.avg badMass / ρ :=
      Probability.avg_indicator_ge_le_div_avg badMass hbadMassNonneg ρ hρ
    _ ≤ tail / ρ :=
      div_le_div_of_nonneg_right havgBadMass hρ.le

/-- **Footnote 4's uniformity hypothesis**: "`R_m` covers all points
uniformly, i.e. each point in `F^m` appears in exactly `|F|·|R_m|/|F^m|` lines of `R_m`". Here
`c` is that common column size; `uniformCover_card` shows `c·|F^m| = |R_m|·|F|`, so `c` is forced
to be GS's value. -/
def UniformCover (R : Fin n → Line F m) (c : ℕ) : Prop :=
  ∀ r : Fin m → F, (markedAt R r).card = c

/-- **"Exactly `|F|` entries in each row are marked"**, summed over columns:
the table has `|R_m|·|F|` marked entries in total. -/
theorem sum_card_markedAt (R : Fin n → Line F m) :
    ∑ r : Fin m → F, (markedAt R r).card = n * Fintype.card F := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun jt : Fin n × F => (R jt.1).eval jt.2)
    (s := (Finset.univ : Finset (Fin n × F))) (t := (Finset.univ : Finset (Fin m → F)))
    (fun x _ => Finset.mem_univ _)
  simpa [markedAt, Finset.card_univ, Fintype.card_prod] using h.symm

/-- **The uniformity constant is `|F|·|R_m|/|F^m|`**: under `UniformCover`,
`c·|F^m| = |R_m|·|F|`. -/
theorem uniformCover_card {R : Fin n → Line F m} {c : ℕ} (hcov : UniformCover R c) :
    c * Fintype.card F ^ m = n * Fintype.card F := by
  have h := sum_card_markedAt R
  rw [Finset.sum_congr rfl (fun r _ => hcov r)] at h
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, mul_comm] using h

/-- Under a uniform cover, averaging first over points and then over the marked
entries above each point is exactly the uniform average over sampled line
indices and line parameters.  This is the incidence reindex used in the
second stage of GS Lemma 3.1. -/
theorem avg_avgOn_markedAt_eq_avg_prod
    {R : Fin n → Line F m} {c : ℕ} (hcov : UniformCover R c) (hc : 0 < c)
    (g : Fin n × F → ℝ) :
    Probability.avg (fun r : Fin m → F => Probability.avgOn (markedAt R r) g) = Probability.avg g := by
  classical
  let Incidence : (Fin m → F) → Type _ :=
    fun r => {jt : Fin n × F // jt ∈ markedAt R r}
  let byPoint : (Σ r : Fin m → F, Incidence r) ≃ Fin n × F :=
  {
    toFun z := z.2.1
    invFun jt :=
      ⟨(R jt.1).eval jt.2, ⟨jt, mem_markedAt.mpr rfl⟩⟩
    left_inv z := by
      rcases z with ⟨r, ⟨jt, hjt⟩⟩
      have hpoint := mem_markedAt.mp hjt
      subst r
      rfl
    right_inv jt := rfl
  }
  have hincCard (r : Fin m → F) : Fintype.card (Incidence r) = c := by
    change Fintype.card ↥(markedAt R r) = c
    rw [Fintype.card_coe, hcov r]
  have hincNonempty (r : Fin m → F) : Nonempty (Incidence r) := by
    rw [← Fintype.card_pos_iff, hincCard r]
    exact hc
  letI (r : Fin m → F) : Nonempty (Incidence r) := hincNonempty r
  have havgOn (r : Fin m → F) :
      Probability.avg (fun a : Incidence r => g a.1) = Probability.avgOn (markedAt R r) g := by
    have hcardNe : (markedAt R r).card ≠ 0 := by
      rw [hcov r]
      omega
    rw [Probability.avgOn, dite_eq_right hcardNe]
    unfold Probability.avg
    rw [hincCard r, hcov r]
    congr 1
    change (∑ a : ↥(markedAt R r), g a.1) = (markedAt R r).sum g
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (markedAt R r) g)
  calc
    Probability.avg (fun r : Fin m → F => Probability.avgOn (markedAt R r) g) =
        Probability.avg (fun r : Fin m → F => Probability.avg (fun a : Incidence r => g a.1)) := by
      apply congrArg Probability.avg
      funext r
      exact (havgOn r).symm
    _ = Probability.avg (fun z : Σ r : Fin m → F, Incidence r => g z.2.1) := by
      exact (Probability.avg_sigma_eq_avg_avg_of_card_eq c hincCard hc
        (fun r a => g a.1)).symm
    _ = Probability.avg g := by
      simpa [byPoint] using Probability.avg_equiv byPoint g

/-! ### The value read off a marked entry, and the random function `f` -/

/-- The value the word `w` assigns to the marked entry `(j, t)`, i.e. the value GS's `w_ℓ(t)`
gives to the point `(R j)(t)` through the line `R j`. -/
def pointValue (w : Fin n → Sym F (d + 1)) (jt : Fin n × F) : F :=
  symEval (w jt.1) jt.2

/-- **A choice of a marked entry in every column** — the product randomness defining GS's `f`
(proof of GS Lemma 3.1: "selecting uniformly, for each `r ∈ F^m`, a line `ℓ` in `R_m` that passes
through `r`").  Writing this as a dependent product makes the paper's independence across
points literal. -/
abbrev PointChoice (R : Fin n → Line F m) :=
  ∀ r : Fin m → F, ↥(markedAt R r)

/-- **GS's random function `f`**: `f(r) = w_ℓ(t)` where `r = ℓ(t)` and `ℓ`
is the line of `R_m` chosen at `r`. -/
def randomFn (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1)) (σ : PointChoice R) :
    (Fin m → F) → F :=
  fun r => pointValue w (σ r).1

/-- A coordinate of GS's independently sampled `PointChoice` is uniform on the marked entries
of that point.  This is the product-marginal identity used to turn the second line in the
intersecting-lines test into the sampled value `f(r)`. -/
theorem avg_pointChoice_eval {R : Fin n → Line F m}
    (hfiberNonempty : ∀ s : Fin m → F, Nonempty ↥(markedAt R s))
    (r : Fin m → F)
    (g : Fin n × F → ℝ) :
    Probability.avg (fun σ : PointChoice R => g (σ r).1) = Probability.avgOn (markedAt R r) g := by
  classical
  letI (s : Fin m → F) : Nonempty ↥(markedAt R s) := hfiberNonempty s
  let splitChoice : PointChoice R ≃
      ↥(markedAt R r) × (∀ s : {s : Fin m → F // s ≠ r}, ↥(markedAt R s.1)) :=
    Equiv.piSplitAt r (fun s => ↥(markedAt R s))
  have havgFiber : Probability.avg (fun a : ↥(markedAt R r) => g a.1) =
      Probability.avgOn (markedAt R r) g := by
    have hcardNe : (markedAt R r).card ≠ 0 := by
      rw [← Fintype.card_coe]
      exact Fintype.card_ne_zero
    rw [Probability.avgOn, dite_eq_right hcardNe]
    unfold Probability.avg
    rw [Fintype.card_coe]
    congr 1
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (markedAt R r) g)
  calc
    Probability.avg (fun σ : PointChoice R => g (σ r).1) =
        Probability.avg (fun z : ↥(markedAt R r) ×
            (∀ s : {s : Fin m → F // s ≠ r}, ↥(markedAt R s.1)) => g z.1.1) := by
      simpa [splitChoice] using
        (Probability.avg_equiv splitChoice
          (fun z : ↥(markedAt R r) ×
            (∀ s : {s : Fin m → F // s ≠ r}, ↥(markedAt R s.1)) => g z.1.1))
    _ = Probability.avg (fun a : ↥(markedAt R r) => g a.1) :=
      Probability.avg_product_right_const
        (α := ↥(markedAt R r))
        (β := ∀ s : {s : Fin m → F // s ≠ r}, ↥(markedAt R s.1))
        (fun a => g a.1)
    _ = Probability.avgOn (markedAt R r) g := havgFiber

/-! ### The disagreement counts of footnote 4 -/

/-- The marked entries that disagree with `p`. -/
def disagreeSet (d : ℕ) (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) : Finset (Fin n × F) :=
  Finset.univ.filter fun jt =>
    pointValue w jt ≠ MvPolynomial.eval ((R jt.1).eval jt.2) p

/-- The disagreeing marked entries of a single row (line). -/
def rowDisagree (d : ℕ) (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) (j : Fin n) : Finset F :=
  Finset.univ.filter fun t =>
    pointValue w (j, t) ≠ MvPolynomial.eval ((R j).eval t) p

/-- The disagreeing marked entries of a single column (point). -/
def colDisagreeSet (d : ℕ) (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) (r : Fin m → F) : Finset (Fin n × F) :=
  (markedAt R r).filter fun jt =>
    pointValue w jt ≠ MvPolynomial.eval ((R jt.1).eval jt.2) p

/-- **The lines that do not fit `p`** (GS footnote 4: "`w_ℓ ≠ 𝒞(p)` on an `ε` fraction of
the `ℓ`'s in `R_m`"). -/
def badLines (d : ℕ) (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) : Finset (Fin n) :=
  Finset.univ.filter fun j => w j ≠ fsEncode d p (R j)

/-- The probability that the entry chosen in column `r` disagrees with `p`, i.e. the probability
that `f(r) ≠ p(r)`. -/
def colDisagree (d : ℕ) (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) (r : Fin m → F) : ℝ :=
  Probability.avgOn (markedAt R r) fun jt =>
    if pointValue w jt ≠ MvPolynomial.eval ((R jt.1).eval jt.2) p then (1 : ℝ) else 0

/-- **The expected fractional distance of a random `f` from `p`**.
Because `f` is defined independently at each point, linearity of expectation turns
`E[Δ(f, p)]` into the average over points of the per-column disagreement probability. -/
def expectedDistFromPoly (d : ℕ) (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) : ℝ :=
  Probability.avg (colDisagree d R w p)

/-- The entry chosen at `r` by a `PointChoice` is a disagreeing marked entry of column `r`
exactly when the resulting `f` disagrees with `p` at `r`. This is what makes `colDisagree` the
probability that `f(r) ≠ p(r)`. -/
theorem mem_colDisagreeSet_iff {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (σ : PointChoice R) (r : Fin m → F) :
    (σ r).1 ∈ colDisagreeSet d R w p r ↔
      randomFn R w σ r ≠ MvPolynomial.eval r p := by
  classical
  simp [colDisagreeSet, randomFn, mem_markedAt.mp (σ r).2]

/-! ### Each bad line agrees with `p` on at most `d` of its points -/

/-- The univariate polynomial recorded by a `Σ = F^{d+1}` symbol. -/
def symPoly (a : Sym F (d + 1)) : Polynomial F :=
  ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (a i)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem symPoly_eval (a : Sym F (d + 1)) (t : F) :
    (symPoly a).eval t = symEval a t := by
  simp [symPoly, symEval, Polynomial.eval_finsetSum]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem symPoly_coeff (a : Sym F (d + 1)) (i : Fin (d + 1)) :
    (symPoly a).coeff (i : ℕ) = a i := by
  classical
  rw [symPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hb (Fin.val_injective h.symm))
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fintype F] [DecidableEq F] in
theorem symPoly_natDegree_le (a : Sym F (d + 1)) : (symPoly a).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

/-- A nonzero polynomial has at most `natDegree` roots in `F`. -/
theorem card_filter_eval_eq_zero_le {q : Polynomial F} (hq : q ≠ 0) :
    (Finset.univ.filter fun t : F => q.eval t = 0).card ≤ q.natDegree := by
  classical
  have hsub : (Finset.univ.filter fun t : F => q.eval t = 0) ⊆ q.roots.toFinset := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simpa [Multiset.mem_toFinset, Polynomial.mem_roots, hq] using ht
  calc (Finset.univ.filter fun t : F => q.eval t = 0).card ≤ q.roots.toFinset.card :=
        Finset.card_le_card hsub
    _ ≤ Multiset.card q.roots := q.roots.toFinset_card_le
    _ ≤ q.natDegree := Polynomial.card_roots' q

/-- **"`w_ℓ` disagrees with `p` on all but `d` points of `ℓ`"**: if the symbol
`w_j` differs from `𝒞(p)_{R j}`, then `w_j` and `p ∘ (R j)` agree at at most `d` parameters,
because both are univariate polynomials of degree at most `d`. -/
theorem card_agree_le {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) {j : Fin n}
    (hj : w j ≠ fsEncode d p (R j)) :
    (Finset.univ.filter fun t : F =>
      pointValue w (j, t) = MvPolynomial.eval ((R j).eval t) p).card ≤ d := by
  classical
  set q : Polynomial F := symPoly (w j) - restrictToLine (R j) p with hqdef
  have hq0 : q ≠ 0 := by
    intro h
    refine hj ?_
    have heq : symPoly (w j) = restrictToLine (R j) p := by
      have := sub_eq_zero.mp (hqdef ▸ h)
      exact this
    funext i
    have := congrArg (fun r : Polynomial F => r.coeff (i : ℕ)) heq
    simpa [fsEncode] using this
  have hqd : q.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (symPoly_natDegree_le _) (restrictToLine_natDegree_le_of_mem _ hp))
  have hset : (Finset.univ.filter fun t : F =>
      pointValue w (j, t) = MvPolynomial.eval ((R j).eval t) p)
      = Finset.univ.filter fun t : F => q.eval t = 0 := by
    apply Finset.filter_congr
    intro t _
    rw [hqdef]
    simp only [Polynomial.eval_sub, symPoly_eval, restrictToLine_eval, sub_eq_zero, pointValue]
  rw [hset]
  exact (card_filter_eval_eq_zero_le hq0).trans hqd

/-- The complementary count: a bad line disagrees with `p` on at least `|F| − d` of its points. -/
theorem card_rowDisagree_ge {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) {j : Fin n}
    (hj : w j ≠ fsEncode d p (R j)) :
    Fintype.card F - d ≤ (rowDisagree d R w p j).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset F))
    (p := fun t => pointValue w (j, t) = MvPolynomial.eval ((R j).eval t) p)
  have hle := card_agree_le hp hj
  have hrow : (rowDisagree d R w p j).card
      = (Finset.univ.filter fun t : F =>
          ¬ (pointValue w (j, t) = MvPolynomial.eval ((R j).eval t) p)).card := rfl
  rw [hrow]
  simp only [Finset.card_univ] at hsplit
  omega

/-! ### The double-counting bound of footnote 4 -/

/-- The table's disagreeing entries, decomposed by rows. -/
theorem card_disagreeSet_eq_sum_rows (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) :
    (disagreeSet d R w p).card = ∑ j : Fin n, (rowDisagree d R w p j).card := by
  classical
  simp only [disagreeSet, rowDisagree, Finset.card_filter, Fintype.sum_prod_type]

/-- The table's disagreeing entries, decomposed by columns. -/
theorem card_disagreeSet_eq_sum_cols (R : Fin n → Line F m) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) :
    (disagreeSet d R w p).card = ∑ r : Fin m → F, (colDisagreeSet d R w p r).card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun jt : Fin n × F => (R jt.1).eval jt.2)
    (s := disagreeSet d R w p) (t := (Finset.univ : Finset (Fin m → F)))
    (fun x _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  congr 1
  ext jt
  simp only [disagreeSet, colDisagreeSet, markedAt, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- **"At least `ε' = (1 − d/|F|)·ε` of all marked entries are marked in disagreement with `p`"**,
in the raw counting form: the bad rows alone contribute `|F| − d`
disagreeing entries each. -/
theorem card_disagreeSet_ge {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) :
    (badLines d R w p).card * (Fintype.card F - d) ≤ (disagreeSet d R w p).card := by
  classical
  rw [card_disagreeSet_eq_sum_rows]
  calc (badLines d R w p).card * (Fintype.card F - d)
      = ∑ _j ∈ badLines d R w p, (Fintype.card F - d) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ badLines d R w p, (rowDisagree d R w p j).card := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        exact card_rowDisagree_ge hp (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j : Fin n, (rowDisagree d R w p j).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Under uniform cover, the per-column disagreement probability is the column's disagreement
count divided by the common column size. -/
theorem colDisagree_eq {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} {c : ℕ} (hcov : UniformCover R c) (hc : 0 < c)
    (r : Fin m → F) :
    colDisagree d R w p r = ((colDisagreeSet d R w p r).card : ℝ) / c := by
  classical
  have hcard : (markedAt R r).card = c := hcov r
  rw [colDisagree, Probability.avgOn, dite_eq_right (by omega : ¬ (markedAt R r).card = 0), Finset.sum_boole,
    hcard]
  rfl

/-- **The expected distance of a random `f` from `p`, as a fraction of all marked entries**:
"`ε'` equals the expected fraction of disagreement among the marked entries
in a random column". -/
theorem expectedDistFromPoly_eq {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} {c : ℕ} (hcov : UniformCover R c) (hc : 0 < c) :
    expectedDistFromPoly d R w p
      = ((disagreeSet d R w p).card : ℝ) / (n * Fintype.card F) := by
  classical
  have hcast : ((c : ℝ)) * ((Fintype.card F : ℝ) ^ m) = (n : ℝ) * Fintype.card F := by
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) (uniformCover_card hcov)
  have hcard : (Fintype.card (Fin m → F) : ℝ) = (Fintype.card F : ℝ) ^ m := by
    simp
  have hsum : ∑ r : Fin m → F, ((colDisagreeSet d R w p r).card : ℝ)
      = ((disagreeSet d R w p).card : ℝ) := by
    rw [card_disagreeSet_eq_sum_cols]; push_cast; ring
  rw [expectedDistFromPoly, Probability.avg]
  rw [Finset.sum_congr rfl (fun r _ => colDisagree_eq hcov hc r)]
  rw [← Finset.sum_div, hsum, hcard, div_div, hcast]

/-- **Footnote 4**, the first stage of Lemma 3.1's proof: if an `ε` fraction
of the lines of `R_m` do not fit `p`, and `R_m` covers all points uniformly, then a random `f`
is expected to disagree with `p` on at least a `(1 − d/|F|)·ε` fraction of the points.

The proof is the double count of the table: `|R_m|·|F|` marked entries in all, at least
`(|F| − d)` disagreeing ones in each of the `ε·|R_m|` bad rows, and an equal number `c` of marked
entries in each column. -/
theorem footnote4 {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (hn : 0 < n) (hdF : d ≤ Fintype.card F) :
    (1 - (d : ℝ) / Fintype.card F) * (((badLines d R w p).card : ℝ) / n)
      ≤ expectedDistFromPoly d R w p := by
  classical
  have hFpos : (0 : ℝ) < Fintype.card F := by
    have : 0 < Fintype.card F := Fintype.card_pos
    exact_mod_cast this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hFne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hFpos
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hcount : ((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d)
      ≤ ((disagreeSet d R w p).card : ℝ) := by
    have h := card_disagreeSet_ge (d := d) (R := R) (w := w) (p := p) hp
    calc ((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d)
        = (((badLines d R w p).card * (Fintype.card F - d) : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub hdF]; ring
      _ ≤ ((disagreeSet d R w p).card : ℝ) := by exact_mod_cast h
  have hrewrite : (1 - (d : ℝ) / Fintype.card F) * (((badLines d R w p).card : ℝ) / n)
      = (((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d)) /
        ((n : ℝ) * Fintype.card F) := by
    field_simp
  rw [expectedDistFromPoly_eq hcov hc, hrewrite]
  gcongr

/-- **The almost-uniform form of footnote 4** (footnote 5):
if every point column has between `lo` and `hi` marked entries, then the
fixed-polynomial mean-distance lower bound loses only the density ratio
`lo / hi`. -/
theorem footnote4_of_card_bounds
    {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) {lo hi : ℕ}
    (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (hn : 0 < n) (hdF : d ≤ Fintype.card F) :
    ((lo : ℝ) / (hi : ℝ)) * (1 - (d : ℝ) / Fintype.card F) *
        (((badLines d R w p).card : ℝ) / n) ≤
      expectedDistFromPoly d R w p := by
  classical
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    exact hlo.trans_le (hbounds r).1
  letI (r : Fin m → F) : Nonempty ↥(markedAt R r) := hfiberNonempty r
  have hhi : 0 < hi :=
    hlo.trans_le ((hbounds (fun _ => 0)).1.trans (hbounds (fun _ => 0)).2)
  have hFpos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hhipos : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hpointsPos : (0 : ℝ) < Fintype.card (Fin m → F) := by
    exact_mod_cast Fintype.card_pos
  have hincidenceLowerNat :
      lo * Fintype.card (Fin m → F) ≤ n * Fintype.card F := by
    calc
      lo * Fintype.card (Fin m → F) = ∑ _r : Fin m → F, lo := by
        simp [mul_comm]
      _ ≤ ∑ r : Fin m → F, (markedAt R r).card := by
        exact Finset.sum_le_sum fun r _ => (hbounds r).1
      _ = n * Fintype.card F := sum_card_markedAt R
  have hincidenceLower :
      (lo : ℝ) * Fintype.card (Fin m → F) ≤
        (n : ℝ) * Fintype.card F := by
    exact_mod_cast hincidenceLowerNat
  have hcount :
      ((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d) ≤
        ((disagreeSet d R w p).card : ℝ) := by
    have h := card_disagreeSet_ge (d := d) (R := R) (w := w) (p := p) hp
    calc
      ((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d) =
          (((badLines d R w p).card * (Fintype.card F - d) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hdF]
        ring
      _ ≤ ((disagreeSet d R w p).card : ℝ) := by exact_mod_cast h
  have hcol (r : Fin m → F) :
      ((colDisagreeSet d R w p r).card : ℝ) / hi ≤ colDisagree d R w p r := by
    have hcardPosNat : 0 < (markedAt R r).card := hlo.trans_le (hbounds r).1
    have hcardPos : (0 : ℝ) < (markedAt R r).card := by
      exact_mod_cast hcardPosNat
    have hcardNe : (markedAt R r).card ≠ 0 := Nat.ne_of_gt hcardPosNat
    rw [colDisagree, Probability.avgOn, dite_eq_right hcardNe, Finset.sum_boole]
    change ((colDisagreeSet d R w p r).card : ℝ) / hi ≤
      ((colDisagreeSet d R w p r).card : ℝ) / (markedAt R r).card
    apply (div_le_div_iff₀ hhipos hcardPos).2
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast (hbounds r).2
    · positivity
  have hcolSum :
      ((disagreeSet d R w p).card : ℝ) / hi ≤
        ∑ r : Fin m → F, colDisagree d R w p r := by
    rw [card_disagreeSet_eq_sum_cols]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun r _ => hcol r
  have hexpected :
      ((disagreeSet d R w p).card : ℝ) /
          ((hi : ℝ) * Fintype.card (Fin m → F)) ≤
        expectedDistFromPoly d R w p := by
    rw [expectedDistFromPoly, Probability.avg]
    calc
      ((disagreeSet d R w p).card : ℝ) /
            ((hi : ℝ) * Fintype.card (Fin m → F)) =
          (((disagreeSet d R w p).card : ℝ) / hi) /
            Fintype.card (Fin m → F) := by ring
      _ ≤ (∑ r : Fin m → F, colDisagree d R w p r) /
            Fintype.card (Fin m → F) :=
        div_le_div_of_nonneg_right hcolSum (le_of_lt hpointsPos)
  have hbadFactorNonneg :
      0 ≤ ((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (by exact_mod_cast hdF)
  have hcore :
      (lo : ℝ) * ((badLines d R w p).card : ℝ) *
          ((Fintype.card F : ℝ) - d) * Fintype.card (Fin m → F) ≤
        ((disagreeSet d R w p).card : ℝ) *
          ((Fintype.card F : ℝ) * n) := by
    calc
      (lo : ℝ) * ((badLines d R w p).card : ℝ) *
            ((Fintype.card F : ℝ) - d) * Fintype.card (Fin m → F) =
          (((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d)) *
            ((lo : ℝ) * Fintype.card (Fin m → F)) := by ring
      _ ≤ (((badLines d R w p).card : ℝ) * ((Fintype.card F : ℝ) - d)) *
            ((n : ℝ) * Fintype.card F) :=
        mul_le_mul_of_nonneg_left hincidenceLower hbadFactorNonneg
      _ ≤ ((disagreeSet d R w p).card : ℝ) *
            ((n : ℝ) * Fintype.card F) := by
        apply mul_le_mul_of_nonneg_right hcount
        positivity
      _ = ((disagreeSet d R w p).card : ℝ) *
            ((Fintype.card F : ℝ) * n) := by ring
  have hnormalized :
      ((lo : ℝ) * ((badLines d R w p).card : ℝ) *
          ((Fintype.card F : ℝ) - d)) /
          ((Fintype.card F : ℝ) * n) ≤
        ((disagreeSet d R w p).card : ℝ) /
          Fintype.card (Fin m → F) := by
    apply (div_le_div_iff₀ (mul_pos hFpos hnpos) hpointsPos).2
    exact hcore
  have htargetRewrite :
      ((lo : ℝ) / (hi : ℝ)) * (1 - (d : ℝ) / Fintype.card F) *
          (((badLines d R w p).card : ℝ) / n) =
        (((lo : ℝ) * ((badLines d R w p).card : ℝ) *
          ((Fintype.card F : ℝ) - d)) /
          ((Fintype.card F : ℝ) * n)) / hi := by
    field_simp
  rw [htargetRewrite]
  calc
    (((lo : ℝ) * ((badLines d R w p).card : ℝ) *
          ((Fintype.card F : ℝ) - d)) /
          ((Fintype.card F : ℝ) * n)) / hi ≤
        (((disagreeSet d R w p).card : ℝ) /
          Fintype.card (Fin m → F)) / hi :=
      div_le_div_of_nonneg_right hnormalized (le_of_lt hhipos)
    _ = ((disagreeSet d R w p).card : ℝ) /
          ((hi : ℝ) * Fintype.card (Fin m → F)) := by ring
    _ ≤ expectedDistFromPoly d R w p := hexpected

/-- **The almost-uniform form of footnote 4 used in Lemma 3.1.**  Columns in the
factor-three window cost at most `3/2` times the uniform-cover mean, while the
remaining columns are charged by their marked-incidence mass. -/
theorem footnote4_of_exceptionalIncidenceMass
    {R : Fin n → Line F m} {w : Fin n → Sym F (d + 1)}
    {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d) (ρ : ℝ)
    (hn : 0 < n) (hdF : d ≤ Fintype.card F)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    (1 - (d : ℝ) / Fintype.card F) *
        (((badLines d R w p).card : ℝ) / n) ≤
      (3 / 2 : ℝ) * expectedDistFromPoly d R w p + ρ := by
  classical
  let q : ℝ := Fintype.card F
  let M : ℝ := (Fintype.card F : ℝ) ^ m
  let μ : ℝ := (n : ℝ) / M
  let x : (Fin m → F) → ℝ := fun r =>
    ((markedAt R r).card : ℝ) / q
  let y : (Fin m → F) → ℝ := fun r =>
    ((colDisagreeSet d R w p r).card : ℝ) / q
  let exceptional : (Fin m → F) → Prop := fun r =>
    x r < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x r
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : 0 < μ := div_pos hnReal hM
  have hcolNonneg (r : Fin m → F) :
      0 ≤ colDisagree d R w p r := by
    unfold colDisagree
    apply Probability.avgOn_nonneg_of_nonneg
    intro jt _
    split <;> norm_num
  have hyLeX (r : Fin m → F) : y r ≤ x r := by
    dsimp [x, y]
    apply div_le_div_of_nonneg_right
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    · exact hq.le
  have hyEq (r : Fin m → F) :
      y r = x r * colDisagree d R w p r := by
    by_cases hcard : (markedAt R r).card = 0
    · have hcolSet : (colDisagreeSet d R w p r).card = 0 := by
        rw [colDisagreeSet, Finset.card_eq_zero.mp hcard]
        simp
      simp [x, y, hcard, hcolSet, colDisagree, Probability.avgOn]
    · have hcolFormula :
          colDisagree d R w p r =
            ((colDisagreeSet d R w p r).card : ℝ) /
              (markedAt R r).card := by
        rw [colDisagree, Probability.avgOn, dite_eq_right hcard, Finset.sum_boole]
        rfl
      rw [hcolFormula]
      dsimp [x, y]
      field_simp
  have hscale :
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m =
        (3 / 2 : ℝ) * μ := by
    dsimp [μ, M]
    ring
  have hpoint (r : Fin m → F) :
      y r ≤ (3 / 2 : ℝ) * μ * colDisagree d R w p r +
        if exceptional r then x r else 0 := by
    by_cases hr : exceptional r
    · rw [ite_eq_left hr]
      calc
        y r ≤ x r := hyLeX r
        _ ≤ (3 / 2 : ℝ) * μ * colDisagree d R w p r + x r := by
          exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hμ.le)
            (hcolNonneg r))
    · rw [ite_eq_right hr, add_zero, hyEq]
      have hxUpper : x r ≤ (3 / 2 : ℝ) * μ := by
        have hnotUpper := (not_or.mp hr).2
        rw [hscale] at hnotUpper
        exact le_of_not_gt hnotUpper
      exact mul_le_mul_of_nonneg_right hxUpper (hcolNonneg r)
  have havgY :
      Probability.avg y ≤ (3 / 2 : ℝ) * μ * expectedDistFromPoly d R w p +
        Probability.avg (fun r : Fin m → F => if exceptional r then x r else 0) := by
    calc
      Probability.avg y ≤ Probability.avg (fun r : Fin m → F =>
          (3 / 2 : ℝ) * μ * colDisagree d R w p r +
            if exceptional r then x r else 0) := Probability.avg_le_avg hpoint
      _ = Probability.avg (fun r : Fin m → F =>
            (3 / 2 : ℝ) * μ * colDisagree d R w p r) +
          Probability.avg (fun r : Fin m → F => if exceptional r then x r else 0) :=
        Probability.avg_add _ _
      _ = (3 / 2 : ℝ) * μ * expectedDistFromPoly d R w p +
          Probability.avg (fun r : Fin m → F => if exceptional r then x r else 0) := by
        rw [Probability.avg_mul_left]
        rfl
  have hexceptional' :
      Probability.avg (fun r : Fin m → F => if exceptional r then x r else 0) ≤
        ρ * μ := by
    simpa only [exceptional, x, q, μ, M] using hexceptional
  have havgYEq :
      Probability.avg y = ((disagreeSet d R w p).card : ℝ) / (q * M) := by
    unfold Probability.avg
    dsimp [y]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← card_disagreeSet_eq_sum_cols]
    change (((disagreeSet d R w p).card : ℝ) / q) /
        (Fintype.card (Fin m → F) : ℝ) =
      ((disagreeSet d R w p).card : ℝ) / (q * M)
    have hpoints : (Fintype.card (Fin m → F) : ℝ) = M := by
      simp [M]
    rw [hpoints]
    ring
  have hcount :
      ((badLines d R w p).card : ℝ) * (q - d) ≤
        ((disagreeSet d R w p).card : ℝ) := by
    have h := card_disagreeSet_ge (d := d) (R := R) (w := w) (p := p) hp
    calc
      ((badLines d R w p).card : ℝ) * (q - d) =
          (((badLines d R w p).card * (Fintype.card F - d) : ℕ) : ℝ) := by
        dsimp [q]
        push_cast [Nat.cast_sub hdF]
        ring
      _ ≤ ((disagreeSet d R w p).card : ℝ) := by exact_mod_cast h
  have hnormalized :
      μ * ((1 - (d : ℝ) / q) *
          (((badLines d R w p).card : ℝ) / n)) ≤ Probability.avg y := by
    rw [havgYEq]
    have hrearrange :
        μ * ((1 - (d : ℝ) / q) *
            (((badLines d R w p).card : ℝ) / n)) =
          (((badLines d R w p).card : ℝ) * (q - d)) / (q * M) := by
      dsimp [μ]
      field_simp
    rw [hrearrange]
    exact div_le_div_of_nonneg_right hcount (mul_nonneg hq.le hM.le)
  have hcombined :
      μ * ((1 - (d : ℝ) / q) *
          (((badLines d R w p).card : ℝ) / n)) ≤
        μ * ((3 / 2 : ℝ) * expectedDistFromPoly d R w p + ρ) := by
    calc
      μ * ((1 - (d : ℝ) / q) *
          (((badLines d R w p).card : ℝ) / n)) ≤ Probability.avg y := hnormalized
      _ ≤ (3 / 2 : ℝ) * μ * expectedDistFromPoly d R w p +
          Probability.avg (fun r : Fin m → F => if exceptional r then x r else 0) := havgY
      _ ≤ (3 / 2 : ℝ) * μ * expectedDistFromPoly d R w p + ρ * μ :=
        add_le_add (le_refl _) hexceptional'
      _ = μ * ((3 / 2 : ℝ) * expectedDistFromPoly d R w p + ρ) := by ring
  have hresult := le_of_mul_le_mul_left hcombined hμ
  simpa only [q] using hresult

/-! ### The codeword test for the truncated code -/

namespace CompatiblePair

/-- **The randomness of the truncated codeword test**: a pair of marked
entries lying over the same point, i.e. "two random lines in `R_m` that share a random point".
GS stresses that the point is selected first and the two lines next; under `UniformCover` all
columns have the same size, so the uniform distribution on this type is exactly that two-stage
sampling. -/
abbrev TruncRand (R : Fin n → Line F m) : Type _ :=
  {x : (Fin n × F) × (Fin n × F) // (R x.1.1).eval x.1.2 = (R x.2.1).eval x.2.2}

/-- The point-first presentation of `TruncRand`: a point together with two independently chosen
marked entries in its column. This is the exact carrier used in GS §3.2. -/
abbrev TruncFiberRand (R : Fin n → Line F m) : Type _ :=
  Σ r : Fin m → F, {jt // jt ∈ markedAt R r} × {jt' // jt' ∈ markedAt R r}

/-- The same-point pair randomness is equivalent to choosing the common point first and then two
marked entries in its column. Multiplicities of the indexed line family are preserved. -/
def truncRandEquiv (R : Fin n → Line F m) : TruncRand R ≃ TruncFiberRand R where
  toFun x :=
    ⟨(R x.1.1.1).eval x.1.1.2,
      ⟨x.1.1, by simp [markedAt]⟩,
      ⟨x.1.2, by simpa [markedAt] using x.2.symm⟩⟩
  invFun x :=
    ⟨(x.2.1.1, x.2.2.1), by
      have h₁ : (R x.2.1.1.1).eval x.2.1.1.2 = x.1 := by
        simpa only [markedAt, Finset.mem_filter, Finset.mem_univ, true_and] using x.2.1.2
      have h₂ : (R x.2.2.1.1).eval x.2.2.1.2 = x.1 := by
        simpa only [markedAt, Finset.mem_filter, Finset.mem_univ, true_and] using x.2.2.2
      exact h₁.trans h₂.symm⟩
  left_inv x := by
    rfl
  right_inv x := by
    rcases x with ⟨r, ⟨jt, hjt⟩, ⟨jt', hjt'⟩⟩
    have hr : (R jt.1).eval jt.2 = r := by
      simpa only [markedAt, Finset.mem_filter, Finset.mem_univ, true_and] using hjt
    subst r
    rfl

end CompatiblePair

/-- Averaging over the subtype carried by a nonempty finset is its `avgOn`. -/
theorem avg_coeFinset_eq_avgOn {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) (f : α → ℝ) :
    Probability.avg (fun x : ↥s => f x.1) = Probability.avgOn s f := by
  classical
  have hsne : s.card ≠ 0 := Finset.card_ne_zero.mpr hs
  unfold Probability.avg
  rw [show Probability.avgOn s f = s.sum f / (s.card : ℝ) by simp [Probability.avgOn, hsne]]
  rw [Fintype.card_coe]
  change ((Finset.univ : Finset ↥s).sum (fun x => f x.1)) / (s.card : ℝ) =
    s.sum f / (s.card : ℝ)
  rw [show (Finset.univ : Finset ↥s) = s.attach from rfl, Finset.sum_attach]

namespace CompatiblePair

/-- Reindex a same-point-pair average through `truncRandEquiv`, retaining both marked entries. -/
theorem truncRand_avg_eq_fiber_avg (R : Fin n → Line F m)
    (f : (Fin n × F) → (Fin n × F) → ℝ) :
    Probability.avg (fun x : TruncRand R => f x.1.1 x.1.2) =
      Probability.avg fun x : TruncFiberRand R => f x.2.1.1 x.2.2.1 := by
  let g : TruncFiberRand R → ℝ := fun x => f x.2.1.1 x.2.2.1
  simpa [g, truncRandEquiv] using Probability.avg_equiv (truncRandEquiv R) g

set_option maxHeartbeats 800000 in
/-- A point-first same-column-pair average is the outer point average followed by two independent
uniform choices from the marked column. -/
theorem truncFiberRand_avg_eq_point_avg {R : Fin n → Line F m} {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (f : (Fin n × F) → (Fin n × F) → ℝ) :
    Probability.avg (fun x : TruncFiberRand R => f x.2.1.1 x.2.2.1) =
      Probability.avg fun r : Fin m → F =>
        Probability.avgOn (markedAt R r) fun jt => Probability.avgOn (markedAt R r) fun jt' => f jt jt' := by
  classical
  have hcardMarked (r : Fin m → F) : Fintype.card ↥(markedAt R r) = c := by
    rw [Fintype.card_coe]
    exact hcov r
  have hcardFiber (r : Fin m → F) :
      Fintype.card (↥(markedAt R r) × ↥(markedAt R r)) = c * c := by
    simp only [Fintype.card_prod, hcardMarked]
  have hfubini : Probability.avg (fun x : TruncFiberRand R => f x.2.1.1 x.2.2.1) =
      Probability.avg fun r : Fin m → F =>
        Probability.avg fun p : ↥(markedAt R r) × ↥(markedAt R r) => f p.1.1 p.2.1 :=
    Probability.avg_sigma_eq_avg_avg_of_card_eq (c * c) hcardFiber (Nat.mul_pos hc hc)
      (fun _r p => f p.1.1 p.2.1)
  calc
    Probability.avg (fun x : TruncFiberRand R => f x.2.1.1 x.2.2.1) =
        Probability.avg fun r : Fin m → F =>
          Probability.avg fun p : ↥(markedAt R r) × ↥(markedAt R r) => f p.1.1 p.2.1 := hfubini
    _ = Probability.avg fun r : Fin m → F =>
        Probability.avgOn (markedAt R r) fun jt => Probability.avgOn (markedAt R r) fun jt' => f jt jt' := by
      apply congrArg Probability.avg
      funext r
      have hmarked : (markedAt R r).Nonempty :=
        Finset.card_pos.mp (by rw [hcov r]; exact hc)
      change Probability.avg (fun p : ↥(markedAt R r) × ↥(markedAt R r) => f p.1.1 p.2.1) = _
      calc
        Probability.avg (fun p : ↥(markedAt R r) × ↥(markedAt R r) => f p.1.1 p.2.1) =
            Probability.avg fun jt : ↥(markedAt R r) =>
              Probability.avg fun jt' : ↥(markedAt R r) => f jt.1 jt'.1 :=
          @Probability.avg_prod_eq_avg_avg _ _ _ _ hmarked.coe_sort hmarked.coe_sort
            (fun (jt : ↥(markedAt R r)) (jt' : ↥(markedAt R r)) => f jt.1 jt'.1)
        _ = Probability.avgOn (markedAt R r) (fun jt =>
              Probability.avg fun jt' : ↥(markedAt R r) => f jt jt'.1) :=
          avg_coeFinset_eq_avgOn _ hmarked (fun jt : Fin n × F =>
            Probability.avg fun jt' : ↥(markedAt R r) => f jt jt'.1)
        _ = Probability.avgOn (markedAt R r) (fun jt =>
              Probability.avgOn (markedAt R r) fun jt' => f jt jt') := by
          apply congrArg (Probability.avgOn (markedAt R r))
          funext jt
          exact avg_coeFinset_eq_avgOn _ hmarked (fun jt' : Fin n × F => f jt jt')

/-- A bounded-fiber version of finite Fubini: if every dependent fiber has
cardinality between `lo` and `hi`, then its uniform conditional average,
averaged uniformly over the base, is dominated (up to `lo / hi`) by the
uniform average on the sigma type.  This is the finite-distribution estimate
used below for GS's almost-uniform point-incidence experiment. -/
theorem avg_avg_le_avg_sigma_of_card_bounds
    {α : Type*} [Fintype α] [Nonempty α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (lo hi : ℕ) (hlo : 0 < lo)
    (hcard : ∀ a, lo ≤ Fintype.card (β a) ∧ Fintype.card (β a) ≤ hi)
    (f : (a : α) → β a → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ((lo : ℝ) / (hi : ℝ)) * Probability.avg (fun a => Probability.avg (f a)) ≤
      Probability.avg (fun z : Σ a, β a => f z.1 z.2) := by
  classical
  have hfiberNonempty (a : α) : Nonempty (β a) := by
    rw [← Fintype.card_pos_iff]
    exact lt_of_lt_of_le hlo (hcard a).1
  letI (a : α) : Nonempty (β a) := hfiberNonempty a
  have hhi : 0 < hi :=
    hlo.trans_le ((hcard (Classical.choice inferInstance)).1.trans
      (hcard (Classical.choice inferInstance)).2)
  have hhipos : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hlocal (a : α) :
      (lo : ℝ) * Probability.avg (f a) ≤ ∑ b : β a, f a b := by
    have hcardpos : (0 : ℝ) < Fintype.card (β a) := by
      exact_mod_cast Fintype.card_pos
    have hsum : 0 ≤ ∑ b : β a, f a b :=
      Finset.sum_nonneg fun b _ => hf a b
    calc
      (lo : ℝ) * Probability.avg (f a) =
          (lo : ℝ) * (∑ b : β a, f a b) / Fintype.card (β a) := by
        rw [Probability.avg]
        ring
      _ ≤ (Fintype.card (β a) : ℝ) * (∑ b : β a, f a b) /
          Fintype.card (β a) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hcard a).1) hsum
        · exact le_of_lt hcardpos
      _ = ∑ b : β a, f a b := by
        field_simp
  have hnum :
      (lo : ℝ) * (∑ a : α, Probability.avg (f a)) ≤
        ∑ a : α, ∑ b : β a, f a b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hlocal a
  have hden :
      (∑ a : α, (Fintype.card (β a) : ℝ)) ≤
        (Fintype.card α : ℝ) * hi := by
    calc
      (∑ a : α, (Fintype.card (β a) : ℝ)) ≤ ∑ _a : α, (hi : ℝ) := by
        exact Finset.sum_le_sum fun a _ => by exact_mod_cast (hcard a).2
      _ = (Fintype.card α : ℝ) * hi := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hsigmaNonempty : Nonempty (Σ a, β a) := by
    let a : α := Classical.choice inferInstance
    exact ⟨⟨a, Classical.choice (hfiberNonempty a)⟩⟩
  letI : Nonempty (Σ a, β a) := hsigmaNonempty
  have hdenpos : (0 : ℝ) < ∑ a : α, Fintype.card (β a) := by
    rw [← Fintype.card_sigma]
    exact_mod_cast Fintype.card_pos
  have havgNonneg : 0 ≤ ∑ a : α, Probability.avg (f a) :=
    Finset.sum_nonneg fun a _ => Probability.avg_nonneg fun b => hf a b
  change
    ((lo : ℝ) / (hi : ℝ)) *
        ((∑ a : α, Probability.avg (f a)) / (Fintype.card α : ℝ)) ≤
      (∑ z : Σ a, β a, f z.1 z.2) /
        (Fintype.card (Σ a, β a) : ℝ)
  rw [Fintype.sum_sigma, Fintype.card_sigma]
  apply (le_div_iff₀ hdenpos).2
  simp only [Nat.cast_sum]
  calc
    ((lo : ℝ) / (hi : ℝ)) *
          ((∑ a : α, Probability.avg (f a)) / (Fintype.card α : ℝ)) *
          (∑ a : α, (Fintype.card (β a) : ℝ)) ≤
        ((lo : ℝ) / (hi : ℝ)) *
          ((∑ a : α, Probability.avg (f a)) / (Fintype.card α : ℝ)) *
          ((Fintype.card α : ℝ) * hi) := by
      apply mul_le_mul_of_nonneg_left hden
      positivity
    _ = (lo : ℝ) * ∑ a : α, Probability.avg (f a) := by
      field_simp
    _ ≤ ∑ a : α, ∑ b : β a, f a b := hnum

/-- The reverse bounded-fiber comparison: after losing `lo / hi`, the
uniform average on a sigma type is dominated by the uniform base average of
its conditional fiber averages. -/
theorem mul_avg_sigma_le_avg_avg_of_card_bounds
    {α : Type*} [Fintype α] [Nonempty α]
    {β : α → Type*} [∀ a, Fintype (β a)]
    (lo hi : ℕ) (hlo : 0 < lo)
    (hcard : ∀ a, lo ≤ Fintype.card (β a) ∧ Fintype.card (β a) ≤ hi)
    (f : (a : α) → β a → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ((lo : ℝ) / (hi : ℝ)) * Probability.avg (fun z : Σ a, β a => f z.1 z.2) ≤
      Probability.avg (fun a => Probability.avg (f a)) := by
  classical
  have hfiberNonempty (a : α) : Nonempty (β a) := by
    rw [← Fintype.card_pos_iff]
    exact hlo.trans_le (hcard a).1
  letI (a : α) : Nonempty (β a) := hfiberNonempty a
  have hhi : 0 < hi :=
    hlo.trans_le ((hcard (Classical.choice inferInstance)).1.trans
      (hcard (Classical.choice inferInstance)).2)
  have hhipos : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hlocal (a : α) :
      (∑ b : β a, f a b) ≤ (hi : ℝ) * Probability.avg (f a) := by
    have hcardpos : (0 : ℝ) < Fintype.card (β a) := by
      exact_mod_cast Fintype.card_pos
    have havgNonneg : 0 ≤ Probability.avg (f a) := Probability.avg_nonneg fun b => hf a b
    calc
      (∑ b : β a, f a b) =
          (Fintype.card (β a) : ℝ) * Probability.avg (f a) := by
        rw [Probability.avg]
        field_simp
      _ ≤ (hi : ℝ) * Probability.avg (f a) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast (hcard a).2
        · exact havgNonneg
  have hnum :
      (∑ a : α, ∑ b : β a, f a b) ≤
        (hi : ℝ) * ∑ a : α, Probability.avg (f a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hlocal a
  have hden :
      (Fintype.card α : ℝ) * lo ≤
        ∑ a : α, (Fintype.card (β a) : ℝ) := by
    calc
      (Fintype.card α : ℝ) * lo = ∑ _a : α, (lo : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a : α, (Fintype.card (β a) : ℝ) := by
        exact Finset.sum_le_sum fun a _ => by exact_mod_cast (hcard a).1
  have hsigmaNonempty : Nonempty (Σ a, β a) := by
    let a : α := Classical.choice inferInstance
    exact ⟨⟨a, Classical.choice (hfiberNonempty a)⟩⟩
  letI : Nonempty (Σ a, β a) := hsigmaNonempty
  have hdenpos : (0 : ℝ) < ∑ a : α, (Fintype.card (β a) : ℝ) := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma]
    exact_mod_cast Fintype.card_pos
  have hαpos : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have havgSumNonneg : 0 ≤ ∑ a : α, Probability.avg (f a) :=
    Finset.sum_nonneg fun a _ => Probability.avg_nonneg fun b => hf a b
  change
    ((lo : ℝ) / (hi : ℝ)) *
        ((∑ z : Σ a, β a, f z.1 z.2) /
          (Fintype.card (Σ a, β a) : ℝ)) ≤
      (∑ a : α, Probability.avg (f a)) / (Fintype.card α : ℝ)
  rw [Fintype.sum_sigma, Fintype.card_sigma]
  simp only [Nat.cast_sum]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hdenpos hαpos).2
  calc
    (((lo : ℝ) / (hi : ℝ)) *
          (∑ a : α, ∑ b : β a, f a b)) * (Fintype.card α : ℝ) ≤
        (((lo : ℝ) / (hi : ℝ)) *
          ((hi : ℝ) * ∑ a : α, Probability.avg (f a))) *
          (Fintype.card α : ℝ) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left hnum (by positivity)
      · positivity
    _ = (∑ a : α, Probability.avg (f a)) *
          ((Fintype.card α : ℝ) * lo) := by
      field_simp
    _ ≤ (∑ a : α, Probability.avg (f a)) *
          (∑ a : α, (Fintype.card (β a) : ℝ)) :=
      mul_le_mul_of_nonneg_left hden havgSumNonneg
/-- The pairs of marked entries lying over a fixed point. This is the finite fiber used in the
double-counting proof of GS Lemma 3.1. -/
def truncFiber (R : Fin n → Line F m) (r : Fin m → F) :=
  {x : (Fin n × F) × (Fin n × F) //
    x.1 ∈ markedAt R r ∧ x.2 ∈ markedAt R r}

noncomputable instance truncFiberFintype (R : Fin n → Line F m) (r : Fin m → F) :
    Fintype (truncFiber R r) :=
  Fintype.subtype
    ((Finset.univ : Finset ((Fin n × F) × (Fin n × F))).filter
      fun x => x.1 ∈ markedAt R r ∧ x.2 ∈ markedAt R r)
    (by simp)

/-- The fixed-point fiber is the product of the two independent marked-entry choices. -/
def truncFiberPairEquiv (R : Fin n → Line F m) (r : Fin m → F) :
    truncFiber R r ≃ markedAt R r × markedAt R r where
  toFun x := ⟨⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩⟩
  invFun x := ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
  left_inv := by
    intro x
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨x, y⟩
    rfl

/-- Reindex the original intersecting-lines randomness by its common point. -/
def truncRandFiberEquiv (R : Fin n → Line F m) :
    TruncRand R ≃ Sigma fun r : Fin m → F => truncFiber R r where
  toFun x :=
    ⟨(R x.1.1.1).eval x.1.1.2,
      ⟨x.1, by
        constructor
        · simp [mem_markedAt]
        · simp only [mem_markedAt]
          exact x.2.symm⟩⟩
  invFun z :=
    ⟨z.2.1, by
      have h1 : (R z.2.1.1.1).eval z.2.1.1.2 = z.1 :=
        mem_markedAt.mp z.2.2.1
      have h2 : (R z.2.1.2.1).eval z.2.1.2.2 = z.1 :=
        mem_markedAt.mp z.2.2.2
      exact h1.trans h2.symm⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv := by
    rintro ⟨r, ⟨x, hx⟩⟩
    apply Sigma.subtype_ext
    · exact mem_markedAt.mp hx.1
    · rfl

theorem card_truncFiber (R : Fin n → Line F m) (r : Fin m → F) :
    Fintype.card (truncFiber R r) = (markedAt R r).card ^ 2 := by
  rw [Fintype.card_congr (truncFiberPairEquiv R r), Fintype.card_prod]
  simp only [Fintype.card_coe, pow_two]

theorem card_truncRand (R : Fin n → Line F m) :
    Fintype.card (TruncRand R) =
      ∑ r : Fin m → F, (markedAt R r).card ^ 2 := by
  rw [Fintype.card_congr (truncRandFiberEquiv R), Fintype.card_sigma]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact card_truncFiber R r

/-- Sum a quantity on intersecting-line pairs by first choosing their common point and then the
two marked entries in that point's column. -/
theorem sum_truncRand_fiber (R : Fin n → Line F m)
    (g : (Fin n × F) × (Fin n × F) → ℝ) :
    (∑ x : TruncRand R, g x.1) =
      ∑ r : Fin m → F, ∑ jt : markedAt R r, ∑ jt' : markedAt R r,
        g (jt.1, jt'.1) := by
  let e := truncRandFiberEquiv R
  calc
    (∑ x : TruncRand R, g x.1) =
        ∑ z : Sigma fun r : Fin m → F => truncFiber R r, g (e.symm z).1 := by
          simpa using (Equiv.sum_comp e (fun z => g (e.symm z).1))
    _ = ∑ r : Fin m → F, ∑ x : truncFiber R r, g (e.symm ⟨r, x⟩).1 := by
      rw [Fintype.sum_sigma]
    _ = ∑ r : Fin m → F, ∑ jt : markedAt R r, ∑ jt' : markedAt R r,
        g (jt.1, jt'.1) := by
      apply Finset.sum_congr rfl
      intro r hr
      let e' := truncFiberPairEquiv R r
      calc
        (∑ x : truncFiber R r, g (e.symm ⟨r, x⟩).1) =
            ∑ y : markedAt R r × markedAt R r,
              g (e.symm ⟨r, e'.symm y⟩).1 := by
                simpa using
                  (Equiv.sum_comp e' (fun y => g (e.symm ⟨r, e'.symm y⟩).1))
        _ = ∑ jt : markedAt R r, ∑ jt' : markedAt R r,
              g (jt.1, jt'.1) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro jt hjt
          apply Finset.sum_congr rfl
          intro jt' hjt'
          rfl

/-- The single homogeneous linear condition `q'(t') − q''(t'') = 0` checked by the truncated
codeword test. -/
def truncRow (d : ℕ) {R : Fin n → Line F m} (x : TruncRand R) (i : Fin (2 * (d + 1))) : F :=
  if (finProdFinEquiv.symm i).1 = 0
    then x.1.1.2 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    else -(x.1.2.2 ^ ((finProdFinEquiv.symm i).2 : ℕ))

/-- **The codeword test for `𝒞^{R_m}`**: select a random point `r ∈ F^m` and
two random lines of `R_m` through `r`, and check that the two univariate polynomials agree at
`r`. This compatible-pair carrier is used by the exact comparison lemmas below;
the point-first tester of the paper and the corrected finite-rate Lemma 3.1 are stated
outside this namespace. -/
def truncTester (d : ℕ) (R : Fin n → Line F m) :
    LinearCodewordTester F n (d + 1) 2 (TruncRand R) where
  query x := ![x.1.1.1, x.1.2.1]
  cond x := ⟨Matrix.of fun row i => if row = 0 then truncRow d x i else 0⟩

end CompatiblePair

omit [Fintype F] [DecidableEq F] in
/-- The value the truncated test reads off the symbol assigned to the line `R j`, for a
codeword `𝒞^{R_m}(p)`: it is `p((R j)(t))`. -/
theorem sum_truncEncode_eq {p : MvPolynomial (Fin m) F} (hp : p.totalDegree ≤ d)
    (R : Fin n → Line F m) (j : Fin n) (t : F) :
    ∑ i : Fin (d + 1), t ^ (i : ℕ) * truncEncode d R p j i
      = MvPolynomial.eval ((R j).eval t) p := by
  rw [← symEval_fsEncode hp (R j) t, symEval]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

namespace CompatiblePair

/-- The truncated test accepts exactly when the two queried symbols agree at their marked
parameters. -/
theorem truncTester_accepts_iff_pointValue_eq {R : Fin n → Line F m}
    (w : Fin n → Sym F (d + 1)) (x : TruncRand R) :
    (truncTester d R).accepts w x ↔
      pointValue w x.1.1 = pointValue w x.1.2 := by
  simp only [LinearCodewordTester.accepts, LinearConditions.Sat, truncTester]
  show (Matrix.of (fun row i => if row = 0 then truncRow d x i else 0)).mulVec _ = 0 ↔ _
  have hleft :
      (∑ i : Fin (d + 1), x.1.1.2 ^ (i : ℕ) * w x.1.1.1 i)
        = pointValue w x.1.1 := by
    rw [pointValue, symEval]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hright :
      (∑ i : Fin (d + 1), x.1.2.2 ^ (i : ℕ) * w x.1.2.1 i)
        = pointValue w x.1.2 := by
    rw [pointValue, symEval]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply] at h0
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))] at h0
    simp only [truncRow, LinearCodewordTester.view, Equiv.symm_apply_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib] at h0
    rw [hleft, hright] at h0
    linear_combination h0
  · intro h
    funext row
    by_cases hrow : row = 0
    · subst row
      simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
      simp only [truncRow, LinearCodewordTester.view, Equiv.symm_apply_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]
      rw [hleft, hright]
      linear_combination h
    · simp [Matrix.mulVec, dotProduct, hrow]

/-- **Perfect completeness of the truncated codeword test** (and GS's
completeness requirement in §2.1): the two lines meet at a common point, where both
answer polynomials evaluate to `p` of that point. -/
theorem truncTester_perfectCompleteness (d : ℕ) (R : Fin n → Line F m) :
    (truncTester d R).PerfectCompleteness (truncCodewords d R) := by
  rintro w ⟨p, hp, rfl⟩ x
  show (Matrix.of fun row i => if row = 0 then truncRow d x i else 0).mulVec _ = 0
  funext row
  by_cases hrow : row = 0
  · subst hrow
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
    simp only [truncRow, truncTester, LinearCodewordTester.view, Equiv.symm_apply_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]
    rw [sum_truncEncode_eq hp R x.1.1.1 x.1.1.2, sum_truncEncode_eq hp R x.1.2.1 x.1.2.2, x.2]
    simp
  · simp [Matrix.mulVec, dotProduct, hrow]

/-- The truncated tester accepts exactly when its two line-polynomial evaluations agree at
their common marked point.  This is the predicate identification used in the first paragraph
of GS Lemma 3.1. -/
theorem truncTester_accepts_iff (d : ℕ) (R : Fin n → Line F m)
    (w : Fin n → Sym F (d + 1)) (x : TruncRand R) :
    (truncTester d R).accepts w x ↔
      pointValue w x.1.1 = pointValue w x.1.2 := by
  have heval (jt : Fin n × F) :
      (∑ i : Fin (d + 1), jt.2 ^ (i : ℕ) * w jt.1 i) = pointValue w jt := by
    rw [pointValue, symEval]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  show (Matrix.of fun row i => if row = 0 then truncRow d x i else 0).mulVec _ = 0 ↔ _
  constructor
  · intro h
    have hzero := congrFun h (0 : Fin (2 * (d + 1)))
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply] at hzero
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))] at hzero
    simp only [truncRow, truncTester, LinearCodewordTester.view, Equiv.symm_apply_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib] at hzero
    rw [heval x.1.1, heval x.1.2] at hzero
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hzero)
  · intro h
    funext row
    by_cases hrow : row = 0
    · subst hrow
      simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
      simp only [truncRow, truncTester, LinearCodewordTester.view, Equiv.symm_apply_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]
      rw [heval x.1.1, heval x.1.2, h]
      simp
    · simp [Matrix.mulVec, dotProduct, hrow]

/-- The truncated tester's single nonzero row says exactly that the two queried line symbols have
the same value at their common point. -/
theorem truncTester_accepts_iff_pointValue_eq_matrix (d : ℕ) (R : Fin n → Line F m)
    (w : Fin n → Sym F (d + 1)) (x : TruncRand R) :
    (truncTester d R).accepts w x ↔ pointValue w x.1.1 = pointValue w x.1.2 := by
  have hmul : ((truncTester d R).cond x).matrix.mulVec ((truncTester d R).view w x) =
      fun row => if row = 0 then pointValue w x.1.1 - pointValue w x.1.2 else 0 := by
    funext row
    by_cases hrow : row = 0
    · subst hrow
      simp only [Matrix.mulVec, truncTester, Matrix.of_apply, dotProduct,
        LinearCodewordTester.view]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
      simp only [truncRow, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.isValue, ite_true, one_ne_zero, ite_false, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_mul, Finset.sum_neg_distrib]
      simp only [pointValue, symEval]
      ring_nf
    · simp [Matrix.mulVec, truncTester, dotProduct, hrow]
  rw [LinearCodewordTester.accepts, LinearConditions.Sat, hmul]
  constructor
  · intro h
    have hzero := congrFun h (0 : Fin (2 * (d + 1)))
    exact sub_eq_zero.mp (by simpa using hzero)
  · intro h
    funext row
    by_cases hrow : row = 0
    · simp [hrow, h]
    · simp [hrow]

end CompatiblePair


/-! ### The point-first truncated tester

The preceding `TruncRand` is uniform on compatible pairs and therefore weights
a point by the square of its marked-column size.  That agrees with GS's
point-first experiment only under an exact uniform cover.  The definitions
below model the experiment in the order stated in GS §3.2: choose a
covered point uniformly, then choose two marked entries through it uniformly
and independently. -/

/-- A point at which the sampled line family has at least one marked entry. -/
def CoveredPoint (R : Fin n → Line F m) :=
  {r : Fin m → F // (markedAt R r).Nonempty}

noncomputable instance coveredPointFintype (R : Fin n → Line F m) :
    Fintype (CoveredPoint R) := by
  classical
  unfold CoveredPoint
  infer_instance

noncomputable instance coveredPointDecidableEq (R : Fin n → Line F m) :
    DecidableEq (CoveredPoint R) :=
  Classical.decEq _

/-- A simultaneous choice of one marked entry at every covered point.  Using
the whole dependent product makes every coordinate marginal uniform while
keeping the outer point choice uniform even when column sizes differ. -/
abbrev CoveredPointChoice (R : Fin n → Line F m) :=
  ∀ r : CoveredPoint R, ↥(markedAt R r.1)

noncomputable instance coveredPointChoiceFintype (R : Fin n → Line F m) :
    Fintype (CoveredPointChoice R) := by
  classical
  unfold CoveredPointChoice
  infer_instance

/-- GS's point-first tester randomness: one covered point and two independent
global marked-entry choices. -/
abbrev PointFirstTruncRand (R : Fin n → Line F m) :=
  CoveredPoint R × (CoveredPointChoice R × CoveredPointChoice R)

/-- The first marked entry selected at the sampled covered point. -/
def pointFirstLeftEntry {R : Fin n → Line F m} (x : PointFirstTruncRand R) :
    Fin n × F :=
  (x.2.1 x.1).1

/-- The second marked entry selected at the sampled covered point. -/
def pointFirstRightEntry {R : Fin n → Line F m} (x : PointFirstTruncRand R) :
    Fin n × F :=
  (x.2.2 x.1).1

/-- The homogeneous row checked by the point-first truncated tester. -/
def pointFirstTruncRow (d : ℕ) {R : Fin n → Line F m}
    (x : PointFirstTruncRand R) (i : Fin (2 * (d + 1))) : F :=
  if (finProdFinEquiv.symm i).1 = 0
    then (pointFirstLeftEntry x).2 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    else -((pointFirstRightEntry x).2 ^ ((finProdFinEquiv.symm i).2 : ℕ))

/-- The literal point-first version of GS's truncated codeword tester.  Points
with no sampled line are excluded from its finite randomness carrier; their
uniform point mass is charged to the exceptional-point error in footnote 5. -/
def pointFirstTruncTester (d : ℕ) (R : Fin n → Line F m) :
    LinearCodewordTester F n (d + 1) 2 (PointFirstTruncRand R) where
  query x := ![(pointFirstLeftEntry x).1, (pointFirstRightEntry x).1]
  cond x := ⟨Matrix.of fun row i => if row = 0 then pointFirstTruncRow d x i else 0⟩

/-- The point-first tester has perfect completeness. -/
theorem pointFirstTruncTester_perfectCompleteness (d : ℕ) (R : Fin n → Line F m) :
    (pointFirstTruncTester d R).PerfectCompleteness (truncCodewords d R) := by
  rintro w ⟨p, hp, rfl⟩ x
  show (Matrix.of fun row i => if row = 0 then pointFirstTruncRow d x i else 0).mulVec _ = 0
  funext row
  by_cases hrow : row = 0
  · subst hrow
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
    simp only [pointFirstTruncRow, pointFirstTruncTester, LinearCodewordTester.view,
      Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true,
      one_ne_zero, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
      Finset.sum_neg_distrib]
    rw [sum_truncEncode_eq hp R (pointFirstLeftEntry x).1 (pointFirstLeftEntry x).2,
      sum_truncEncode_eq hp R (pointFirstRightEntry x).1 (pointFirstRightEntry x).2]
    have hleft :
        (R (pointFirstLeftEntry x).1).eval (pointFirstLeftEntry x).2 = x.1.1 :=
      mem_markedAt.mp (x.2.1 x.1).2
    have hright :
        (R (pointFirstRightEntry x).1).eval (pointFirstRightEntry x).2 = x.1.1 :=
      mem_markedAt.mp (x.2.2 x.1).2
    rw [hleft, hright]
    simp
  · simp [Matrix.mulVec, dotProduct, hrow]

/-- The point-first tester accepts exactly when the two selected evaluations
at its covered point agree. -/
theorem pointFirstTruncTester_accepts_iff (d : ℕ) (R : Fin n → Line F m)
    (w : Fin n → Sym F (d + 1)) (x : PointFirstTruncRand R) :
    (pointFirstTruncTester d R).accepts w x ↔
      pointValue w (pointFirstLeftEntry x) = pointValue w (pointFirstRightEntry x) := by
  have heval (jt : Fin n × F) :
      (∑ i : Fin (d + 1), jt.2 ^ (i : ℕ) * w jt.1 i) = pointValue w jt := by
    rw [pointValue, symEval]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  show (Matrix.of fun row i => if row = 0 then pointFirstTruncRow d x i else 0).mulVec _ = 0 ↔ _
  constructor
  · intro h
    have hzero := congrFun h (0 : Fin (2 * (d + 1)))
    simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply] at hzero
    rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))] at hzero
    simp only [pointFirstTruncRow, pointFirstTruncTester, LinearCodewordTester.view,
      Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true,
      one_ne_zero, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
      Finset.sum_neg_distrib] at hzero
    rw [heval (pointFirstLeftEntry x), heval (pointFirstRightEntry x)] at hzero
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hzero)
  · intro h
    funext row
    by_cases hrow : row = 0
    · subst hrow
      simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d + 1))]
      simp only [pointFirstTruncRow, pointFirstTruncTester, LinearCodewordTester.view,
        Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true,
        one_ne_zero, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
        Finset.sum_neg_distrib]
      rw [heval (pointFirstLeftEntry x), heval (pointFirstRightEntry x), h]
      simp
    · simp [Matrix.mulVec, dotProduct, hrow]

/-- A coordinate of a uniform global covered-point choice is uniform in that
point's marked column. -/
theorem avg_coveredPointChoice_eval {R : Fin n → Line F m}
    (r : CoveredPoint R) (g : Fin n × F → ℝ) :
    Probability.avg (fun σ : CoveredPointChoice R => g (σ r).1) =
      Probability.avgOn (markedAt R r.1) g := by
  classical
  letI (s : CoveredPoint R) : Nonempty ↥(markedAt R s.1) :=
    ⟨⟨s.2.choose, s.2.choose_spec⟩⟩
  let splitChoice : CoveredPointChoice R ≃
      ↥(markedAt R r.1) ×
        (∀ s : {s : CoveredPoint R // s ≠ r}, ↥(markedAt R s.1.1)) :=
    Equiv.piSplitAt r (fun s => ↥(markedAt R s.1))
  have havgFiber : Probability.avg (fun a : ↥(markedAt R r.1) => g a.1) =
      Probability.avgOn (markedAt R r.1) g := by
    have hcardNe : (markedAt R r.1).card ≠ 0 :=
      Finset.card_ne_zero.mpr r.2
    rw [Probability.avgOn, dite_eq_right hcardNe]
    unfold Probability.avg
    rw [Fintype.card_coe]
    congr 1
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (markedAt R r.1) g)
  calc
    Probability.avg (fun σ : CoveredPointChoice R => g (σ r).1) =
        Probability.avg (fun z : ↥(markedAt R r.1) ×
            (∀ s : {s : CoveredPoint R // s ≠ r}, ↥(markedAt R s.1.1)) => g z.1.1) := by
      simpa [splitChoice] using
        (Probability.avg_equiv splitChoice
          (fun z : ↥(markedAt R r.1) ×
            (∀ s : {s : CoveredPoint R // s ≠ r}, ↥(markedAt R s.1.1)) => g z.1.1))
    _ = Probability.avg (fun a : ↥(markedAt R r.1) => g a.1) :=
      Probability.avg_product_right_const
        (α := ↥(markedAt R r.1))
        (β := ∀ s : {s : CoveredPoint R // s ≠ r}, ↥(markedAt R s.1.1))
        (fun a => g a.1)
    _ = Probability.avgOn (markedAt R r.1) g := havgFiber

/-- The total random function used by the point-first analysis.  At a covered
point it reads the independently chosen marked entry; at an uncovered point
it uses a fixed fallback value. -/
noncomputable def pointFirstRandomFn (R : Fin n → Line F m)
    (w : Fin n → Sym F (d + 1)) (σ : CoveredPointChoice R) :
    (Fin m → F) → F :=
  fun r => if h : (markedAt R r).Nonempty
    then pointValue w (σ ⟨r, h⟩).1
    else 0

/-- GS Lemma 3.1's first-stage expectation comparison for the literal
point-first experiment.  Empty columns contribute zero to
`expectedDistFromPoly`; the fixed fallback can only increase the full-domain
distance of the sampled total function. -/
theorem avg_pointFirstRandomFn_relativeDistance_ge_expectedDistFromPoly
    {R : Fin n → Line F m} (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) :
    expectedDistFromPoly d R w p ≤
      Probability.avg (fun σ : CoveredPointChoice R =>
        PCP.RobustLTC.relativeDistance
          (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p)) := by
  classical
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  have hrelative (σ : CoveredPointChoice R) :
      PCP.RobustLTC.relativeDistance
          (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) =
        Probability.avg fun r : Fin m → F =>
          if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
            then (1 : ℝ) else 0 := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
    rw [Finset.sum_boole]
  have hpoint (r : Fin m → F) :
      colDisagree d R w p r ≤
        Probability.avg (fun σ : CoveredPointChoice R =>
          if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
            then (1 : ℝ) else 0) := by
    by_cases hcovered : (markedAt R r).Nonempty
    · let rc : CoveredPoint R := ⟨r, hcovered⟩
      have hcol :
          colDisagree d R w p r =
            Probability.avgOn (markedAt R r) fun jt =>
              if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0 := by
        unfold colDisagree Probability.avgOn
        by_cases hcard : (markedAt R r).card = 0
        · simp [hcard]
        · simp only [hcard, ↓reduceDIte]
          apply congrArg (fun z : ℝ => z / (markedAt R r).card)
          apply Finset.sum_congr rfl
          intro jt hjt
          rw [mem_markedAt.mp hjt]
      calc
        colDisagree d R w p r =
            Probability.avgOn (markedAt R r) (fun jt =>
              if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) := hcol
        _ = Probability.avg (fun σ : CoveredPointChoice R =>
              if pointValue w (σ rc).1 ≠ MvPolynomial.eval r p
                then (1 : ℝ) else 0) :=
          (avg_coveredPointChoice_eval rc (fun jt =>
            if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0)).symm
        _ ≤ Probability.avg (fun σ : CoveredPointChoice R =>
              if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
                then (1 : ℝ) else 0) := by
          apply le_of_eq
          apply congrArg Probability.avg
          funext σ
          simp [pointFirstRandomFn, hcovered, rc]
    · have hempty : markedAt R r = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hcovered
      have hcol : colDisagree d R w p r = 0 := by
        simp [colDisagree, Probability.avgOn, hempty]
      rw [hcol]
      exact Probability.avg_nonneg fun σ => by
        split <;> norm_num
  calc
    expectedDistFromPoly d R w p = Probability.avg (colDisagree d R w p) := rfl
    _ ≤ Probability.avg (fun r : Fin m → F =>
          Probability.avg (fun σ : CoveredPointChoice R =>
            if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
              then (1 : ℝ) else 0)) := Probability.avg_le_avg hpoint
    _ = Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
              then (1 : ℝ) else 0)) := Probability.avg_avg_comm _
    _ = Probability.avg (fun σ : CoveredPointChoice R =>
          PCP.RobustLTC.relativeDistance
            (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p)) := by
      apply congrArg Probability.avg
      funext σ
      exact (hrelative σ).symm

/-- GS Lemma 3.1's fixed-polynomial first-stage Chernoff bound for the
point-first experiment.  The independent coordinates are precisely the
covered points, while the distance and exponent retain the full point-space
normalization. -/
theorem pointFirstRandomFn_relativeDistance_lowerTail
    {R : Fin n → Line F m} (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) :
    Probability.eventProb (fun σ : CoveredPointChoice R =>
        PCP.RobustLTC.relativeDistance
            (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * expectedDistFromPoly d R w p) ≤
      Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
        (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  let X (r : CoveredPoint R) (a : ↥(markedAt R r.1)) : ℝ :=
    if pointValue w a.1 ≠ MvPolynomial.eval r.1 p then 1 else 0
  let covered : Finset (Fin m → F) :=
    Finset.univ.filter fun r => (markedAt R r).Nonempty
  let coveredEquiv : CoveredPoint R ≃ ↥covered :=
  {
    toFun r := ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
    invFun r := ⟨r.1, by
      have hr := r.2
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr⟩
    left_inv r := by rfl
    right_inv r := by rfl
  }
  have hcoveredSum (f : (Fin m → F) → ℝ) :
      (∑ r : CoveredPoint R, f r.1) = ∑ r ∈ covered, f r := by
    calc
      (∑ r : CoveredPoint R, f r.1) = ∑ r : ↥covered, f r.1 := by
        exact Fintype.sum_equiv coveredEquiv
          (fun r : CoveredPoint R => f r.1)
          (fun r : ↥covered => f r.1) (fun _ => rfl)
      _ = ∑ r ∈ covered, f r := by
        change (∑ r ∈ covered.attach, f r.1) = ∑ r ∈ covered, f r
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach covered f)
  have hX (r : CoveredPoint R) (a : ↥(markedAt R r.1)) :
      X r a ∈ Set.Icc (0 : ℝ) 1 := by
    unfold X
    split <;> norm_num
  have hmean (r : CoveredPoint R) :
      Probability.avg (X r) = colDisagree d R w p r.1 := by
    unfold X colDisagree
    have hcardNe : (markedAt R r.1).card ≠ 0 :=
      Finset.card_ne_zero.mpr r.2
    unfold Probability.avg
    rw [Fintype.card_coe]
    simp only [Probability.avgOn, hcardNe, ↓reduceDIte]
    apply congrArg (fun z : ℝ => z / (markedAt R r.1).card)
    calc
      (∑ a : ↥(markedAt R r.1),
          if pointValue w a.1 ≠ MvPolynomial.eval r.1 p then (1 : ℝ) else 0) =
          ∑ jt ∈ markedAt R r.1,
            if pointValue w jt ≠ MvPolynomial.eval r.1 p then (1 : ℝ) else 0 := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach (markedAt R r.1) (fun jt =>
            if pointValue w jt ≠ MvPolynomial.eval r.1 p then (1 : ℝ) else 0))
      _ = ∑ jt ∈ markedAt R r.1,
            if pointValue w jt ≠
                MvPolynomial.eval ((R jt.1).eval jt.2) p then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro jt hjt
        rw [mem_markedAt.mp hjt]
  have hmeanSum :
      (∑ r : CoveredPoint R, Probability.avg (X r)) =
        ∑ r : Fin m → F, colDisagree d R w p r := by
    calc
      (∑ r : CoveredPoint R, Probability.avg (X r)) =
          ∑ r : CoveredPoint R, colDisagree d R w p r.1 := by
        apply Finset.sum_congr rfl
        intro r _
        exact hmean r
      _ = ∑ r ∈ covered, colDisagree d R w p r :=
        hcoveredSum (colDisagree d R w p)
      _ = ∑ r : Fin m → F, colDisagree d R w p r := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r _ hnot
        have hnotCovered : ¬(markedAt R r).Nonempty := by
          simpa only [covered, Finset.mem_filter, Finset.mem_univ, true_and] using hnot
        have hempty : markedAt R r = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hnotCovered
        simp [colDisagree, Probability.avgOn, hempty]
  have hsampleLe (σ : CoveredPointChoice R) :
      (∑ r : CoveredPoint R, X r (σ r)) ≤
        ∑ r : Fin m → F,
          if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
            then (1 : ℝ) else 0 := by
    calc
      (∑ r : CoveredPoint R, X r (σ r)) =
          ∑ r : CoveredPoint R,
            if pointFirstRandomFn R w σ r.1 ≠ MvPolynomial.eval r.1 p
              then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rcases r with ⟨r, hr⟩
        simp [X, pointFirstRandomFn, hr]
      _ = ∑ r ∈ covered,
            if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
              then (1 : ℝ) else 0 :=
        hcoveredSum (fun r =>
          if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
            then (1 : ℝ) else 0)
      _ ≤ ∑ r : Fin m → F,
            if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
              then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro r _ _
        split <;> norm_num
  have hrelative (σ : CoveredPointChoice R) :
      PCP.RobustLTC.relativeDistance
          (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) =
        Probability.avg fun r : Fin m → F =>
          if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
            then (1 : ℝ) else 0 := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
    rw [Finset.sum_boole]
  have hcardPos : (0 : ℝ) < Fintype.card (Fin m → F) := by
    exact_mod_cast Fintype.card_pos
  have hscale :
      (∑ r : Fin m → F, colDisagree d R w p r) =
        expectedDistFromPoly d R w p * (Fintype.card (Fin m → F) : ℝ) := by
    rw [expectedDistFromPoly]
    unfold Probability.avg
    field_simp
  have hevent :
      Probability.eventProb (fun σ : CoveredPointChoice R =>
          PCP.RobustLTC.relativeDistance
              (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
            (1 / 2 : ℝ) * expectedDistFromPoly d R w p) ≤
        Probability.eventProb (fun σ : CoveredPointChoice R =>
          ∑ r : CoveredPoint R, X r (σ r) <
            (1 / 2 : ℝ) * ∑ r : CoveredPoint R, Probability.avg (X r)) := by
    apply Probability.eventProb_mono
    intro σ hσ
    have hfull := hσ
    rw [hrelative σ] at hfull
    unfold Probability.avg at hfull
    have hfullSum := (div_lt_iff₀ hcardPos).mp hfull
    rw [hmeanSum, hscale]
    exact (hsampleLe σ).trans_lt (by
      calc
        (∑ r : Fin m → F,
            if pointFirstRandomFn R w σ r ≠ MvPolynomial.eval r p
              then (1 : ℝ) else 0) <
            ((1 / 2 : ℝ) * expectedDistFromPoly d R w p) *
              (Fintype.card (Fin m → F) : ℝ) := hfullSum
        _ = (1 / 2 : ℝ) *
              (expectedDistFromPoly d R w p *
                (Fintype.card (Fin m → F) : ℝ)) := by ring)
  calc
    Probability.eventProb (fun σ : CoveredPointChoice R =>
        PCP.RobustLTC.relativeDistance
            (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * expectedDistFromPoly d R w p) ≤
        Probability.eventProb (fun σ : CoveredPointChoice R =>
          ∑ r : CoveredPoint R, X r (σ r) <
            (1 / 2 : ℝ) * ∑ r : CoveredPoint R, Probability.avg (X r)) := hevent
    _ ≤ Real.exp (-((1 / 10 : ℝ) *
          ∑ r : CoveredPoint R, Probability.avg (X r))) :=
      Probability.Chernoff.eventProb_pi_sum_lt_half_sum_avg_le X hX
    _ = Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
          (Fintype.card (Fin m → F) : ℝ))) := by
      rw [hmeanSum, hscale]
      ring_nf

/-- **GS Lemma 3.1's almost-uniform fixed-polynomial first-stage tail.**  The
size-weighted exceptional columns contribute the additive loss `ρ`; the
remaining factor `2/3` is exactly the reciprocal of the factor-three upper
column-density bound. -/
theorem pointFirstRandomFn_relativeDistance_lowerTail_of_exceptionalIncidenceMass
    {R : Fin n → Line F m} (ρ : ℝ) (hn : 0 < n)
    (hdF : d ≤ Fintype.card F) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    Probability.eventProb (fun σ : CoveredPointChoice R =>
        PCP.RobustLTC.relativeDistance
            (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * (2 / 3 : ℝ) *
            ((1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.relativeDistance w (truncEncode d R p) - ρ)) ≤
      Real.exp (-((1 / 10 : ℝ) *
        ((2 / 3 : ℝ) *
          ((1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p) - ρ)) *
        (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  let A : ℝ := (2 / 3 : ℝ) *
    ((1 - (d : ℝ) / Fintype.card F) *
      PCP.RobustLTC.relativeDistance w (truncEncode d R p) - ρ)
  have hline :
      PCP.RobustLTC.relativeDistance w (truncEncode d R p) =
        ((badLines d R w p).card : ℝ) / n := by
    simp [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance,
      badLines, truncEncode]
    rfl
  have hfootnote :=
    footnote4_of_exceptionalIncidenceMass (R := R) (w := w) (p := p)
      hp ρ hn hdF hexceptional
  rw [← hline] at hfootnote
  have hmeanLower : A ≤ expectedDistFromPoly d R w p := by
    dsimp [A]
    linarith
  have htail := pointFirstRandomFn_relativeDistance_lowerTail
    (R := R) (d := d) w p
  have hresult :
      Probability.eventProb (fun σ : CoveredPointChoice R =>
          PCP.RobustLTC.relativeDistance
              (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
            (1 / 2 : ℝ) * A) ≤
        Real.exp (-((1 / 10 : ℝ) * A *
          (Fintype.card (Fin m → F) : ℝ))) := by
    calc
      Probability.eventProb (fun σ : CoveredPointChoice R =>
          PCP.RobustLTC.relativeDistance
              (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
            (1 / 2 : ℝ) * A) ≤
          Probability.eventProb (fun σ : CoveredPointChoice R =>
            PCP.RobustLTC.relativeDistance
                (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p) <
              (1 / 2 : ℝ) * expectedDistFromPoly d R w p) := by
        apply Probability.eventProb_mono
        intro σ hσ
        exact hσ.trans_le (mul_le_mul_of_nonneg_left hmeanLower (by norm_num))
      _ ≤ Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
            (Fintype.card (Fin m → F) : ℝ))) := htail
      _ ≤ Real.exp (-((1 / 10 : ℝ) * A *
            (Fintype.card (Fin m → F) : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hcardNonneg :
            (0 : ℝ) ≤ Fintype.card (Fin m → F) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hmeanLower hcardNonneg]
  simpa only [A, mul_assoc] using hresult

/-- **GS Lemma 3.1's corrected point-first polynomial union bound.**  The
fixed-polynomial additive-loss tail is summed over the exact finite space
`P_{m,d}`. -/
theorem pointFirstRandomFn_exists_close_poly_le_of_exceptionalIncidenceMass
    {R : Fin n → Line F m} (ρ : ℝ) (hn : 0 < n)
    (hdF : d ≤ Fintype.card F) (w : Fin n → Sym F (d + 1))
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    Probability.eventProb (fun σ : CoveredPointChoice R =>
        ∃ p : polySpace F m d,
          PCP.RobustLTC.relativeDistance
              (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
            (1 / 2 : ℝ) * (2 / 3 : ℝ) *
              ((1 - (d : ℝ) / Fintype.card F) *
                PCP.RobustLTC.distanceToCode (truncCodewords d R) w - ρ)) ≤
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 10 : ℝ) *
          ((2 / 3 : ℝ) *
            ((1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.distanceToCode (truncCodewords d R) w - ρ)) *
          (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  have hfin : Finite (polySpace F m d) := Module.finite_of_finite F
  letI : Fintype (polySpace F m d) := Fintype.ofFinite _
  have hfieldPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hdegreeFactor : 0 ≤ 1 - (d : ℝ) / Fintype.card F := by
    rw [sub_nonneg, div_le_one hfieldPos]
    exact_mod_cast hdF
  let bad (p : polySpace F m d) (σ : CoveredPointChoice R) : Prop :=
    PCP.RobustLTC.relativeDistance
        (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
      (1 / 2 : ℝ) * (2 / 3 : ℝ) *
        ((1 - (d : ℝ) / Fintype.card F) *
          PCP.RobustLTC.distanceToCode (truncCodewords d R) w - ρ)
  let tail : ℝ := Real.exp (-((1 / 10 : ℝ) *
    ((2 / 3 : ℝ) *
      ((1 - (d : ℝ) / Fintype.card F) *
        PCP.RobustLTC.distanceToCode (truncCodewords d R) w - ρ)) *
    (Fintype.card (Fin m → F) : ℝ)))
  have hsingle (p : polySpace F m d) : Probability.eventProb (bad p) ≤ tail := by
    have hp : p.1.totalDegree ≤ d := mem_polySpace.mp p.2
    have hcodeDist :
        PCP.RobustLTC.distanceToCode (truncCodewords d R) w ≤
          PCP.RobustLTC.relativeDistance w (truncEncode d R p.1) := by
      apply PCP.RobustLTC.distanceToCode_le
      exact ⟨p.1, hp, rfl⟩
    have hscaled := mul_le_mul_of_nonneg_left hcodeDist hdegreeFactor
    calc
      Probability.eventProb (bad p) ≤
          Probability.eventProb (fun σ : CoveredPointChoice R =>
            PCP.RobustLTC.relativeDistance
                (pointFirstRandomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
              (1 / 2 : ℝ) * (2 / 3 : ℝ) *
                ((1 - (d : ℝ) / Fintype.card F) *
                  PCP.RobustLTC.relativeDistance w (truncEncode d R p.1) - ρ)) := by
        apply Probability.eventProb_mono
        intro σ hσ
        apply hσ.trans_le
        dsimp [bad] at hσ
        nlinarith
      _ ≤ Real.exp (-((1 / 10 : ℝ) *
            ((2 / 3 : ℝ) *
              ((1 - (d : ℝ) / Fintype.card F) *
                PCP.RobustLTC.relativeDistance w (truncEncode d R p.1) - ρ)) *
            (Fintype.card (Fin m → F) : ℝ))) :=
        pointFirstRandomFn_relativeDistance_lowerTail_of_exceptionalIncidenceMass
          ρ hn hdF w p.1 hp hexceptional
      _ ≤ tail := by
        dsimp [tail]
        apply Real.exp_le_exp.mpr
        have hcardNonneg :
            (0 : ℝ) ≤ Fintype.card (Fin m → F) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hscaled hcardNonneg]
  change Probability.eventProb (fun σ : CoveredPointChoice R =>
      ∃ p : polySpace F m d, bad p σ) ≤
    (Fintype.card F : ℝ) ^ Nat.choose (m + d) d * tail
  calc
    Probability.eventProb (fun σ : CoveredPointChoice R =>
        ∃ p : polySpace F m d, bad p σ) ≤
        ∑ p : polySpace F m d, Probability.eventProb (bad p) :=
      Probability.eventProb_exists_le_sum bad
    _ ≤ ∑ _p : polySpace F m d, tail := by
      apply Finset.sum_le_sum
      intro p _
      exact hsingle p
    _ = (Nat.card (polySpace F m d) : ℝ) * tail := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    _ = (Fintype.card F : ℝ) ^ Nat.choose (m + d) d * tail := by
      rw [card_polySpace, Nat.cast_pow]

set_option maxHeartbeats 800000 in
/-- The rejection probability of the literal GS tester is exactly the
uniform covered-point average of two independent conditional marked entries.
No equal-column-size hypothesis is needed. -/
theorem pointFirstTruncTester_rejProb_eq {R : Fin n → Line F m}
    (w : Fin n → Sym F (d + 1)) :
    (pointFirstTruncTester d R).rejProb w =
      Probability.avg fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) fun jt =>
          Probability.avgOn (markedAt R r.1) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0 := by
  classical
  let mismatch (r : CoveredPoint R) (τ σ : CoveredPointChoice R) : ℝ :=
    if pointValue w (τ r).1 ≠ pointValue w (σ r).1 then (1 : ℝ) else 0
  calc
    (pointFirstTruncTester d R).rejProb w =
        Probability.avg fun x : PointFirstTruncRand R =>
          if pointValue w (pointFirstLeftEntry x) ≠
              pointValue w (pointFirstRightEntry x) then (1 : ℝ) else 0 := by
      unfold LinearCodewordTester.rejProb Probability.eventProb
      apply congrArg Probability.avg
      funext x
      have hx := pointFirstTruncTester_accepts_iff d R w x
      by_cases h : pointValue w (pointFirstLeftEntry x) =
          pointValue w (pointFirstRightEntry x)
      · have ha := hx.mpr h
        simp [ha, h]
      · have ha : ¬(pointFirstTruncTester d R).accepts w x := fun ha => h (hx.mp ha)
        simp [ha, h]
    _ = Probability.avg fun r : CoveredPoint R =>
          Probability.avg fun τ : CoveredPointChoice R =>
            Probability.avg fun σ : CoveredPointChoice R => mismatch r τ σ := by
      change Probability.avg (fun x : CoveredPoint R ×
          (CoveredPointChoice R × CoveredPointChoice R) =>
            mismatch x.1 x.2.1 x.2.2) = _
      by_cases hcovered : Nonempty (CoveredPoint R)
      · letI : Nonempty (CoveredPoint R) := hcovered
        letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
          ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
        letI : Nonempty (CoveredPointChoice R) := inferInstance
        calc
          Probability.avg (fun x : CoveredPoint R ×
              (CoveredPointChoice R × CoveredPointChoice R) =>
                mismatch x.1 x.2.1 x.2.2) =
              Probability.avg (fun r : CoveredPoint R =>
                Probability.avg (fun z : CoveredPointChoice R × CoveredPointChoice R =>
                  mismatch r z.1 z.2)) :=
            Probability.avg_prod_eq_avg_avg
              (α := CoveredPoint R)
              (β := CoveredPointChoice R × CoveredPointChoice R)
              (fun r z => mismatch r z.1 z.2)
          _ = Probability.avg (fun r : CoveredPoint R =>
                Probability.avg (fun τ : CoveredPointChoice R =>
                  Probability.avg (fun σ : CoveredPointChoice R => mismatch r τ σ))) := by
            apply congrArg Probability.avg
            funext r
            exact Probability.avg_prod_eq_avg_avg
              (α := CoveredPointChoice R) (β := CoveredPointChoice R)
              (fun τ σ => mismatch r τ σ)
      · letI : IsEmpty (CoveredPoint R) := ⟨fun r => hcovered ⟨r⟩⟩
        simp [Probability.avg]
    _ = Probability.avg fun r : CoveredPoint R =>
          Probability.avgOn (markedAt R r.1) fun jt =>
            Probability.avgOn (markedAt R r.1) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0 := by
      apply congrArg Probability.avg
      funext r
      rw [← avg_coveredPointChoice_eval r]
      apply congrArg Probability.avg
      funext τ
      rw [← avg_coveredPointChoice_eval r]

/-- The randomness of the truncated tester of GS §3.2: the point-first experiment.  The uniform
compatible-pair carrier `CompatiblePair.TruncRand` is used by the bounded-fiber lemmas below. -/
abbrev TruncRand (R : Fin n → Line F m) : Type _ := PointFirstTruncRand R

/-- The truncated codeword tester of GS §3.2, using its point-first sampling order. -/
def truncTester (d : ℕ) (R : Fin n → Line F m) :
    LinearCodewordTester F n (d + 1) 2 (TruncRand R) :=
  pointFirstTruncTester d R

/-- Every sampled-line coordinate occurs in a query of the point-first truncated tester.

For line `i`, mark its parameter-zero point, force the first dependent choice at that covered
point to be `(i, 0)`, and use the first query slot. Line collisions only add other marked entries
to the same point; they cannot remove this witness. -/
theorem truncTester_query_coverage (d : ℕ) (R : Fin n → Line F m) (i : Fin n) :
    ∃ (omega : TruncRand R) (t : Fin 2), (truncTester d R).query omega t = i := by
  classical
  let r : CoveredPoint R :=
    ⟨(R i).eval 0, ⟨(i, 0), mem_markedAt.mpr rfl⟩⟩
  let sigma : CoveredPointChoice R :=
    fun s => ⟨s.2.choose, s.2.choose_spec⟩
  let target : (markedAt R r.1 : Set (Fin n × F)) :=
    ⟨(i, 0), mem_markedAt.mpr rfl⟩
  let tau : CoveredPointChoice R :=
    Function.update sigma r target
  let omega : TruncRand R := (r, (tau, sigma))
  refine ⟨omega, 0, ?_⟩
  change (tau r).1.1 = i
  rw [show tau r = target by simp [tau]]

/-- Perfect completeness of the point-first truncated tester. -/
theorem truncTester_perfectCompleteness (d : ℕ) (R : Fin n → Line F m) :
    (truncTester d R).PerfectCompleteness (truncCodewords d R) := by
  simpa only [truncTester] using pointFirstTruncTester_perfectCompleteness d R

/-- The point-first truncated tester checks equality of the two selected evaluations. -/
theorem truncTester_accepts_iff (d : ℕ) (R : Fin n → Line F m)
    (w : Fin n → Sym F (d + 1)) (x : TruncRand R) :
    (truncTester d R).accepts w x ↔
      pointValue w (pointFirstLeftEntry x) = pointValue w (pointFirstRightEntry x) := by
  simpa only [truncTester] using pointFirstTruncTester_accepts_iff d R w x

/-- Rejection probability of the point-first truncated tester as a covered-point average. -/
theorem truncTester_rejProb_eq {R : Fin n → Line F m}
    (w : Fin n → Sym F (d + 1)) :
    (truncTester d R).rejProb w =
      Probability.avg fun r : CoveredPoint R =>
        Probability.avgOn (markedAt R r.1) fun jt =>
          Probability.avgOn (markedAt R r.1) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0 := by
  simpa only [truncTester] using pointFirstTruncTester_rejProb_eq (d := d) w

/-! ### From additive slack to an exact finite tester -/

/-- Concatenate the `q` queried `F^ℓ` symbols into the field vector read by a linear tester.
This is the answer-side map used when its structural `LinearConditions` acceptance predicate is
viewed as the general `CodewordTester` of §2.1. -/
def linearTesterAnswerView {F : Type*} {q ℓ : ℕ} (a : Fin q → Sym F ℓ) : Fin (q * ℓ) → F :=
  fun i => a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Remove the finite additive slack from a linear tester at a fixed finite block length.

This is the exact finite-word step needed after GS Lemma 3.1: if a linear tester rejects with
`c₀ * distance - γ`, then `γ ≤ c₀/(2n)` gives an ordinary codeword tester rejecting with
`(c₀/2) * ε`. The proof keeps the paper's two cases: codewords have nonpositive admissible
`ε`, while a non-codeword is at least one coordinate away from a nonempty finite code. -/
def finiteCodewordTesterOfLinearRejectsFar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ q : ℕ} {Rand : Type*} [Fintype Rand]
    (T : LinearCodewordTester F n ℓ q Rand)
    (C : Set (Fin n → Sym F ℓ)) (c₀ γ : ℝ)
    (hC : C.Nonempty)
    (hcomplete : T.PerfectCompleteness C)
    (hfar : T.RejectsFar C c₀ γ)
    (hc₀ : 0 < c₀)
    (hn : 0 < n)
    (hγ : γ ≤ c₀ / (2 * (n : ℝ))) :
    CodewordTester (Sym F ℓ) C q Rand (fun ε => (c₀ / 2) * ε) where
  query := T.query
  accept := fun R a => (T.cond R).Sat (linearTesterAnswerView a)
  completeness := by
    intro w hw R
    have h := hcomplete w hw R
    change (T.cond R).Sat (linearTesterAnswerView (fun i => w (T.query R i)))
    rw [show linearTesterAnswerView (fun i => w (T.query R i)) = T.view w R by rfl]
    exact h
  soundness := by
    intro w ε hε
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnreal
    have hprob : 0 ≤ T.rejProb w := Probability.eventProb_nonneg _
    have hrejeq :
        Probability.eventProb (fun R => ¬ (T.cond R).Sat
          (linearTesterAnswerView (fun i => w (T.query R i)))) = T.rejProb w := by
      rfl
    by_cases hw : w ∈ C
    · have hdist : PCP.RobustLTC.distanceToCode C w ≤ 0 := by
        calc
          PCP.RobustLTC.distanceToCode C w ≤
              PCP.RobustLTC.relativeDistance w w :=
            PCP.RobustLTC.distanceToCode_le hw
          _ = 0 := by simp [PCP.RobustLTC.relativeDistance]
      have hε0 : ε ≤ 0 := hε.trans hdist
      have hleft : (c₀ / 2) * ε ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hε0
      rw [hrejeq]
      exact hleft.trans hprob
    · have hgap := PCP.RobustLTC.CBound.distanceToCode_ge_inv_card_of_not_mem
        (C := C) (r := w) hC hw
      rw [Fintype.card_fin] at hgap
      have hdistScaled : c₀ / (n : ℝ) ≤
          c₀ * PCP.RobustLTC.distanceToCode C w := by
        have hmul := mul_le_mul_of_nonneg_left hgap hc₀.le
        calc
          c₀ / (n : ℝ) = c₀ * (1 / (n : ℝ)) := by ring
          _ ≤ c₀ * PCP.RobustLTC.distanceToCode C w := hmul
      have hleft : (c₀ / 2) * ε ≤
          c₀ * PCP.RobustLTC.distanceToCode C w - γ := by
        by_cases hsmall : ε ≤ 1 / (n : ℝ)
        · have hsmall' := mul_le_mul_of_nonneg_left hsmall
            (div_nonneg hc₀.le (show (0 : ℝ) ≤ 2 by norm_num))
          have hbase : c₀ / (2 * (n : ℝ)) ≤
              c₀ * PCP.RobustLTC.distanceToCode C w - γ := by
            have hrel : c₀ / (n : ℝ) = 2 * (c₀ / (2 * (n : ℝ))) := by ring
            nlinarith [hdistScaled, hγ, hrel]
          have hscaled : (c₀ / 2) * ε ≤ c₀ / (2 * (n : ℝ)) := by
            have hrel : (c₀ / 2) * (1 / (n : ℝ)) = c₀ / (2 * (n : ℝ)) := by
              field_simp [hnne]
            rw [← hrel]
            exact hsmall'
          exact hscaled.trans hbase
        · have hlarge : 1 / (n : ℝ) < ε := lt_of_not_ge hsmall
          have hlarge' := mul_lt_mul_of_pos_left hlarge
            (div_pos hc₀ (show (0 : ℝ) < 2 by norm_num))
          have hγ' : γ ≤ (c₀ / 2) * ε := by
            have hstrict : c₀ / (2 * (n : ℝ)) < (c₀ / 2) * ε := by
              have hrel : (c₀ / 2) * (1 / (n : ℝ)) = c₀ / (2 * (n : ℝ)) := by
                field_simp [hnne]
              rw [← hrel]
              exact hlarge'
            exact hγ.trans hstrict.le
          have hmul := mul_le_mul_of_nonneg_left hε hc₀.le
          linarith
      rw [hrejeq]
      exact hleft.trans (hfar w)

/-- Every sampled truncated code has a zero codeword, so the finite distance gap is available for
the exact finite tester. -/
theorem truncCodewords_nonempty (d : ℕ) (R : Fin n → Line F m) :
    (truncCodewords d R).Nonempty := by
  refine ⟨truncEncode d R 0, ⟨0, ?_, rfl⟩⟩
  simp

/-- The two-query codeword tester for the truncated code obtained from the `RejectsFar`
conclusion of Lemma 3.1 once the additive slack satisfies `γ ≤ (1/4096)/(2n)`. -/
def truncCodewordTester_of_rejectsFar {R : Fin n → Line F m} {γ : ℝ}
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) (1 / 4096) γ)
    (hn : 0 < n) (hγ : γ ≤ (1 / 4096 : ℝ) / (2 * (n : ℝ))) :
    CodewordTester (Sym F (d + 1)) (truncCodewords d R) 2 (TruncRand R)
      (fun ε => ((1 / 4096 : ℝ) / 2) * ε) := by
  exact finiteCodewordTesterOfLinearRejectsFar (T := truncTester d R)
    (C := truncCodewords d R) (c₀ := 1 / 4096) (γ := γ)
    (truncCodewords_nonempty d R) (truncTester_perfectCompleteness d R) hR
    (by norm_num) hn hγ

/-- A good sampled line family gives the exact finite tester conclusion for the paper's block
code.  The only remaining hypotheses are the finite additive-slack budget and the
`RejectsFar` conclusion of Lemma 3.1; no flattened message/output identification is used. -/
theorem truncBlockCode_locallyTestable_of_rejectsFar {R : Fin n → Line F m} {γ : ℝ}
    (hR : (truncTester d R).RejectsFar (truncCodewords d R) (1 / 4096) γ)
    (hn : 0 < n) (hγ : γ ≤ (1 / 4096 : ℝ) / (2 * (n : ℝ))) :
    BlockCode.LocallyTestable (truncBlockCode d R) 2 := by
  refine ⟨TruncRand R, inferInstance, (1 / 4096 : ℝ) / 2, by norm_num, ?_⟩
  have hT := truncCodewordTester_of_rejectsFar (d := d) hR hn hγ
  rw [truncBlockCode_codewords_eq]
  simpa using (show Nonempty
      (CodewordTester (Sym F (d + 1)) (truncCodewords d R) 2 (TruncRand R)
        (fun ε => ((1 / 4096 : ℝ) / 2) * ε)) from ⟨hT⟩)

/-- Restricting a `[0,1]` point observable to the covered points loses at
most the uniform mass of uncovered points.  This is the additive
exceptional-set comparison required by GS footnote 5. -/
theorem avg_le_avg_coveredPoint_add_uncoveredMass {R : Fin n → Line F m}
    (f : (Fin m → F) → ℝ) (hfNonneg : ∀ r, 0 ≤ f r) (hfOne : ∀ r, f r ≤ 1) :
    Probability.avg f ≤
      Probability.avg (fun r : CoveredPoint R => f r.1) +
        Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
  classical
  let covered : Finset (Fin m → F) :=
    Finset.univ.filter fun r => (markedAt R r).Nonempty
  let uncovered : Finset (Fin m → F) :=
    Finset.univ.filter fun r => ¬(markedAt R r).Nonempty
  let coveredEquiv : CoveredPoint R ≃ ↥covered :=
  {
    toFun r := ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩
    invFun r := ⟨r.1, by
      have hr := r.2
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr⟩
    left_inv r := by rfl
    right_inv r := by rfl
  }
  have hpointsCard : 0 < Fintype.card (Fin m → F) := Fintype.card_pos
  have hpointsCardReal : (0 : ℝ) < Fintype.card (Fin m → F) := by
    exact_mod_cast hpointsCard
  have havgUniv :
      Probability.avg f = Probability.avgOn (Finset.univ : Finset (Fin m → F)) f := by
    unfold Probability.avg Probability.avgOn
    simp only [Finset.card_univ, Nat.ne_of_gt hpointsCard, ↓reduceDIte]
  have havgCovered :
      Probability.avg (fun r : CoveredPoint R => f r.1) = Probability.avgOn covered f := by
    have hcoveredFun :
        (fun r : CoveredPoint R => f r.1) =
          (fun r : CoveredPoint R => f (coveredEquiv r).1) := by
      funext r
      rfl
    calc
      Probability.avg (fun r : CoveredPoint R => f r.1) =
          Probability.avg (fun r : CoveredPoint R => f (coveredEquiv r).1) := by
        rw [hcoveredFun]
      _ =
          Probability.avg (fun r : ↥covered => f r.1) := by
        exact Probability.avg_equiv coveredEquiv (fun r : ↥covered => f r.1)
      _ = Probability.avgOn covered f := by
        unfold Probability.avg Probability.avgOn
        by_cases hcovered : covered.card = 0
        · haveI : IsEmpty ↥covered :=
            Fintype.card_eq_zero_iff.mp (by simpa using hcovered)
          simp [hcovered]
        · simp only [hcovered, ↓reduceDIte, Fintype.card_coe]
          congr 1
          simpa only [Finset.attach_eq_univ] using
            (Finset.sum_attach covered f)
  have hcoveredNonneg : 0 ≤ Probability.avgOn covered f :=
    Probability.avgOn_nonneg_of_nonneg covered f fun r _ => hfNonneg r
  have huncoveredLeOne : Probability.avgOn uncovered f ≤ 1 := by
    unfold Probability.avgOn
    by_cases huncovered : uncovered.card = 0
    · simp [huncovered]
    · simp only [huncovered, ↓reduceDIte]
      have hcardPos : (0 : ℝ) < uncovered.card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.card_ne_zero.mp huncovered)
      apply (div_le_iff₀ hcardPos).2
      calc
        ∑ r ∈ uncovered, f r ≤ ∑ _r ∈ uncovered, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => hfOne r
        _ = 1 * (uncovered.card : ℝ) := by simp
  have hcoveredRatioNonneg :
      0 ≤ (covered.card : ℝ) / Fintype.card (Fin m → F) := by positivity
  have huncoveredRatioNonneg :
      0 ≤ (uncovered.card : ℝ) / Fintype.card (Fin m → F) := by positivity
  have hcoveredRatioLeOne :
      (covered.card : ℝ) / Fintype.card (Fin m → F) ≤ 1 := by
    apply (div_le_one hpointsCardReal).2
    exact_mod_cast Finset.card_le_univ covered
  have huncoveredMass :
      Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) =
        (uncovered.card : ℝ) / Fintype.card (Fin m → F) := by
    calc
      Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) =
          Probability.avg (fun r : Fin m → F =>
            if ¬(markedAt R r).Nonempty then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext r
        by_cases hr : (markedAt R r).Nonempty <;> simp [hr]
      _ = (uncovered.card : ℝ) / Fintype.card (Fin m → F) := by
        rw [Probability.avg_indicator_eq_card_filter_div_card]
  rw [havgUniv, Probability.avgOn_filter_add_compl
    (Finset.univ : Finset (Fin m → F))
    (fun r => (markedAt R r).Nonempty) f]
  change
    (covered.card : ℝ) / Fintype.card (Fin m → F) * Probability.avgOn covered f +
        (uncovered.card : ℝ) / Fintype.card (Fin m → F) * Probability.avgOn uncovered f ≤
      Probability.avg (fun r : CoveredPoint R => f r.1) +
        Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1)
  rw [havgCovered, huncoveredMass]
  have huncoveredTerm :
      (uncovered.card : ℝ) / Fintype.card (Fin m → F) * Probability.avgOn uncovered f ≤
        (uncovered.card : ℝ) / Fintype.card (Fin m → F) := by
    simpa using mul_le_mul_of_nonneg_left huncoveredLeOne huncoveredRatioNonneg
  exact add_le_add
    (mul_le_of_le_one_left hcoveredNonneg hcoveredRatioLeOne)
    huncoveredTerm

/-- The full uniform point-first mismatch is at most the point-first tester's
rejection probability plus the mass of points at which no sampled line is
available. -/
theorem avg_pointMismatch_le_pointFirstTruncTester_rejProb_add_uncoveredMass
    {R : Fin n → Line F m} (w : Fin n → Sym F (d + 1)) :
    Probability.avg (fun r : Fin m → F =>
        Probability.avgOn (markedAt R r) fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) ≤
      (pointFirstTruncTester d R).rejProb w +
        Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
  classical
  let mismatch (r : Fin m → F) : ℝ :=
    Probability.avgOn (markedAt R r) fun jt =>
      Probability.avgOn (markedAt R r) fun jt' =>
        if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0
  have havgOnLeOne (s : Finset (Fin n × F))
      (g : Fin n × F → ℝ) (hg : ∀ x ∈ s, g x ≤ 1) : Probability.avgOn s g ≤ 1 := by
    unfold Probability.avgOn
    by_cases hs : s.card = 0
    · simp [hs]
    · simp only [hs, ↓reduceDIte]
      have hcardPos : (0 : ℝ) < s.card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.card_ne_zero.mp hs)
      apply (div_le_iff₀ hcardPos).2
      calc
        ∑ x ∈ s, g x ≤ ∑ _x ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum hg
        _ = 1 * (s.card : ℝ) := by simp
  have hmismatchNonneg (r : Fin m → F) : 0 ≤ mismatch r := by
    apply Probability.avgOn_nonneg_of_nonneg
    intro jt _
    apply Probability.avgOn_nonneg_of_nonneg
    intro jt' _
    split <;> norm_num
  have hmismatchOne (r : Fin m → F) : mismatch r ≤ 1 := by
    dsimp only [mismatch]
    apply havgOnLeOne
    intro jt _
    apply havgOnLeOne
    intro jt' _
    split <;> norm_num
  have hrestrict := avg_le_avg_coveredPoint_add_uncoveredMass
    (R := R) mismatch hmismatchNonneg hmismatchOne
  calc
    Probability.avg (fun r : Fin m → F =>
        Probability.avgOn (markedAt R r) fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
        Probability.avg mismatch := by rfl
    _ ≤ Probability.avg (fun r : CoveredPoint R => mismatch r.1) +
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) := hrestrict
    _ = (pointFirstTruncTester d R).rejProb w +
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
      rw [pointFirstTruncTester_rejProb_eq]

/-- Every uncovered point belongs to the lower half of the factor-three
incidence tail as soon as the sample contains at least one indexed line. -/
theorem uncoveredPointMass_le_exceptionalPointMass
    (R : Fin n → Line F m) (hn : 0 < n) :
    Probability.avg (fun r : Fin m → F =>
        if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤
      Probability.avg (fun r : Fin m → F =>
        if ((markedAt R r).card : ℝ) / Fintype.card F <
              (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
              ((markedAt R r).card : ℝ) / Fintype.card F
          then (1 : ℝ) else 0) := by
  classical
  apply Probability.avg_le_avg
  intro r
  by_cases hcovered : (markedAt R r).Nonempty
  · rw [ite_eq_left hcovered]
    split <;> norm_num
  · have hcard : (markedAt R r).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hcovered
    have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
    have hfieldCard : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos
    have hlower :
        (0 : ℝ) < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m := by
      positivity
    have hbad :
        ((markedAt R r).card : ℝ) / Fintype.card F <
              (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m <
              ((markedAt R r).card : ℝ) / Fintype.card F :=
      Or.inl (by simpa only [hcard, Nat.cast_zero, zero_div] using hlower)
    rw [ite_eq_right hcovered]
    rw [ite_eq_left hbad]

/-- With the same probability as GS's exceptional-incidence estimate, the
uniform mass of points on no sampled line is below `rho`. -/
theorem randomLines_uncoveredPointMass_tail_le
    (ρ : ℝ) (hρ : 0 < ρ) (hn : 0 < n) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ρ ≤ Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1)) ≤
      (2 * Real.exp (-((1 / 10 : ℝ) *
        (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ)))) / ρ := by
  refine (Probability.eventProb_mono ?_).trans
    (randomLines_exceptionalPointMass_tail_le (n := n) ρ hρ)
  intro R hmass
  exact hmass.trans (uncoveredPointMass_le_exceptionalPointMass R hn)

namespace CompatiblePair

/-- **The reduction to a point-vs-line test**: "the probability that the
original intersecting-lines test accepts `w` equals the probability that the point-vs-line test
accepts `w` along with the resulting random `f`, because the (random) value `f(r)` may be viewed
as obtained from a (second) random line that passes through `r`."

The right-hand side is literally that: an outer average over the point `r`, then the value read
from the line queried by the point-vs-line test, compared with `f(r)` — the value read from an
independent uniformly chosen marked entry of the same column.

The proof identifies the uniform distribution on `TruncRand R` with the two-stage sampling
"uniform point, then two independent uniform marked entries of its column". This is where
`UniformCover` is used: all columns have size `c`, so each column carries the same weight `c²`
among the pairs. -/
theorem truncTester_rejProb_eq {R : Fin n → Line F m} {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (w : Fin n → Sym F (d + 1)) :
    (truncTester d R).rejProb w
      = Probability.avg fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0 := by
  classical
  let Incidence : (Fin m → F) → Type _ :=
    fun r => {jt : Fin n × F // jt ∈ markedAt R r}
  let pairByPoint : TruncRand R ≃ Σ r : Fin m → F, Incidence r × Incidence r :=
  {
    toFun x :=
      ⟨(R x.1.1.1).eval x.1.1.2,
        ⟨⟨x.1.1, mem_markedAt.mpr rfl⟩,
          ⟨x.1.2, mem_markedAt.mpr x.2.symm⟩⟩⟩
    invFun z :=
      ⟨(z.2.1.1, z.2.2.1),
        (mem_markedAt.mp z.2.1.2).trans (mem_markedAt.mp z.2.2.2).symm⟩
    left_inv x := by
      apply Subtype.ext
      rfl
    right_inv z := by
      rcases z with ⟨r, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
      simp only [mem_markedAt] at ha hb
      subst r
      rfl
  }
  have hincCard (r : Fin m → F) : Fintype.card (Incidence r) = c := by
    change Fintype.card ↥(markedAt R r) = c
    rw [Fintype.card_coe, hcov r]
  have hincNonempty (r : Fin m → F) : Nonempty (Incidence r) := by
    rw [← Fintype.card_pos_iff, hincCard r]
    exact hc
  letI (r : Fin m → F) : Nonempty (Incidence r) := hincNonempty r
  have hpairCard (r : Fin m → F) : Fintype.card (Incidence r × Incidence r) = c * c := by
    simp [hincCard]
  have hpairCardPos : 0 < c * c := Nat.mul_pos hc hc
  have havgOn (r : Fin m → F) (g : Fin n × F → ℝ) :
      Probability.avg (fun a : Incidence r => g a.1) = Probability.avgOn (markedAt R r) g := by
    have hcardNe : (markedAt R r).card ≠ 0 := by
      rw [hcov r]
      omega
    rw [Probability.avgOn, dite_eq_right hcardNe]
    unfold Probability.avg
    rw [hincCard r, hcov r]
    congr 1
    change (∑ a : ↥(markedAt R r), g a.1) = (markedAt R r).sum g
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (markedAt R r) g)
  calc
    (truncTester d R).rejProb w =
        Probability.avg fun x : TruncRand R =>
          if pointValue w x.1.1 ≠ pointValue w x.1.2 then (1 : ℝ) else 0 := by
      unfold LinearCodewordTester.rejProb Probability.eventProb
      apply congrArg Probability.avg
      funext x
      have hx := truncTester_accepts_iff d R w x
      by_cases h : pointValue w x.1.1 = pointValue w x.1.2
      · have ha := hx.mpr h
        simp [ha, h]
      · have ha : ¬(truncTester d R).accepts w x := fun ha => h (hx.mp ha)
        simp [ha, h]
    _ = Probability.avg fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
          if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0 := by
      simpa [pairByPoint] using
        (Probability.avg_equiv pairByPoint
          (fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
            if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0))
    _ = Probability.avg fun r : Fin m → F =>
          Probability.avg fun ab : Incidence r × Incidence r =>
            if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0 := by
      exact Probability.avg_sigma_eq_avg_avg_of_card_eq
        (α := Fin m → F) (β := fun r => Incidence r × Incidence r)
        (c * c) hpairCard hpairCardPos
          (fun r ab =>
            if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0)
    _ = Probability.avg fun r : Fin m → F =>
          Probability.avg (fun a : Incidence r =>
            Probability.avg fun b : Incidence r =>
              if pointValue w a.1 ≠ pointValue w b.1 then (1 : ℝ) else 0) := by
      apply congrArg Probability.avg
      funext r
      exact Probability.avg_prod_eq_avg_avg
        (α := Incidence r) (β := Incidence r)
        (fun a b => if pointValue w a.1 ≠ pointValue w b.1 then (1 : ℝ) else 0)
    _ = Probability.avg fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0 := by
      apply congrArg Probability.avg
      funext r
      calc
        Probability.avg (fun a : Incidence r =>
            Probability.avg fun b : Incidence r =>
              if pointValue w a.1 ≠ pointValue w b.1 then (1 : ℝ) else 0) =
            Probability.avg (fun a : Incidence r =>
              Probability.avgOn (markedAt R r) fun jt' =>
                if pointValue w a.1 ≠ pointValue w jt' then (1 : ℝ) else 0) := by
          apply congrArg Probability.avg
          funext a
          exact havgOn r (fun jt' =>
            if pointValue w a.1 ≠ pointValue w jt' then (1 : ℝ) else 0)
        _ = Probability.avgOn (markedAt R r) (fun jt =>
              Probability.avgOn (markedAt R r) fun jt' =>
                if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) :=
          havgOn r (fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0)

set_option maxHeartbeats 800000 in
/-- **GS's almost-uniform point transport** (footnote 5):
if every point has between `lo` and `hi` marked entries, then the
uniform compatible-pair test dominates the paper's uniform point-first
experiment by the squared density ratio `(lo / hi)²`.  The square is forced by
the two independently selected marked entries above the point. -/
theorem sq_mul_avg_pointMismatch_le_truncTester_rejProb_of_card_bounds
    {R : Fin n → Line F m} {lo hi : ℕ} (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (w : Fin n → Sym F (d + 1)) :
    ((lo : ℝ) / (hi : ℝ)) ^ 2 *
        Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) ≤
      (truncTester d R).rejProb w := by
  classical
  let Incidence : (Fin m → F) → Type _ :=
    fun r => {jt : Fin n × F // jt ∈ markedAt R r}
  let pairByPoint : TruncRand R ≃ Σ r : Fin m → F, Incidence r × Incidence r :=
  {
    toFun x :=
      ⟨(R x.1.1.1).eval x.1.1.2,
        ⟨⟨x.1.1, mem_markedAt.mpr rfl⟩,
          ⟨x.1.2, mem_markedAt.mpr x.2.symm⟩⟩⟩
    invFun z :=
      ⟨(z.2.1.1, z.2.2.1),
        (mem_markedAt.mp z.2.1.2).trans (mem_markedAt.mp z.2.2.2).symm⟩
    left_inv x := by
      apply Subtype.ext
      rfl
    right_inv z := by
      rcases z with ⟨r, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩
      simp only [mem_markedAt] at ha hb
      subst r
      rfl
  }
  have hincCard (r : Fin m → F) :
      Fintype.card (Incidence r) = (markedAt R r).card := by
    exact Fintype.card_coe _
  have hincNonempty (r : Fin m → F) : Nonempty (Incidence r) := by
    rw [← Fintype.card_pos_iff, hincCard r]
    exact lt_of_lt_of_le hlo (hbounds r).1
  letI (r : Fin m → F) : Nonempty (Incidence r) := hincNonempty r
  have hpairBounds (r : Fin m → F) :
      lo * lo ≤ Fintype.card (Incidence r × Incidence r) ∧
        Fintype.card (Incidence r × Incidence r) ≤ hi * hi := by
    rw [Fintype.card_prod, hincCard r]
    exact ⟨Nat.mul_le_mul (hbounds r).1 (hbounds r).1,
      Nat.mul_le_mul (hbounds r).2 (hbounds r).2⟩
  have havgOn (r : Fin m → F) (g : Fin n × F → ℝ) :
      Probability.avg (fun a : Incidence r => g a.1) = Probability.avgOn (markedAt R r) g := by
    have hcardNe : (markedAt R r).card ≠ 0 := by
      exact Nat.ne_of_gt (lt_of_lt_of_le hlo (hbounds r).1)
    rw [Probability.avgOn, dite_eq_right hcardNe]
    unfold Probability.avg
    rw [hincCard r]
    congr 1
    change (∑ a : ↥(markedAt R r), g a.1) = (markedAt R r).sum g
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (markedAt R r) g)
  have hpairAvg (r : Fin m → F) :
      Probability.avg (fun ab : Incidence r × Incidence r =>
          if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0) =
        Probability.avgOn (markedAt R r) fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0 := by
    calc
      Probability.avg (fun ab : Incidence r × Incidence r =>
          if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0) =
          Probability.avg (fun a : Incidence r =>
            Probability.avg fun b : Incidence r =>
              if pointValue w a.1 ≠ pointValue w b.1 then (1 : ℝ) else 0) := by
        exact Probability.avg_prod_eq_avg_avg
          (α := Incidence r) (β := Incidence r)
          (fun a b => if pointValue w a.1 ≠ pointValue w b.1 then (1 : ℝ) else 0)
      _ = Probability.avg (fun a : Incidence r =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w a.1 ≠ pointValue w jt' then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext a
        exact havgOn r (fun jt' =>
          if pointValue w a.1 ≠ pointValue w jt' then (1 : ℝ) else 0)
      _ = Probability.avgOn (markedAt R r) (fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) := by
        exact havgOn r (fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0)
  have htransport :
      (((lo * lo : ℕ) : ℝ) / ((hi * hi : ℕ) : ℝ)) *
          Probability.avg (fun r : Fin m → F =>
            Probability.avg fun ab : Incidence r × Incidence r =>
              if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0) ≤
        Probability.avg (fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
          if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0) := by
    refine avg_avg_le_avg_sigma_of_card_bounds
      (α := Fin m → F) (β := fun r => Incidence r × Incidence r)
      (lo * lo) (hi * hi) (Nat.mul_pos hlo hlo) hpairBounds
      (fun r ab =>
        if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0) ?_
    intro r ab
    split <;> norm_num
  have hhi : 0 < hi :=
    hlo.trans_le ((hbounds (fun _ => 0)).1.trans (hbounds (fun _ => 0)).2)
  have hfactor :
      (((lo * lo : ℕ) : ℝ) / ((hi * hi : ℕ) : ℝ)) =
        ((lo : ℝ) / (hi : ℝ)) ^ 2 := by
    simp only [Nat.cast_mul, pow_two]
    have hhine : (hi : ℝ) ≠ 0 := by positivity
    field_simp [hhine]
  have hpoint :
      Probability.avg (fun r : Fin m → F =>
          Probability.avg fun ab : Incidence r × Incidence r =>
            if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0) =
        Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) := by
    apply congrArg Probability.avg
    funext r
    exact hpairAvg r
  have hrejection :
      (truncTester d R).rejProb w =
        Probability.avg (fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
          if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0) := by
    calc
      (truncTester d R).rejProb w =
          Probability.avg fun x : TruncRand R =>
            if pointValue w x.1.1 ≠ pointValue w x.1.2 then (1 : ℝ) else 0 := by
        unfold LinearCodewordTester.rejProb Probability.eventProb
        apply congrArg Probability.avg
        funext x
        have hx := truncTester_accepts_iff d R w x
        by_cases h : pointValue w x.1.1 = pointValue w x.1.2
        · have ha := hx.mpr h
          simp [ha, h]
        · have ha : ¬(truncTester d R).accepts w x := fun ha => h (hx.mp ha)
          simp [ha, h]
      _ = Probability.avg (fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
            if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0) := by
        simpa [pairByPoint] using
          (Probability.avg_equiv pairByPoint
            (fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
              if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0))
  calc
    ((lo : ℝ) / (hi : ℝ)) ^ 2 *
          Probability.avg (fun r : Fin m → F =>
            Probability.avgOn (markedAt R r) fun jt =>
              Probability.avgOn (markedAt R r) fun jt' =>
                if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
        (((lo * lo : ℕ) : ℝ) / ((hi * hi : ℕ) : ℝ)) *
          Probability.avg (fun r : Fin m → F =>
            Probability.avg fun ab : Incidence r × Incidence r =>
              if pointValue w ab.1.1 ≠ pointValue w ab.2.1 then (1 : ℝ) else 0) := by
      rw [hfactor, hpoint]
    _ ≤ Probability.avg (fun z : Σ r : Fin m → F, Incidence r × Incidence r =>
          if pointValue w z.2.1.1 ≠ pointValue w z.2.2.1 then (1 : ℝ) else 0) := htransport
    _ = (truncTester d R).rejProb w := hrejection.symm

/-- **GS Lemma 3.1's point-vs-line reduction**: the rejection
probability of the intersecting-lines test is the expected point-vs-line disagreement after
independently selecting the random function `f` on every point. -/
theorem truncTester_rejProb_eq_avg_pointChoice {R : Fin n → Line F m} {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (w : Fin n → Sym F (d + 1)) :
    (truncTester d R).rejProb w =
      Probability.avg fun σ : PointChoice R =>
        Probability.avg fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0 := by
  classical
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, hcov r]
    exact hc
  letI (r : Fin m → F) : Nonempty ↥(markedAt R r) := hfiberNonempty r
  let mismatch (r : Fin m → F) (τ σ : PointChoice R) : ℝ :=
    if pointValue w (τ r).1 ≠ randomFn R w σ r then (1 : ℝ) else 0
  have hpair (r : Fin m → F) :
      Probability.avgOn (markedAt R r) (fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
        Probability.avg (fun τ : PointChoice R =>
          Probability.avg fun σ : PointChoice R => mismatch r τ σ) := by
    rw [← avg_pointChoice_eval hfiberNonempty r]
    apply congrArg Probability.avg
    funext τ
    rw [← avg_pointChoice_eval hfiberNonempty r]
    rfl
  rw [truncTester_rejProb_eq hcov hc]
  calc
    Probability.avg (fun r : Fin m → F =>
        Probability.avgOn (markedAt R r) fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
        Probability.avg (fun r : Fin m → F =>
          Probability.avg fun τ : PointChoice R =>
            Probability.avg fun σ : PointChoice R => mismatch r τ σ) := by
      apply congrArg Probability.avg
      funext r
      exact hpair r
    _ = Probability.avg (fun r : Fin m → F =>
          Probability.avg fun σ : PointChoice R =>
            Probability.avg fun τ : PointChoice R => mismatch r τ σ) := by
      apply congrArg Probability.avg
      funext r
      exact Probability.avg_avg_comm (fun τ σ => mismatch r τ σ)
    _ = Probability.avg (fun σ : PointChoice R =>
          Probability.avg fun r : Fin m → F =>
            Probability.avg fun τ : PointChoice R => mismatch r τ σ) :=
      Probability.avg_avg_comm _
    _ = Probability.avg fun σ : PointChoice R =>
          Probability.avg fun r : Fin m → F =>
            Probability.avgOn (markedAt R r) fun jt =>
              if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0 := by
      apply congrArg Probability.avg
      funext σ
      apply congrArg Probability.avg
      funext r
      exact avg_pointChoice_eval hfiberNonempty r (fun jt =>
        if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)

/-- **The first-stage expectation identity in GS Lemma 3.1**:
the expected relative distance of the independently sampled function `f` from a fixed
polynomial `p` is the point average of the corresponding column-disagreement probabilities. -/
theorem avg_randomFn_relativeDistance_eq_expectedDistFromPoly
    {R : Fin n → Line F m}
    (hfiberNonempty : ∀ r : Fin m → F, Nonempty ↥(markedAt R r))
    (w : Fin n → Sym F (d + 1)) (p : MvPolynomial (Fin m) F) :
    Probability.avg (fun σ : PointChoice R =>
      PCP.RobustLTC.relativeDistance
        (randomFn R w σ) (fun r => MvPolynomial.eval r p)) =
      expectedDistFromPoly d R w p := by
  classical
  letI (r : Fin m → F) : Nonempty ↑(markedAt R r) := hfiberNonempty r
  have hrelative (σ : PointChoice R) :
      PCP.RobustLTC.relativeDistance
          (randomFn R w σ) (fun r => MvPolynomial.eval r p) =
        Probability.avg fun r : Fin m → F =>
          if randomFn R w σ r ≠ MvPolynomial.eval r p then (1 : ℝ) else 0 := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
    rw [Finset.sum_boole]
  calc
    Probability.avg (fun σ : PointChoice R =>
        PCP.RobustLTC.relativeDistance
          (randomFn R w σ) (fun r => MvPolynomial.eval r p)) =
        Probability.avg (fun σ : PointChoice R =>
          Probability.avg fun r : Fin m → F =>
            if randomFn R w σ r ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) := by
      apply congrArg Probability.avg
      funext σ
      exact hrelative σ
    _ = Probability.avg (fun r : Fin m → F =>
          Probability.avg fun σ : PointChoice R =>
            if randomFn R w σ r ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) :=
      Probability.avg_avg_comm _
    _ = expectedDistFromPoly d R w p := by
      unfold expectedDistFromPoly
      apply congrArg Probability.avg
      funext r
      change Probability.avg (fun σ : PointChoice R =>
          if pointValue w (σ r).1 ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) =
        colDisagree d R w p r
      calc
        Probability.avg (fun σ : PointChoice R =>
            if pointValue w (σ r).1 ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) =
            Probability.avgOn (markedAt R r) (fun jt =>
              if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) :=
          avg_pointChoice_eval hfiberNonempty r (fun jt =>
            if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0)
        _ = colDisagree d R w p r := by
          unfold colDisagree
          have hcardNe : (markedAt R r).card ≠ 0 := by
            rw [← Fintype.card_coe]
            exact Fintype.card_ne_zero
          simp only [Probability.avgOn, hcardNe, ↓reduceDIte]
          apply congrArg (fun z : ℝ => z / (markedAt R r).card)
          apply Finset.sum_congr rfl
          intro jt hjt
          rw [mem_markedAt.mp hjt]

/-- **GS Lemma 3.1's first-stage Chernoff bound**: for a fixed
polynomial, the independently sampled function falls below half of its expected distance only
with probability exponentially small in that expectation times the number of points. -/
theorem randomFn_relativeDistance_lowerTail
    {R : Fin n → Line F m}
    (hfiberNonempty : ∀ r : Fin m → F, Nonempty ↥(markedAt R r))
    (w : Fin n → Sym F (d + 1)) (p : MvPolynomial (Fin m) F) :
    Probability.eventProb (fun σ : PointChoice R =>
        PCP.RobustLTC.relativeDistance
            (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * expectedDistFromPoly d R w p) ≤
      Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
        (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  letI (r : Fin m → F) : Nonempty ↥(markedAt R r) := hfiberNonempty r
  let X (r : Fin m → F) (a : ↥(markedAt R r)) : ℝ :=
    if pointValue w a.1 ≠ MvPolynomial.eval r p then 1 else 0
  have hX (r : Fin m → F) (a : ↥(markedAt R r)) :
      X r a ∈ Set.Icc (0 : ℝ) 1 := by
    unfold X
    split <;> norm_num
  have hmean (r : Fin m → F) : Probability.avg (X r) = colDisagree d R w p r := by
    unfold X colDisagree
    have hcardNe : (markedAt R r).card ≠ 0 := by
      rw [← Fintype.card_coe]
      exact Fintype.card_ne_zero
    unfold Probability.avg
    rw [Fintype.card_coe]
    simp only [Probability.avgOn, hcardNe, ↓reduceDIte]
    apply congrArg (fun z : ℝ => z / (markedAt R r).card)
    calc
      (∑ a : ↥(markedAt R r),
          if pointValue w a.1 ≠ MvPolynomial.eval r p then (1 : ℝ) else 0) =
          ∑ jt ∈ markedAt R r,
            if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0 := by
        simpa only [Finset.attach_eq_univ] using
          (Finset.sum_attach (markedAt R r) (fun jt =>
            if pointValue w jt ≠ MvPolynomial.eval r p then (1 : ℝ) else 0))
      _ = ∑ jt ∈ markedAt R r,
            if pointValue w jt ≠
                MvPolynomial.eval ((R jt.1).eval jt.2) p then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro jt hjt
        rw [mem_markedAt.mp hjt]
  have hrelative (σ : PointChoice R) :
      PCP.RobustLTC.relativeDistance
          (randomFn R w σ) (fun r => MvPolynomial.eval r p) =
        Probability.avg fun r : Fin m → F =>
          if randomFn R w σ r ≠ MvPolynomial.eval r p then (1 : ℝ) else 0 := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance Probability.avg
    rw [Finset.sum_boole]
  have hsample (σ : PointChoice R) :
      (∑ r : Fin m → F, X r (σ r)) =
        ∑ r : Fin m → F,
          if randomFn R w σ r ≠ MvPolynomial.eval r p then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    rfl
  have hmeanSum :
      (∑ r : Fin m → F, Probability.avg (X r)) =
        ∑ r : Fin m → F, colDisagree d R w p r := by
    apply Finset.sum_congr rfl
    intro r _
    exact hmean r
  have hcardPos : (0 : ℝ) < Fintype.card (Fin m → F) := by
    exact_mod_cast Fintype.card_pos
  have hevent :
      Probability.eventProb (fun σ : PointChoice R =>
          PCP.RobustLTC.relativeDistance
              (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
            (1 / 2 : ℝ) * expectedDistFromPoly d R w p) =
        Probability.eventProb (fun S : PointChoice R =>
          ∑ r : Fin m → F, X r (S r) <
            (1 / 2 : ℝ) * ∑ r : Fin m → F, Probability.avg (X r)) := by
    apply congrArg Probability.eventProb
    funext σ
    apply propext
    rw [hrelative σ, expectedDistFromPoly, hsample σ, hmeanSum]
    unfold Probability.avg
    rw [← mul_div_assoc]
    exact div_lt_div_iff_of_pos_right hcardPos
  have hscale :
      (∑ r : Fin m → F, Probability.avg (X r)) =
        expectedDistFromPoly d R w p * (Fintype.card (Fin m → F) : ℝ) := by
    rw [hmeanSum, expectedDistFromPoly]
    unfold Probability.avg
    field_simp
  rw [hevent]
  have htail := Probability.Chernoff.eventProb_pi_sum_lt_half_sum_avg_le X hX
  calc
    Probability.eventProb (fun S : PointChoice R =>
        ∑ r : Fin m → F, X r (S r) <
          (1 / 2 : ℝ) * ∑ r : Fin m → F, Probability.avg (X r)) ≤
        Real.exp (-((1 / 10 : ℝ) * ∑ r : Fin m → F, Probability.avg (X r))) := htail
    _ = Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
          (Fintype.card (Fin m → F) : ℝ))) := by
      rw [hscale]
      ring_nf

/-- **The fixed-polynomial first-stage tail in GS Lemma 3.1**:
footnote 4 replaces the random function's mean distance by `(1-d/|F|)` times the distance of
the received line word from the fixed polynomial's truncated encoding. -/
theorem randomFn_relativeDistance_lowerTail_of_lineDistance
    {R : Fin n → Line F m} {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (hn : 0 < n)
    (hdF : d ≤ Fintype.card F) (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    Probability.eventProb (fun σ : PointChoice R =>
        PCP.RobustLTC.relativeDistance
            (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p)) ≤
      Real.exp (-((1 / 10 : ℝ) *
        ((1 - (d : ℝ) / Fintype.card F) *
          PCP.RobustLTC.relativeDistance w (truncEncode d R p)) *
        (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, hcov r]
    exact hc
  have hline :
      PCP.RobustLTC.relativeDistance w (truncEncode d R p) =
        ((badLines d R w p).card : ℝ) / n := by
    simp [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance,
      badLines, truncEncode]
    rfl
  have hmeanLower :
      (1 - (d : ℝ) / Fintype.card F) *
          PCP.RobustLTC.relativeDistance w (truncEncode d R p) ≤
        expectedDistFromPoly d R w p := by
    rw [hline]
    exact footnote4 hp hcov hc hn hdF
  have htail := randomFn_relativeDistance_lowerTail hfiberNonempty w p
  calc
    Probability.eventProb (fun σ : PointChoice R =>
        PCP.RobustLTC.relativeDistance
            (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p)) ≤
        Probability.eventProb (fun σ : PointChoice R =>
          PCP.RobustLTC.relativeDistance
              (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
            (1 / 2 : ℝ) * expectedDistFromPoly d R w p) := by
      apply Probability.eventProb_mono
      intro σ hσ
      have hthreshold :
          (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.relativeDistance w (truncEncode d R p) ≤
            (1 / 2 : ℝ) * expectedDistFromPoly d R w p := by
        nlinarith
      exact hσ.trans_le hthreshold
    _ ≤ Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
          (Fintype.card (Fin m → F) : ℝ))) := htail
    _ ≤ Real.exp (-((1 / 10 : ℝ) *
          ((1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p)) *
          (Fintype.card (Fin m → F) : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hcardNonneg : (0 : ℝ) ≤ Fintype.card (Fin m → F) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hmeanLower hcardNonneg]

/-- **The almost-uniform fixed-polynomial first-stage tail in GS Lemma 3.1**:
bounded point-incidence counts replace exact cover
at the cost of the single density ratio `lo / hi` in both the distance
threshold and the Chernoff exponent. -/
theorem randomFn_relativeDistance_lowerTail_of_lineDistance_of_card_bounds
    {R : Fin n → Line F m} {lo hi : ℕ} (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (hn : 0 < n) (hdF : d ≤ Fintype.card F)
    (w : Fin n → Sym F (d + 1))
    (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d) :
    Probability.eventProb (fun σ : PointChoice R =>
        PCP.RobustLTC.relativeDistance
            (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
            (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p)) ≤
      Real.exp (-((1 / 10 : ℝ) *
        (((lo : ℝ) / (hi : ℝ)) *
          (1 - (d : ℝ) / Fintype.card F) *
          PCP.RobustLTC.relativeDistance w (truncEncode d R p)) *
        (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    exact hlo.trans_le (hbounds r).1
  have hline :
      PCP.RobustLTC.relativeDistance w (truncEncode d R p) =
        ((badLines d R w p).card : ℝ) / n := by
    simp [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance,
      badLines, truncEncode]
    rfl
  have hmeanLower :
      ((lo : ℝ) / (hi : ℝ)) * (1 - (d : ℝ) / Fintype.card F) *
          PCP.RobustLTC.relativeDistance w (truncEncode d R p) ≤
        expectedDistFromPoly d R w p := by
    rw [hline]
    exact footnote4_of_card_bounds hp hlo hbounds hn hdF
  have htail := randomFn_relativeDistance_lowerTail hfiberNonempty w p
  calc
    Probability.eventProb (fun σ : PointChoice R =>
        PCP.RobustLTC.relativeDistance
            (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
          (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
            (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p)) ≤
        Probability.eventProb (fun σ : PointChoice R =>
          PCP.RobustLTC.relativeDistance
              (randomFn R w σ) (fun r => MvPolynomial.eval r p) <
            (1 / 2 : ℝ) * expectedDistFromPoly d R w p) := by
      apply Probability.eventProb_mono
      intro σ hσ
      have hthreshold :
          (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
              (1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.relativeDistance w (truncEncode d R p) ≤
            (1 / 2 : ℝ) * expectedDistFromPoly d R w p := by
        nlinarith
      exact hσ.trans_le hthreshold
    _ ≤ Real.exp (-((1 / 10 : ℝ) * expectedDistFromPoly d R w p *
          (Fintype.card (Fin m → F) : ℝ))) := htail
    _ ≤ Real.exp (-((1 / 10 : ℝ) *
          (((lo : ℝ) / (hi : ℝ)) *
            (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.relativeDistance w (truncEncode d R p)) *
          (Fintype.card (Fin m → F) : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hcardNonneg : (0 : ℝ) ≤ Fintype.card (Fin m → F) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hmeanLower hcardNonneg]

/-- **GS Lemma 3.1's uniform-cover first-stage union bound**:
the probability that the random function is too close to any degree-`≤ d` polynomial is at
most the number of such polynomials times the fixed-polynomial Chernoff tail. -/
theorem randomFn_exists_close_poly_le
    {R : Fin n → Line F m} {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (hn : 0 < n)
    (hdF : d ≤ Fintype.card F) (w : Fin n → Sym F (d + 1)) :
    Probability.eventProb (fun σ : PointChoice R =>
        ∃ p : polySpace F m d,
          PCP.RobustLTC.relativeDistance
              (randomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
            (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.distanceToCode (truncCodewords d R) w) ≤
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 10 : ℝ) *
          ((1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.distanceToCode (truncCodewords d R) w) *
          (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  have hfin : Finite (polySpace F m d) := Module.finite_of_finite F
  letI : Fintype (polySpace F m d) := Fintype.ofFinite _
  have hfieldPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hfactor : 0 ≤ 1 - (d : ℝ) / Fintype.card F := by
    rw [sub_nonneg, div_le_one hfieldPos]
    exact_mod_cast hdF
  let bad (p : polySpace F m d) (σ : PointChoice R) : Prop :=
    PCP.RobustLTC.relativeDistance
        (randomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
      (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
        PCP.RobustLTC.distanceToCode (truncCodewords d R) w
  let tail : ℝ := Real.exp (-((1 / 10 : ℝ) *
    ((1 - (d : ℝ) / Fintype.card F) *
      PCP.RobustLTC.distanceToCode (truncCodewords d R) w) *
    (Fintype.card (Fin m → F) : ℝ)))
  have hsingle (p : polySpace F m d) : Probability.eventProb (bad p) ≤ tail := by
    have hp : p.1.totalDegree ≤ d := mem_polySpace.mp p.2
    have hcodeDist :
        PCP.RobustLTC.distanceToCode (truncCodewords d R) w ≤
          PCP.RobustLTC.relativeDistance w (truncEncode d R p.1) := by
      apply PCP.RobustLTC.distanceToCode_le
      exact ⟨p.1, hp, rfl⟩
    calc
      Probability.eventProb (bad p) ≤
          Probability.eventProb (fun σ : PointChoice R =>
            PCP.RobustLTC.relativeDistance
                (randomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
              (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
                PCP.RobustLTC.relativeDistance w (truncEncode d R p.1)) := by
        apply Probability.eventProb_mono
        intro σ hσ
        apply hσ.trans_le
        have hscaled := mul_le_mul_of_nonneg_left hcodeDist hfactor
        nlinarith
      _ ≤ Real.exp (-((1 / 10 : ℝ) *
            ((1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.relativeDistance w (truncEncode d R p.1)) *
            (Fintype.card (Fin m → F) : ℝ))) :=
        randomFn_relativeDistance_lowerTail_of_lineDistance
          hcov hc hn hdF w p.1 hp
      _ ≤ tail := by
        dsimp [tail]
        apply Real.exp_le_exp.mpr
        have hcardNonneg : (0 : ℝ) ≤ Fintype.card (Fin m → F) := Nat.cast_nonneg _
        have hfactorScaled := mul_le_mul_of_nonneg_left hcodeDist hfactor
        have hscaled := mul_le_mul_of_nonneg_right hfactorScaled hcardNonneg
        nlinarith
  change Probability.eventProb (fun σ : PointChoice R =>
      ∃ p : polySpace F m d, bad p σ) ≤
        (Fintype.card F : ℝ) ^ Nat.choose (m + d) d * tail
  calc
    Probability.eventProb (fun σ : PointChoice R => ∃ p : polySpace F m d, bad p σ) ≤
        ∑ p : polySpace F m d, Probability.eventProb (bad p) :=
      Probability.eventProb_exists_le_sum bad
    _ ≤ ∑ _p : polySpace F m d, tail := by
      apply Finset.sum_le_sum
      intro p _
      exact hsingle p
    _ = (Nat.card (polySpace F m d) : ℝ) * tail := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    _ = (Fintype.card F : ℝ) ^ Nat.choose (m + d) d * tail := by
      rw [card_polySpace, Nat.cast_pow]

/-- **GS Lemma 3.1's almost-uniform first-stage union bound**:
under bounded point-incidence counts, the
probability that the random function is too close to some degree-`≤ d`
polynomial has the same finite union bound with the density ratio `lo / hi`.
-/
theorem randomFn_exists_close_poly_le_of_card_bounds
    {R : Fin n → Line F m} {lo hi : ℕ} (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (hn : 0 < n) (hdF : d ≤ Fintype.card F)
    (w : Fin n → Sym F (d + 1)) :
    Probability.eventProb (fun σ : PointChoice R =>
        ∃ p : polySpace F m d,
          PCP.RobustLTC.relativeDistance
              (randomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
            (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
              (1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.distanceToCode (truncCodewords d R) w) ≤
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 10 : ℝ) *
          (((lo : ℝ) / (hi : ℝ)) *
            (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.distanceToCode (truncCodewords d R) w) *
          (Fintype.card (Fin m → F) : ℝ))) := by
  classical
  have hfin : Finite (polySpace F m d) := Module.finite_of_finite F
  letI : Fintype (polySpace F m d) := Fintype.ofFinite _
  have hhi : 0 < hi :=
    hlo.trans_le ((hbounds (fun _ => 0)).1.trans (hbounds (fun _ => 0)).2)
  have hfieldPos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hdegreeFactor : 0 ≤ 1 - (d : ℝ) / Fintype.card F := by
    rw [sub_nonneg, div_le_one hfieldPos]
    exact_mod_cast hdF
  have hratioNonneg : 0 ≤ (lo : ℝ) / hi := by positivity
  have hfactor :
      0 ≤ ((lo : ℝ) / (hi : ℝ)) * (1 - (d : ℝ) / Fintype.card F) :=
    mul_nonneg hratioNonneg hdegreeFactor
  let bad (p : polySpace F m d) (σ : PointChoice R) : Prop :=
    PCP.RobustLTC.relativeDistance
        (randomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
      (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
        (1 - (d : ℝ) / Fintype.card F) *
        PCP.RobustLTC.distanceToCode (truncCodewords d R) w
  let tail : ℝ := Real.exp (-((1 / 10 : ℝ) *
    (((lo : ℝ) / (hi : ℝ)) *
      (1 - (d : ℝ) / Fintype.card F) *
      PCP.RobustLTC.distanceToCode (truncCodewords d R) w) *
    (Fintype.card (Fin m → F) : ℝ)))
  have hsingle (p : polySpace F m d) : Probability.eventProb (bad p) ≤ tail := by
    have hp : p.1.totalDegree ≤ d := mem_polySpace.mp p.2
    have hcodeDist :
        PCP.RobustLTC.distanceToCode (truncCodewords d R) w ≤
          PCP.RobustLTC.relativeDistance w (truncEncode d R p.1) := by
      apply PCP.RobustLTC.distanceToCode_le
      exact ⟨p.1, hp, rfl⟩
    calc
      Probability.eventProb (bad p) ≤
          Probability.eventProb (fun σ : PointChoice R =>
            PCP.RobustLTC.relativeDistance
                (randomFn R w σ) (fun r => MvPolynomial.eval r p.1) <
              (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
                (1 - (d : ℝ) / Fintype.card F) *
                PCP.RobustLTC.relativeDistance w (truncEncode d R p.1)) := by
        apply Probability.eventProb_mono
        intro σ hσ
        apply hσ.trans_le
        have hscaled := mul_le_mul_of_nonneg_left hcodeDist hfactor
        nlinarith
      _ ≤ Real.exp (-((1 / 10 : ℝ) *
            (((lo : ℝ) / (hi : ℝ)) *
              (1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.relativeDistance w (truncEncode d R p.1)) *
            (Fintype.card (Fin m → F) : ℝ))) :=
        randomFn_relativeDistance_lowerTail_of_lineDistance_of_card_bounds
          hlo hbounds hn hdF w p.1 hp
      _ ≤ tail := by
        dsimp [tail]
        apply Real.exp_le_exp.mpr
        have hcardNonneg : (0 : ℝ) ≤ Fintype.card (Fin m → F) := Nat.cast_nonneg _
        have hfactorScaled := mul_le_mul_of_nonneg_left hcodeDist hfactor
        have hscaled := mul_le_mul_of_nonneg_right hfactorScaled hcardNonneg
        nlinarith
  change Probability.eventProb (fun σ : PointChoice R =>
      ∃ p : polySpace F m d, bad p σ) ≤
        (Fintype.card F : ℝ) ^ Nat.choose (m + d) d * tail
  calc
    Probability.eventProb (fun σ : PointChoice R => ∃ p : polySpace F m d, bad p σ) ≤
        ∑ p : polySpace F m d, Probability.eventProb (bad p) :=
      Probability.eventProb_exists_le_sum bad
    _ ≤ ∑ _p : polySpace F m d, tail := by
      apply Finset.sum_le_sum
      intro p _
      exact hsingle p
    _ = (Nat.card (polySpace F m d) : ℝ) * tail := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    _ = (Fintype.card F : ℝ) ^ Nat.choose (m + d) d * tail := by
      rw [card_polySpace, Nat.cast_pow]

end CompatiblePair

/-! ### The second stage: the compiled Friedl--Sudan/ALMSS low-degree analysis -/

/-- **`D_ℓ(f)`**: "the fractional disagreement of `f` restricted to `ℓ` with
the best univariate polynomial", the best degree-`≤ d` polynomial being recorded by its `d + 1`
coefficients. -/
def lineDisagree (d : ℕ) (f : (Fin m → F) → F) (ℓ : Line F m) : ℝ :=
  (Finset.univ : Finset (Sym F (d + 1))).inf' ⟨fun _ => 0, Finset.mem_univ _⟩
    fun a => Probability.eventProb fun t : F => symEval a t ≠ f (ℓ.eval t)

/-- The point-vs-line disagreement of a received line symbol is at
least the best degree-`d` disagreement on that sampled line.  The outer
point-first distribution is converted to the uniform `(line, parameter)`
distribution by `avg_avgOn_markedAt_eq_avg_prod`. -/
theorem avg_lineDisagree_le_pointLineDisagreement
    {R : Fin n → Line F m} {c : ℕ} (hcov : UniformCover R c) (hc : 0 < c)
    (w : Fin n → Sym F (d + 1)) (f : (Fin m → F) → F) :
    Probability.avg (fun i : Fin n => lineDisagree d f (R i)) ≤
      Probability.avg (fun r : Fin m → F =>
        Probability.avgOn (markedAt R r) fun jt =>
          if pointValue w jt ≠ f r then (1 : ℝ) else 0) := by
  classical
  have hmarked : (markedAt R (fun _ => 0)).Nonempty := by
    rw [← Finset.card_pos, hcov]
    exact hc
  letI : Nonempty (Fin n) := ⟨hmarked.choose.1⟩
  let sampledDisagreement : Fin n × F → ℝ := fun jt =>
    if pointValue w jt ≠ f ((R jt.1).eval jt.2) then (1 : ℝ) else 0
  calc
    Probability.avg (fun i : Fin n => lineDisagree d f (R i)) ≤
        Probability.avg sampledDisagreement := by
      rw [Probability.avg_prod_eq_avg_avg
        (fun i : Fin n => fun t : F => sampledDisagreement (i, t))]
      apply Probability.avg_le_avg
      intro i
      unfold lineDisagree
      have hbest := Finset.inf'_le
        (s := (Finset.univ : Finset (Sym F (d + 1))))
        (f := fun a => Probability.eventProb fun t : F =>
          symEval a t ≠ f ((R i).eval t))
        (Finset.mem_univ (w i))
      calc
        _ ≤ Probability.eventProb (fun t : F =>
            symEval (w i) t ≠ f ((R i).eval t)) := hbest
        _ = Probability.eventProb (fun t : F =>
            pointValue w (i, t) ≠ f ((R i).eval t)) := by
          apply congrArg Probability.eventProb
          funext t
          rfl
        _ = Probability.avg (fun t : F => sampledDisagreement (i, t)) := by
          unfold Probability.eventProb Probability.avg
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : pointValue w (i, t) ≠ f ((R i).eval t) <;>
            simp [sampledDisagreement, ht]
    _ = Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            if pointValue w jt ≠ f r then (1 : ℝ) else 0) := by
      rw [← avg_avgOn_markedAt_eq_avg_prod hcov hc sampledDisagreement]
      apply congrArg Probability.avg
      funext r
      have hcardNe : (markedAt R r).card ≠ 0 := by
        rw [hcov r]
        omega
      simp only [Probability.avgOn, hcardNe, ↓reduceDIte]
      apply congrArg (fun z : ℝ => z / (markedAt R r).card)
      apply Finset.sum_congr rfl
      intro jt hjt
      change (if pointValue w jt ≠ f ((R jt.1).eval jt.2) then (1 : ℝ) else 0) =
        if pointValue w jt ≠ f r then (1 : ℝ) else 0
      rw [show (R jt.1).eval jt.2 = r from mem_markedAt.mp hjt]

namespace CompatiblePair

/-- For GS's independently sampled point function, the tester's rejection
probability dominates the expected sampled average of `D_ℓ(f)`.  This is the
point-vs-line rejection comparison in Lemma 3.1. -/
theorem avg_sampledLineDisagree_le_truncTester_rejProb
    {R : Fin n → Line F m} {c : ℕ} (hcov : UniformCover R c) (hc : 0 < c)
    (w : Fin n → Sym F (d + 1)) :
    Probability.avg (fun σ : PointChoice R =>
        Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i))) ≤
      (truncTester d R).rejProb w := by
  rw [truncTester_rejProb_eq_avg_pointChoice hcov hc]
  apply Probability.avg_le_avg
  intro σ
  exact avg_lineDisagree_le_pointLineDisagreement hcov hc w (randomFn R w σ)

/-- **The almost-uniform point-vs-line rejection comparison in GS Lemma 3.1**
(footnote 5): two density-ratio factors transport the
compatible-pair tester to uniform points, and one further factor transports
the uniform sampled-line average to uniform points. -/
theorem cube_mul_avg_sampledLineDisagree_le_truncTester_rejProb_of_card_bounds
    {R : Fin n → Line F m} {lo hi : ℕ} (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (w : Fin n → Sym F (d + 1)) :
    ((lo : ℝ) / (hi : ℝ)) ^ 3 *
        Probability.avg (fun σ : PointChoice R =>
          Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i))) ≤
      (truncTester d R).rejProb w := by
  classical
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    exact hlo.trans_le (hbounds r).1
  letI (r : Fin m → F) : Nonempty ↥(markedAt R r) := hfiberNonempty r
  have hmarked : (markedAt R (fun _ => 0)).Nonempty := by
    rw [← Finset.card_pos]
    exact hlo.trans_le (hbounds (fun _ => 0)).1
  letI : Nonempty (Fin n) := ⟨hmarked.choose.1⟩
  have hhi : 0 < hi :=
    hlo.trans_le ((hbounds (fun _ => 0)).1.trans (hbounds (fun _ => 0)).2)
  have hratioNonneg : 0 ≤ (lo : ℝ) / hi := by positivity
  let Incidence : (Fin m → F) → Type _ :=
    fun r => {jt : Fin n × F // jt ∈ markedAt R r}
  let incidenceByEntry : (Σ r : Fin m → F, Incidence r) ≃ Fin n × F :=
  {
    toFun z := z.2.1
    invFun jt := ⟨(R jt.1).eval jt.2, ⟨jt, mem_markedAt.mpr rfl⟩⟩
    left_inv z := by
      rcases z with ⟨r, ⟨jt, hjt⟩⟩
      simp only [mem_markedAt] at hjt
      subst r
      rfl
    right_inv jt := rfl
  }
  have hincCard (r : Fin m → F) :
      Fintype.card (Incidence r) = (markedAt R r).card := Fintype.card_coe _
  have hincBounds (r : Fin m → F) :
      lo ≤ Fintype.card (Incidence r) ∧ Fintype.card (Incidence r) ≤ hi := by
    rw [hincCard r]
    exact hbounds r
  have havgOn (r : Fin m → F) (g : Fin n × F → ℝ) :
      Probability.avg (fun a : Incidence r => g a.1) = Probability.avgOn (markedAt R r) g := by
    have hcardNe : (markedAt R r).card ≠ 0 :=
      Nat.ne_of_gt (hlo.trans_le (hbounds r).1)
    rw [Probability.avgOn, dite_eq_right hcardNe]
    unfold Probability.avg
    rw [hincCard r]
    congr 1
    change (∑ a : ↥(markedAt R r), g a.1) = (markedAt R r).sum g
    simpa only [Finset.attach_eq_univ] using
      (Finset.sum_attach (markedAt R r) g)
  let sampledDisagreement (σ : PointChoice R) : Fin n × F → ℝ := fun jt =>
    if pointValue w jt ≠ randomFn R w σ ((R jt.1).eval jt.2) then (1 : ℝ) else 0
  have hlineBase (σ : PointChoice R) :
      Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i)) ≤
        Probability.avg (sampledDisagreement σ) := by
    rw [Probability.avg_prod_eq_avg_avg
      (fun i : Fin n => fun t : F => sampledDisagreement σ (i, t))]
    apply Probability.avg_le_avg
    intro i
    unfold lineDisagree
    have hbest := Finset.inf'_le
      (s := (Finset.univ : Finset (Sym F (d + 1))))
      (f := fun a => Probability.eventProb fun t : F =>
        symEval a t ≠ randomFn R w σ ((R i).eval t))
      (Finset.mem_univ (w i))
    calc
      _ ≤ Probability.eventProb (fun t : F =>
          symEval (w i) t ≠ randomFn R w σ ((R i).eval t)) := hbest
      _ = Probability.eventProb (fun t : F =>
          pointValue w (i, t) ≠ randomFn R w σ ((R i).eval t)) := by
        apply congrArg Probability.eventProb
        funext t
        rfl
      _ = Probability.avg (fun t : F => sampledDisagreement σ (i, t)) := by
        unfold Probability.eventProb Probability.avg
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : pointValue w (i, t) ≠ randomFn R w σ ((R i).eval t) <;>
          simp [sampledDisagreement, ht]
  have hpointLine (σ : PointChoice R) :
      ((lo : ℝ) / (hi : ℝ)) *
          Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i)) ≤
        Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0) := by
    have hsigma :
        Probability.avg (fun z : Σ r : Fin m → F, Incidence r =>
            if pointValue w z.2.1 ≠ randomFn R w σ z.1 then (1 : ℝ) else 0) =
          Probability.avg (sampledDisagreement σ) := by
      calc
        Probability.avg (fun z : Σ r : Fin m → F, Incidence r =>
            if pointValue w z.2.1 ≠ randomFn R w σ z.1 then (1 : ℝ) else 0) =
            Probability.avg (fun z : Σ r : Fin m → F, Incidence r =>
              sampledDisagreement σ (incidenceByEntry z)) := by
          apply congrArg Probability.avg
          funext z
          change (if pointValue w z.2.1 ≠ randomFn R w σ z.1 then (1 : ℝ) else 0) =
            if pointValue w z.2.1 ≠
              randomFn R w σ ((R z.2.1.1).eval z.2.1.2) then (1 : ℝ) else 0
          rw [mem_markedAt.mp z.2.2]
        _ = Probability.avg (sampledDisagreement σ) :=
          Probability.avg_equiv incidenceByEntry (sampledDisagreement σ)
    have htransport := mul_avg_sigma_le_avg_avg_of_card_bounds
      (α := Fin m → F) (β := Incidence) lo hi hlo hincBounds
      (fun r a =>
        if pointValue w a.1 ≠ randomFn R w σ r then (1 : ℝ) else 0)
      (by intro r a; split <;> norm_num)
    calc
      ((lo : ℝ) / (hi : ℝ)) *
            Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i)) ≤
          ((lo : ℝ) / (hi : ℝ)) * Probability.avg (sampledDisagreement σ) :=
        mul_le_mul_of_nonneg_left (hlineBase σ) hratioNonneg
      _ = ((lo : ℝ) / (hi : ℝ)) *
          Probability.avg (fun z : Σ r : Fin m → F, Incidence r =>
            if pointValue w z.2.1 ≠ randomFn R w σ z.1 then (1 : ℝ) else 0) := by
        rw [hsigma]
      _ ≤ Probability.avg (fun r : Fin m → F =>
          Probability.avg (fun a : Incidence r =>
            if pointValue w a.1 ≠ randomFn R w σ r then (1 : ℝ) else 0)) :=
        htransport
      _ = Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0) := by
        apply congrArg Probability.avg
        funext r
        exact havgOn r (fun jt =>
          if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)
  let mismatch (r : Fin m → F) (τ σ : PointChoice R) : ℝ :=
    if pointValue w (τ r).1 ≠ randomFn R w σ r then (1 : ℝ) else 0
  have hpair (r : Fin m → F) :
      Probability.avgOn (markedAt R r) (fun jt =>
          Probability.avgOn (markedAt R r) fun jt' =>
            if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
        Probability.avg (fun τ : PointChoice R =>
          Probability.avg fun σ : PointChoice R => mismatch r τ σ) := by
    rw [← avg_pointChoice_eval hfiberNonempty r]
    apply congrArg Probability.avg
    funext τ
    rw [← avg_pointChoice_eval hfiberNonempty r]
    rfl
  have hpointPair :
      Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
        Probability.avg (fun σ : PointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            Probability.avgOn (markedAt R r) fun jt =>
              if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)) := by
    calc
      Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) =
          Probability.avg (fun r : Fin m → F =>
            Probability.avg fun τ : PointChoice R =>
              Probability.avg fun σ : PointChoice R => mismatch r τ σ) := by
        apply congrArg Probability.avg
        funext r
        exact hpair r
      _ = Probability.avg (fun r : Fin m → F =>
          Probability.avg fun σ : PointChoice R =>
            Probability.avg fun τ : PointChoice R => mismatch r τ σ) := by
        apply congrArg Probability.avg
        funext r
        exact Probability.avg_avg_comm (fun τ σ => mismatch r τ σ)
      _ = Probability.avg (fun σ : PointChoice R =>
          Probability.avg fun r : Fin m → F =>
            Probability.avg fun τ : PointChoice R => mismatch r τ σ) :=
        Probability.avg_avg_comm _
      _ = Probability.avg (fun σ : PointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            Probability.avgOn (markedAt R r) fun jt =>
              if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)) := by
        apply congrArg Probability.avg
        funext σ
        apply congrArg Probability.avg
        funext r
        exact avg_pointChoice_eval hfiberNonempty r (fun jt =>
          if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)
  have havgLine :
      ((lo : ℝ) / (hi : ℝ)) *
          Probability.avg (fun σ : PointChoice R =>
            Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i))) ≤
        Probability.avg (fun σ : PointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            Probability.avgOn (markedAt R r) fun jt =>
              if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)) := by
    rw [← Probability.avg_mul_left]
    exact Probability.avg_le_avg hpointLine
  have hscaled := mul_le_mul_of_nonneg_left havgLine
    (sq_nonneg ((lo : ℝ) / (hi : ℝ)))
  calc
    ((lo : ℝ) / (hi : ℝ)) ^ 3 *
          Probability.avg (fun σ : PointChoice R =>
            Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i))) =
        ((lo : ℝ) / (hi : ℝ)) ^ 2 *
          (((lo : ℝ) / (hi : ℝ)) *
            Probability.avg (fun σ : PointChoice R =>
              Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i)))) := by
      ring
    _ ≤ ((lo : ℝ) / (hi : ℝ)) ^ 2 *
        Probability.avg (fun σ : PointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            Probability.avgOn (markedAt R r) fun jt =>
              if pointValue w jt ≠ randomFn R w σ r then (1 : ℝ) else 0)) := hscaled
    _ = ((lo : ℝ) / (hi : ℝ)) ^ 2 *
        Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) := by
      rw [hpointPair]
    _ ≤ (truncTester d R).rejProb w :=
      sq_mul_avg_pointMismatch_le_truncTester_rejProb_of_card_bounds
        hlo hbounds w

end CompatiblePair

theorem lineDisagree_nonneg (f : (Fin m → F) → F) (ℓ : Line F m) :
    0 ≤ lineDisagree d f ℓ := by
  unfold lineDisagree
  apply Finset.le_inf'
  intro a _
  exact Probability.eventProb_nonneg _

theorem lineDisagree_le_one (f : (Fin m → F) → F) (ℓ : Line F m) :
    lineDisagree d f ℓ ≤ 1 := by
  unfold lineDisagree
  exact (Finset.inf'_le
    (s := (Finset.univ : Finset (Sym F (d + 1))))
    (f := fun a => Probability.eventProb fun t : F => symEval a t ≠ f (ℓ.eval t))
    (Finset.mem_univ (fun _ => 0))).trans (Probability.eventProb_le_one _)

/-- The fixed-function lower-tail estimate in GS Lemma 3.1's second stage.
The exponent retains the full-line mean, which the
paper's informal `exp(-|R_m|)` suppresses. -/
theorem randomLines_lineDisagree_sum_lowerTail_le
    (f : (Fin m → F) → F) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ∑ i : Fin n, lineDisagree d f (R i) <
          (1 / 2 : ℝ) * (n : ℝ) *
            Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ)) ≤
      Real.exp (-((1 / 10 : ℝ) *
        Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) * (n : ℝ))) := by
  have htail := Probability.Chernoff.eventProb_sum_lt_half_sum_avg_le
    (fun _i : Fin n => fun ℓ : Line F m => lineDisagree d f ℓ)
    (fun _i ℓ => ⟨lineDisagree_nonneg f ℓ, lineDisagree_le_one f ℓ⟩)
  convert htail using 1 <;>
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

/-- Friedl--Sudan's average best-line failure is exactly the `lineDisagree`
average used by Goldreich--Sudan.  The two definitions minimize over the same
degree-`≤ d` polynomials: `lineDisagree` records their first `d+1`
coefficients, while `bestLineOracle` chooses an agreement maximizer. -/
theorem avg_lineDisagree_eq_bestLineFailRate (f : (Fin m → F) → F) :
    Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) =
      PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) := by
  have line_eq (ℓ : Line F m) :
      lineDisagree d f ℓ =
        Probability.eventProb fun t : F =>
          (PCP.ALMSS.bestLineOracle f d (ℓ.base, ℓ.dir)).eval t ≠ f (ℓ.eval t) := by
    unfold lineDisagree
    let p := PCP.ALMSS.bestLineOracle f d (ℓ.base, ℓ.dir)
    let a : Sym F (d + 1) := fun i => p.coeff i
    have hp : p.natDegree ≤ d :=
      PCP.ALMSS.bestLineOracle_degreeLE f d (ℓ.base, ℓ.dir)
    have hsym : symPoly a = p := by
      ext i
      by_cases hi : i ≤ d
      · let j : Fin (d + 1) := ⟨i, by omega⟩
        have hcoeff := symPoly_coeff a j
        simpa [a, j] using hcoeff
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (symPoly_natDegree_le a) (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega))]
    apply le_antisymm
    · have hle := Finset.inf'_le
        (s := (Finset.univ : Finset (Sym F (d + 1))))
        (f := fun b => Probability.eventProb fun t : F => symEval b t ≠ f (ℓ.eval t))
        (Finset.mem_univ a)
      have hevent :
          (fun t : F => symEval a t ≠ f (ℓ.eval t)) =
            fun t : F => p.eval t ≠ f (ℓ.eval t) := by
        funext t
        rw [← symPoly_eval, hsym]
      simpa [p, hevent] using hle
    · refine Finset.le_inf' _ _ ?_
      intro b _
      have hbest := PCP.ALMSS.perLine_bestLineOracle_fail_le f d
        (fun _ => symPoly b) (fun _ => symPoly_natDegree_le b) (ℓ.base, ℓ.dir)
      simpa [Line.eval_eq_lineMap, symPoly_eval] using hbest
  rw [PCP.ALMSS.lineFailRate, Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) =
        Probability.avg (fun ℓ : Line F m =>
          Probability.eventProb fun t : F =>
            (PCP.ALMSS.bestLineOracle f d (ℓ.base, ℓ.dir)).eval t ≠
              f (ℓ.eval t)) := by
      apply congrArg Probability.avg
      funext ℓ
      exact line_eq ℓ
    _ = Probability.avg (fun l : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb fun t : F =>
            (PCP.ALMSS.bestLineOracle f d l).eval t ≠
              f (PCP.ALMSS.lineMap l.1 l.2 t)) := by
      let g := fun l : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb fun t : F =>
          (PCP.ALMSS.bestLineOracle f d l).eval t ≠
            f (PCP.ALMSS.lineMap l.1 l.2 t)
      change Probability.avg (fun ℓ : Line F m => g (Line.equivProd ℓ)) = Probability.avg g
      exact Probability.avg_equiv (Line.equivProd (F := F) (m := m)) g
    _ = _ := rfl

/-- **Friedl--Sudan `main lemma eq`, equation (1).**

On the pairwise-independent ruled surface, the probability that the average
best-line failure of its rows reaches `1/8 - ε/2` is at most
`(4 / (ε²|F|)) δ_f(1-δ_f)`. -/
theorem friedlSudan_firstEquation (f : (Fin m → F) → F) (ε : ℝ)
    (hε : 0 < ε)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 8 - ε) :
    Probability.eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        1 / 8 - ε / 2 ≤ Probability.avg (fun i : F =>
          Probability.eventProb fun t : F =>
            (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval t ≠
              f (PCP.ALMSS.lineMap (friedlSudanRowChart q i).1
                (friedlSudanRowChart q i).2 t))) ≤
      (4 / (ε ^ 2 * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
  let δ := PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)
  let g : ((Fin m → F) × (Fin m → F)) → ℝ := fun line =>
    Probability.eventProb fun t : F =>
      (PCP.ALMSS.bestLineOracle f d line).eval t ≠
        f (PCP.ALMSS.lineMap line.1 line.2 t)
  have hmean : Probability.avg g = δ := by
    dsimp [g, δ]
    rw [PCP.ALMSS.lineFailRate, Probability.eventProb_prod_eq_avg_right]
  have hcentered := friedlSudan_rowAverage_tail g δ (ε / 2)
    (fun line => ⟨Probability.eventProb_nonneg _, Probability.eventProb_le_one _⟩)
    hmean (by positivity)
  calc
    Probability.eventProb (fun q :
        ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
          1 / 8 - ε / 2 ≤ Probability.avg (fun i : F =>
            Probability.eventProb fun t : F =>
              (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval t ≠
                f (PCP.ALMSS.lineMap (friedlSudanRowChart q i).1
                  (friedlSudanRowChart q i).2 t))) ≤
        Probability.eventProb (fun q :
          ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
            δ + ε / 2 ≤ Probability.avg (fun i : F => g (friedlSudanRowChart q i))) := by
              apply Probability.eventProb_mono
              intro q hq
              dsimp [δ] at hδ ⊢
              dsimp [g]
              linarith
    _ ≤ δ * (1 - δ) / ((Fintype.card F : ℝ) * (ε / 2) ^ 2) := hcentered
    _ = (4 / (ε ^ 2 * Fintype.card F)) * δ * (1 - δ) := by
      have hcard : (0 : ℝ) < Fintype.card F := by positivity
      field_simp [ne_of_gt hε, ne_of_gt hcard]
      ring
    _ = _ := rfl

/-- **Friedl--Sudan `main lemma eq`, equation (2).**

The column-average failure has the same tail as the row average, by swapping
the two directions of the ruled surface. -/
theorem friedlSudan_secondEquation (f : (Fin m → F) → F) (ε : ℝ)
    (hε : 0 < ε)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 8 - ε) :
    Probability.eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        1 / 8 - ε / 2 ≤ Probability.avg (fun j : F =>
          Probability.eventProb fun t : F =>
            (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval t ≠
              f (PCP.ALMSS.lineMap (friedlSudanColumnChart q j).1
                (friedlSudanColumnChart q j).2 t))) ≤
      (4 / (ε ^ 2 * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
  let δ := PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)
  let g : ((Fin m → F) × (Fin m → F)) → ℝ := fun line =>
    Probability.eventProb fun t : F =>
      (PCP.ALMSS.bestLineOracle f d line).eval t ≠
        f (PCP.ALMSS.lineMap line.1 line.2 t)
  have hmean : Probability.avg g = δ := by
    dsimp [g, δ]
    rw [PCP.ALMSS.lineFailRate, Probability.eventProb_prod_eq_avg_right]
  have hcentered := friedlSudan_columnAverage_tail g δ (ε / 2)
    (fun line => ⟨Probability.eventProb_nonneg _, Probability.eventProb_le_one _⟩)
    hmean (by positivity)
  calc
    Probability.eventProb (fun q :
        ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
          1 / 8 - ε / 2 ≤ Probability.avg (fun j : F =>
            Probability.eventProb fun t : F =>
              (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval t ≠
                f (PCP.ALMSS.lineMap (friedlSudanColumnChart q j).1
                  (friedlSudanColumnChart q j).2 t))) ≤
        Probability.eventProb (fun q :
          ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
            δ + ε / 2 ≤ Probability.avg (fun j : F => g (friedlSudanColumnChart q j))) := by
              apply Probability.eventProb_mono
              intro q hq
              dsimp [δ] at hδ ⊢
              dsimp [g]
              linarith
    _ ≤ δ * (1 - δ) / ((Fintype.card F : ℝ) * (ε / 2) ^ 2) := hcentered
    _ = (4 / (ε ^ 2 * Fintype.card F)) * δ * (1 - δ) := by
      have hcard : (0 : ℝ) < Fintype.card F := by positivity
      field_simp [ne_of_gt hε, ne_of_gt hcard]
      ring
    _ = _ := rfl

/-- **Friedl--Sudan `main lemma eq`, equation (3).**

The fraction of rows whose best line polynomial already fails at its chosen
basepoint has the same pairwise-independent tail. -/
theorem friedlSudan_thirdEquation (f : (Fin m → F) → F) (ε : ℝ)
    (hε : 0 < ε)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 8 - ε) :
    Probability.eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        1 / 8 - ε / 2 ≤ Probability.avg (fun i : F =>
          if (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval 0 ≠
              f (friedlSudanRowChart q i).1 then (1 : ℝ) else 0)) ≤
      (4 / (ε ^ 2 * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
  classical
  let δ := PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)
  let g : ((Fin m → F) × (Fin m → F)) → ℝ := fun line =>
    if (PCP.ALMSS.bestLineOracle f d line).eval 0 ≠ f line.1 then 1 else 0
  have hmean : Probability.avg g = δ := by
    dsimp [g, δ]
    rw [← PCP.ALMSS.basepointFailRate_eq_lineFailRate]
    unfold PCP.ALMSS.basepointFailRate Probability.eventProb PCP.ALMSS.bestLinePoly
    apply Probability.avg_eq_of_const
    intro line
    simp
  have hcentered := friedlSudan_rowAverage_tail g δ (ε / 2)
    (fun line => by
      dsimp [g]
      split <;> norm_num)
    hmean (by positivity)
  calc
    Probability.eventProb (fun q :
        ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
          1 / 8 - ε / 2 ≤ Probability.avg (fun i : F =>
            if (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval 0 ≠
                f (friedlSudanRowChart q i).1 then (1 : ℝ) else 0)) ≤
        Probability.eventProb (fun q :
          ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
            δ + ε / 2 ≤ Probability.avg (fun i : F => g (friedlSudanRowChart q i))) := by
              apply Probability.eventProb_mono
              intro q hq
              dsimp [δ] at hδ ⊢
              dsimp [g]
              linarith
    _ ≤ δ * (1 - δ) / ((Fintype.card F : ℝ) * (ε / 2) ^ 2) := hcentered
    _ = (4 / (ε ^ 2 * Fintype.card F)) * δ * (1 - δ) := by
      have hcard : (0 : ℝ) < Fintype.card F := by positivity
      field_simp [ne_of_gt hε, ne_of_gt hcard]
      ring
    _ = _ := rfl

/-- **Friedl--Sudan `main lemma eq`, equation (4).**

The basepoint-failure concentration for columns is the direction-swapped form
of equation (3). -/
theorem friedlSudan_fourthEquation (f : (Fin m → F) → F) (ε : ℝ)
    (hε : 0 < ε)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 8 - ε) :
    Probability.eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
        1 / 8 - ε / 2 ≤ Probability.avg (fun j : F =>
          if (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval 0 ≠
              f (friedlSudanColumnChart q j).1 then (1 : ℝ) else 0)) ≤
      (4 / (ε ^ 2 * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
  classical
  let δ := PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)
  let g : ((Fin m → F) × (Fin m → F)) → ℝ := fun line =>
    if (PCP.ALMSS.bestLineOracle f d line).eval 0 ≠ f line.1 then 1 else 0
  have hmean : Probability.avg g = δ := by
    dsimp [g, δ]
    rw [← PCP.ALMSS.basepointFailRate_eq_lineFailRate]
    unfold PCP.ALMSS.basepointFailRate Probability.eventProb PCP.ALMSS.bestLinePoly
    apply Probability.avg_eq_of_const
    intro line
    simp
  have hcentered := friedlSudan_columnAverage_tail g δ (ε / 2)
    (fun line => by
      dsimp [g]
      split <;> norm_num)
    hmean (by positivity)
  calc
    Probability.eventProb (fun q :
        ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
          1 / 8 - ε / 2 ≤ Probability.avg (fun j : F =>
            if (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval 0 ≠
                f (friedlSudanColumnChart q j).1 then (1 : ℝ) else 0)) ≤
        Probability.eventProb (fun q :
          ((Fin m → F) × (Fin m → F)) × ((Fin m → F) × (Fin m → F)) =>
            δ + ε / 2 ≤ Probability.avg (fun j : F => g (friedlSudanColumnChart q j))) := by
              apply Probability.eventProb_mono
              intro q hq
              dsimp [δ] at hδ ⊢
              dsimp [g]
              linarith
    _ ≤ δ * (1 - δ) / ((Fintype.card F : ℝ) * (ε / 2) ^ 2) := hcentered
    _ = (4 / (ε ^ 2 * Fintype.card F)) * δ * (1 - δ) := by
      have hcard : (0 : ℝ) < Fintype.card F := by positivity
      field_simp [ne_of_gt hε, ne_of_gt hcard]
      ring
    _ = _ := rfl

/-- **Friedl--Sudan `main lemma eq`, deterministic good-surface step.**

If all four concentration events hold on one ruled surface, the best
polynomials on its two boundary lines take the same value at the common
origin.  This is Friedl--Sudan's bivariate strengthening followed by a best-fit overlap/root-count
argument that the paper leaves implicit. -/
theorem friedlSudan_goodSurface_originAgreement
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (q : ((Fin m → F) × (Fin m → F)) ×
      ((Fin m → F) × (Fin m → F)))
    (hrowLine : Probability.avg (fun i : F =>
      Probability.eventProb fun t : F =>
        (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval t ≠
          f (PCP.ALMSS.lineMap (friedlSudanRowChart q i).1
            (friedlSudanRowChart q i).2 t)) < 3 / 32)
    (hcolumnLine : Probability.avg (fun j : F =>
      Probability.eventProb fun t : F =>
        (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval t ≠
          f (PCP.ALMSS.lineMap (friedlSudanColumnChart q j).1
            (friedlSudanColumnChart q j).2 t)) < 3 / 32)
    (hrowBase : Probability.avg (fun i : F =>
      if (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval 0 ≠
          f (friedlSudanRowChart q i).1 then (1 : ℝ) else 0) < 3 / 32)
    (hcolumnBase : Probability.avg (fun j : F =>
      if (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval 0 ≠
          f (friedlSudanColumnChart q j).1 then (1 : ℝ) else 0) < 3 / 32) :
    (PCP.ALMSS.bestLineOracle f d q.1).eval 0 =
      (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2.1)).eval 0 := by
  classical
  let row : F → Polynomial F := fun i =>
    PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)
  let column : F → Polynomial F := fun j =>
    PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)
  have hsurface (i j : F) :
      PCP.ALMSS.lineMap (friedlSudanRowChart q i).1
          (friedlSudanRowChart q i).2 j =
        PCP.ALMSS.lineMap (friedlSudanColumnChart q j).1
          (friedlSudanColumnChart q j).2 i := by
    funext k
    simp [friedlSudanRowChart, friedlSudanColumnChart, PCP.ALMSS.lineMap]
    ring
  have hdis : Probability.eventProb (fun p : F × F =>
      (row p.1).eval p.2 ≠ (column p.2).eval p.1) < 3 / 16 := by
    let rowFailure := fun p : F × F =>
      (row p.1).eval p.2 ≠
        f (PCP.ALMSS.lineMap (friedlSudanRowChart q p.1).1
          (friedlSudanRowChart q p.1).2 p.2)
    let columnFailure := fun p : F × F =>
      (column p.2).eval p.1 ≠
        f (PCP.ALMSS.lineMap (friedlSudanColumnChart q p.2).1
          (friedlSudanColumnChart q p.2).2 p.1)
    have hcover : ∀ p : F × F,
        (row p.1).eval p.2 ≠ (column p.2).eval p.1 →
          rowFailure p ∨ columnFailure p := by
      intro p hp
      by_cases hr : rowFailure p
      · exact Or.inl hr
      · right
        intro hc
        apply hp
        rw [not_not.mp hr, hc, hsurface p.1 p.2]
    have hmono := Probability.eventProb_mono hcover
    have hor := Probability.eventProb_or_le rowFailure columnFailure
    have hrowGrid : Probability.eventProb rowFailure < 3 / 32 := by
      rw [Probability.eventProb_prod_eq_avg_right]
      exact hrowLine
    have hcolumnGrid : Probability.eventProb columnFailure < 3 / 32 := by
      rw [Probability.eventProb_prod_eq_avg_left]
      exact hcolumnLine
    linarith
  have hrowDegree : ∀ i, (row i).natDegree ≤ d := by
    intro i
    exact PCP.ALMSS.bestLineOracle_degreeLE f d _
  have hcolumnDegree : ∀ j, (column j).natDegree ≤ d := by
    intro j
    exact PCP.ALMSS.bestLineOracle_degreeLE f d _
  obtain ⟨Q, hQ₀, hQ₁, hbadRow, hbadColumn⟩ :=
    friedlSudan_mainBivariateStrengthening d hd row column
      hrowDegree hcolumnDegree hdis
  let candidateColumn : Polynomial F := PCP.BSVW03.sliceFst Q 0
  let candidateRow : Polynomial F := PCP.BSVW03.sliceSnd Q 0
  have hcolumnZero : friedlSudanColumnChart q 0 = q.1 := by
    ext k <;> simp [friedlSudanColumnChart]
  have hrowZero : friedlSudanRowChart q 0 = (q.1.1, q.2.1) := by
    ext k <;> simp [friedlSudanRowChart]
  have hcolumnBoundary (i : F) :
      (friedlSudanRowChart q i).1 =
        PCP.ALMSS.lineMap (friedlSudanColumnChart q 0).1
          (friedlSudanColumnChart q 0).2 i := by
    funext k
    simp [friedlSudanRowChart, friedlSudanColumnChart, PCP.ALMSS.lineMap]
  have hrowBoundary (j : F) :
      (friedlSudanColumnChart q j).1 =
        PCP.ALMSS.lineMap (friedlSudanRowChart q 0).1
          (friedlSudanRowChart q 0).2 j := by
    funext k
    simp [friedlSudanRowChart, friedlSudanColumnChart, PCP.ALMSS.lineMap]
  have hcandidateColumnFail :
      Probability.eventProb (fun i : F =>
        candidateColumn.eval i ≠
          f (PCP.ALMSS.lineMap (friedlSudanColumnChart q 0).1
            (friedlSudanColumnChart q 0).2 i)) < 11 / 32 := by
    let badRow := fun i : F => ¬ ∀ j : F,
      (row i).eval j = MvPolynomial.eval ![i, j] Q
    let badBase := fun i : F =>
      (row i).eval 0 ≠ f (friedlSudanRowChart q i).1
    have hcover : ∀ i : F,
        candidateColumn.eval i ≠
            f (PCP.ALMSS.lineMap (friedlSudanColumnChart q 0).1
              (friedlSudanColumnChart q 0).2 i) →
          badRow i ∨ badBase i := by
      intro i hi
      by_cases hr : badRow i
      · exact Or.inl hr
      · right
        intro hb
        apply hi
        dsimp only [candidateColumn]
        rw [PCP.BSVW03.eval_sliceFst]
        rw [← (not_not.mp hr 0), hb, hcolumnBoundary]
    have hmono := Probability.eventProb_mono hcover
    have hor := Probability.eventProb_or_le badRow badBase
    have hbadBase : Probability.eventProb badBase < 3 / 32 := by
      unfold Probability.eventProb
      refine lt_of_eq_of_lt ?_ hrowBase
      apply Probability.avg_eq_of_const
      intro i
      by_cases hi : badBase i <;> simp [badBase, row, hi]
    linarith
  have hcandidateRowFail :
      Probability.eventProb (fun j : F =>
        candidateRow.eval j ≠
          f (PCP.ALMSS.lineMap (friedlSudanRowChart q 0).1
            (friedlSudanRowChart q 0).2 j)) < 11 / 32 := by
    let badColumn := fun j : F => ¬ ∀ i : F,
      (column j).eval i = MvPolynomial.eval ![i, j] Q
    let badBase := fun j : F =>
      (column j).eval 0 ≠ f (friedlSudanColumnChart q j).1
    have hcover : ∀ j : F,
        candidateRow.eval j ≠
            f (PCP.ALMSS.lineMap (friedlSudanRowChart q 0).1
              (friedlSudanRowChart q 0).2 j) →
          badColumn j ∨ badBase j := by
      intro j hj
      by_cases hc : badColumn j
      · exact Or.inl hc
      · right
        intro hb
        apply hj
        dsimp only [candidateRow]
        rw [PCP.BSVW03.eval_sliceSnd]
        rw [← (not_not.mp hc 0), hb, hrowBoundary]
    have hmono := Probability.eventProb_mono hcover
    have hor := Probability.eventProb_or_le badColumn badBase
    have hbadBase : Probability.eventProb badBase < 3 / 32 := by
      unfold Probability.eventProb
      refine lt_of_eq_of_lt ?_ hcolumnBase
      apply Probability.avg_eq_of_const
      intro j
      by_cases hj : badBase j <;> simp [badBase, column, hj]
    linarith
  have hbestColumn : Probability.eventProb (fun i : F =>
      (column 0).eval i ≠
        f (PCP.ALMSS.lineMap (friedlSudanColumnChart q 0).1
          (friedlSudanColumnChart q 0).2 i)) ≤
      Probability.eventProb (fun i : F =>
        candidateColumn.eval i ≠
          f (PCP.ALMSS.lineMap (friedlSudanColumnChart q 0).1
            (friedlSudanColumnChart q 0).2 i)) := by
    exact PCP.ALMSS.perLine_bestLineOracle_fail_le f d
      (fun _ => candidateColumn)
      (fun _ => (PCP.BSVW03.natDegree_sliceFst_le Q 0).trans hQ₀)
      (friedlSudanColumnChart q 0)
  have hbestRow : Probability.eventProb (fun j : F =>
      (row 0).eval j ≠
        f (PCP.ALMSS.lineMap (friedlSudanRowChart q 0).1
          (friedlSudanRowChart q 0).2 j)) ≤
      Probability.eventProb (fun j : F =>
        candidateRow.eval j ≠
          f (PCP.ALMSS.lineMap (friedlSudanRowChart q 0).1
            (friedlSudanRowChart q 0).2 j)) := by
    exact PCP.ALMSS.perLine_bestLineOracle_fail_le f d
      (fun _ => candidateRow)
      (fun _ => (PCP.BSVW03.natDegree_sliceSnd_le Q 0).trans hQ₁)
      (friedlSudanRowChart q 0)
  have hcolumnEq : column 0 = candidateColumn :=
    friedlSudan_bestFit_eq_candidate d hd
      (fun i => f (PCP.ALMSS.lineMap (friedlSudanColumnChart q 0).1
        (friedlSudanColumnChart q 0).2 i))
      (column 0) candidateColumn (hcolumnDegree 0)
      ((PCP.BSVW03.natDegree_sliceFst_le Q 0).trans hQ₀)
      hbestColumn hcandidateColumnFail
  have hrowEq : row 0 = candidateRow :=
    friedlSudan_bestFit_eq_candidate d hd
      (fun j => f (PCP.ALMSS.lineMap (friedlSudanRowChart q 0).1
        (friedlSudanRowChart q 0).2 j))
      (row 0) candidateRow (hrowDegree 0)
      ((PCP.BSVW03.natDegree_sliceSnd_le Q 0).trans hQ₁)
      hbestRow hcandidateRowFail
  have hvalues : (column 0).eval 0 = (row 0).eval 0 := by
    rw [hcolumnEq, hrowEq]
    dsimp only [candidateColumn, candidateRow]
    rw [PCP.BSVW03.eval_sliceFst, PCP.BSVW03.eval_sliceSnd]
  simpa only [column, row, hcolumnZero, hrowZero] using hvalues

/-- **Friedl--Sudan `main lemma eq`, four-event assembly.**

At `ε = 1/16`, disagreement of the two best line polynomials through the
sampled origin forces one of equations (1)--(4) to fail. -/
theorem friedlSudan_mainLemmaEq
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    Probability.eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin m → F) × (Fin m → F)) =>
      (PCP.ALMSS.bestLineOracle f d q.1).eval 0 ≠
        (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2.1)).eval 0) ≤
      4 * ((4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d))) := by
  classical
  let bad₁ := fun q :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin m → F) × (Fin m → F)) =>
    3 / 32 ≤ Probability.avg (fun i : F =>
      Probability.eventProb fun t : F =>
        (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval t ≠
          f (PCP.ALMSS.lineMap (friedlSudanRowChart q i).1
            (friedlSudanRowChart q i).2 t))
  let bad₂ := fun q :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin m → F) × (Fin m → F)) =>
    3 / 32 ≤ Probability.avg (fun j : F =>
      Probability.eventProb fun t : F =>
        (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval t ≠
          f (PCP.ALMSS.lineMap (friedlSudanColumnChart q j).1
            (friedlSudanColumnChart q j).2 t))
  let bad₃ := fun q :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin m → F) × (Fin m → F)) =>
    3 / 32 ≤ Probability.avg (fun i : F =>
      if (PCP.ALMSS.bestLineOracle f d (friedlSudanRowChart q i)).eval 0 ≠
          f (friedlSudanRowChart q i).1 then (1 : ℝ) else 0)
  let bad₄ := fun q :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin m → F) × (Fin m → F)) =>
    3 / 32 ≤ Probability.avg (fun j : F =>
      if (PCP.ALMSS.bestLineOracle f d (friedlSudanColumnChart q j)).eval 0 ≠
          f (friedlSudanColumnChart q j).1 then (1 : ℝ) else 0)
  let A := (4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) *
    PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
      (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d))
  have hδ' : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤
      1 / 8 - (1 / 16 : ℝ) := by
    norm_num at hδ ⊢
    exact hδ
  have h₁ : Probability.eventProb bad₁ ≤ A := by
    simpa only [bad₁, A, show (1 / 8 : ℝ) - (1 / 16) / 2 = 3 / 32 by norm_num]
      using friedlSudan_firstEquation (d := d) f (1 / 16) (by norm_num) hδ'
  have h₂ : Probability.eventProb bad₂ ≤ A := by
    simpa only [bad₂, A, show (1 / 8 : ℝ) - (1 / 16) / 2 = 3 / 32 by norm_num]
      using friedlSudan_secondEquation (d := d) f (1 / 16) (by norm_num) hδ'
  have h₃ : Probability.eventProb bad₃ ≤ A := by
    simpa only [bad₃, A, show (1 / 8 : ℝ) - (1 / 16) / 2 = 3 / 32 by norm_num]
      using friedlSudan_thirdEquation (d := d) f (1 / 16) (by norm_num) hδ'
  have h₄ : Probability.eventProb bad₄ ≤ A := by
    simpa only [bad₄, A, show (1 / 8 : ℝ) - (1 / 16) / 2 = 3 / 32 by norm_num]
      using friedlSudan_fourthEquation (d := d) f (1 / 16) (by norm_num) hδ'
  have hcover : ∀ q :
      ((Fin m → F) × (Fin m → F)) ×
        ((Fin m → F) × (Fin m → F)),
      (PCP.ALMSS.bestLineOracle f d q.1).eval 0 ≠
          (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2.1)).eval 0 →
        bad₁ q ∨ bad₂ q ∨ bad₃ q ∨ bad₄ q := by
    intro q hq
    by_contra hnone
    simp only [not_or, bad₁, bad₂, bad₃, bad₄, not_le] at hnone
    exact hq (friedlSudan_goodSurface_originAgreement f hd q
      hnone.1 hnone.2.1 hnone.2.2.1 hnone.2.2.2)
  have hmono := Probability.eventProb_mono hcover
  have hu₁ := Probability.eventProb_or_le bad₁ (fun q => bad₂ q ∨ bad₃ q ∨ bad₄ q)
  have hu₂ := Probability.eventProb_or_le bad₂ (fun q => bad₃ q ∨ bad₄ q)
  have hu₃ := Probability.eventProb_or_le bad₃ bad₄
  dsimp only [A] at h₁ h₂ h₃ h₄ ⊢
  linarith

/-- Friedl--Sudan's four-vector surface bound, with the independent auxiliary
direction `h₃` eliminated after the good-surface argument.  The resulting
three-vector event is exactly the pairwise origin collision used by the
plurality correction. -/
theorem friedlSudan_originCollision_le
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    Probability.eventProb (fun q :
      ((Fin m → F) × (Fin m → F)) × (Fin m → F) =>
      (PCP.ALMSS.bestLineOracle f d q.1).eval 0 ≠
        (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2)).eval 0) ≤
      4 * ((4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d))) := by
  have hfour := friedlSudan_mainLemmaEq f hd hδ
  have hdrop :
      Probability.eventProb (fun q :
        ((Fin m → F) × (Fin m → F)) ×
          ((Fin m → F) × (Fin m → F)) =>
        (PCP.ALMSS.bestLineOracle f d q.1).eval 0 ≠
          (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2.1)).eval 0) =
      Probability.eventProb (fun q :
        ((Fin m → F) × (Fin m → F)) × (Fin m → F) =>
        (PCP.ALMSS.bestLineOracle f d q.1).eval 0 ≠
          (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2)).eval 0) := by
    rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext xh
    let Q := fun h₂ : Fin m → F =>
      (PCP.ALMSS.bestLineOracle f d xh).eval 0 ≠
        (PCP.ALMSS.bestLineOracle f d (xh.1, h₂)).eval 0
    change Probability.eventProb (fun b : (Fin m → F) × (Fin m → F) => Q b.1) =
      Probability.eventProb Q
    exact PCP.ALMSS.eventProb_prod_fst Q
  rwa [hdrop] at hfour

/-- **Friedl--Sudan's plurality experiment.**  Nominating the most frequent
value of a finite sample loses no more often than nominating the value of an
independent random sample.  Equivalently, missing the plurality is bounded by
the disagreement probability of two independent samples. -/
theorem friedlSudan_pluralityMiss_le_collision
    {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β] (g : Ω → β) :
    Probability.eventProb (fun ω : Ω => g ω ≠ PCP.ALMSS.pluralityValue g) ≤
      Probability.eventProb (fun p : Ω × Ω => g p.1 ≠ g p.2) := by
  classical
  have hfiber (b : β) :
      Probability.eventProb (fun ω : Ω => g ω = b) ≤
        Probability.eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g) := by
    rw [Probability.eventProb_eq_filter_card_div, Probability.eventProb_eq_filter_card_div,
      Finset.filter_congr_decidable, Finset.filter_congr_decidable]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (by
      convert PCP.ALMSS.fiber_card_le_pluralityValue g b using 3)
  have hcollision :
      Probability.eventProb (fun p : Ω × Ω => g p.1 = g p.2) ≤
        Probability.eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g) := by
    rw [Probability.eventProb_prod_eq_avg_right]
    calc
      Probability.avg (fun a : Ω => Probability.eventProb (fun b : Ω => g a = g b)) ≤
          Probability.avg (fun _ : Ω =>
            Probability.eventProb (fun ω : Ω => g ω = PCP.ALMSS.pluralityValue g)) :=
        Probability.avg_le_avg (fun a => by simpa only [eq_comm] using hfiber (g a))
      _ = Probability.eventProb (fun ω : Ω =>
          g ω = PCP.ALMSS.pluralityValue g) := Probability.avg_const _
  have hmiss :
      Probability.eventProb (fun ω : Ω => g ω ≠ PCP.ALMSS.pluralityValue g) =
        1 - Probability.eventProb (fun ω : Ω =>
          g ω = PCP.ALMSS.pluralityValue g) :=
    Probability.eventProb_not_eq_one_sub _
  have hdisagree : Probability.eventProb (fun p : Ω × Ω => g p.1 ≠ g p.2) =
      1 - Probability.eventProb (fun p : Ω × Ω => g p.1 = g p.2) :=
    Probability.eventProb_not_eq_one_sub _
  rw [hmiss, hdisagree]
  linarith

/-- **Friedl--Sudan `main lemma`, quantitative correction form.**

The best-line failure of the plurality-corrected table is at most the
two-direction origin collision, hence at most the four-event ruled-surface
bound.  This is the paper's plurality experiment followed by best-line
maximality and the affine shear of the best-line oracle. -/
theorem friedlSudan_correctedLineFailRate_le
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    PCP.ALMSS.lineFailRate (PCP.ALMSS.fhat f d)
        (PCP.ALMSS.bestLineOracle (PCP.ALMSS.fhat f d) d) ≤
      4 * ((4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d))) := by
  classical
  let originMiss := fun p : (Fin m → F) × (Fin m → F) =>
    (PCP.ALMSS.bestLineOracle f d p).eval 0 ≠ PCP.ALMSS.fhat f d p.1
  let originCollision := fun q :
      ((Fin m → F) × (Fin m → F)) × (Fin m → F) =>
    (PCP.ALMSS.bestLineOracle f d q.1).eval 0 ≠
      (PCP.ALMSS.bestLineOracle f d (q.1.1, q.2)).eval 0
  have hbest :
      PCP.ALMSS.lineFailRate (PCP.ALMSS.fhat f d)
          (PCP.ALMSS.bestLineOracle (PCP.ALMSS.fhat f d) d) ≤
        PCP.ALMSS.lineFailRate (PCP.ALMSS.fhat f d)
          (PCP.ALMSS.bestLineOracle f d) :=
    PCP.ALMSS.bestLineOracle_fail_le (PCP.ALMSS.fhat f d) d
      (PCP.ALMSS.bestLineOracle f d) (PCP.ALMSS.bestLineOracle_degreeLE f d)
  have hbase :
      PCP.ALMSS.lineFailRate (PCP.ALMSS.fhat f d)
          (PCP.ALMSS.bestLineOracle f d) = Probability.eventProb originMiss := by
    have hiff : ∀ ω : ((Fin m → F) × (Fin m → F)) × F,
        ((PCP.ALMSS.bestLineOracle f d ω.1).eval ω.2 ≠
            PCP.ALMSS.fhat f d
              (PCP.ALMSS.lineMap ω.1.1 ω.1.2 ω.2)) ↔
          originMiss (PCP.ALMSS.shearEquiv m ω).1 := by
      intro ω
      obtain ⟨⟨x, h⟩, t⟩ := ω
      show ((PCP.ALMSS.bestLineOracle f d (x, h)).eval t ≠
          PCP.ALMSS.fhat f d (PCP.ALMSS.lineMap x h t)) ↔
        ((PCP.ALMSS.bestLineOracle f d
          (PCP.ALMSS.lineMap x h t, h)).eval 0 ≠
            PCP.ALMSS.fhat f d (PCP.ALMSS.lineMap x h t))
      rw [PCP.ALMSS.bestLineOracle_shear f d x h t]
    rw [PCP.ALMSS.lineFailRate,
      Probability.eventProb_equiv (PCP.ALMSS.shearEquiv m)
        (fun p => (PCP.ALMSS.bestLineOracle f d p.1).eval p.2 ≠
          PCP.ALMSS.fhat f d (PCP.ALMSS.lineMap p.1.1 p.1.2 p.2))
        (fun p => originMiss p.1) hiff,
      PCP.ALMSS.eventProb_prod_fst]
  have hplurality : Probability.eventProb originMiss ≤ Probability.eventProb originCollision := by
    rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
    rw [Probability.avg_prod_eq_avg_avg
      (f := fun x h₁ => Probability.eventProb fun h₂ : Fin m → F =>
        originCollision ((x, h₁), h₂))]
    refine Probability.avg_le_avg fun x => ?_
    have hx := friedlSudan_pluralityMiss_le_collision
      (fun h : Fin m → F =>
        (PCP.ALMSS.bestLineOracle f d (x, h)).eval 0)
    rw [Probability.eventProb_prod_eq_avg_right] at hx
    simpa only [originMiss, originCollision, PCP.ALMSS.fhat,
      PCP.ALMSS.bestLinePoly] using hx
  have hcollision : Probability.eventProb originCollision ≤
      4 * ((4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) *
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) *
          (1 - PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d))) := by
    simpa only [originCollision] using friedlSudan_originCollision_le f hd hδ
  rw [hbase] at hbest
  exact hbest.trans (hplurality.trans hcollision)

/-- At field size at least `8192`, the fixed-constant Friedl--Sudan correction
halves the best-line failure whenever that failure is at most `1/16`.
This is the numerical contraction used by the finite iteration. -/
theorem friedlSudan_correctedLineFailRate_le_half
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hq : 8192 ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    PCP.ALMSS.lineFailRate (PCP.ALMSS.fhat f d)
        (PCP.ALMSS.bestLineOracle (PCP.ALMSS.fhat f d) d) ≤
      PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) / 2 := by
  have hmain := friedlSudan_correctedLineFailRate_le f hd hδ
  have hcard : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hqreal : (8192 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast hq
  have hfailure_nonneg :
      0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
    Probability.eventProb_nonneg _
  have hfailure_le_one :
      PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 :=
    Probability.eventProb_le_one _
  have hcoef :
      4 * (4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) ≤ 1 / 2 := by
    have hnormalize :
        4 * (4 / (((1 / 16 : ℝ) ^ 2) * Fintype.card F)) =
          4096 / Fintype.card F := by
      field_simp
      <;> ring
    rw [hnormalize, div_le_iff₀ hcard]
    calc
      (4096 : ℝ) = (1 / 2 : ℝ) * 8192 := by norm_num
      _ ≤ (1 / 2 : ℝ) * Fintype.card F :=
        mul_le_mul_of_nonneg_left hqreal (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg hfailure_nonneg (sub_nonneg.mpr hfailure_le_one))]

/-- Iterating the Friedl--Sudan correction decreases the best-line
failure geometrically.  This is the finite iteration in the proof of Theorem 13. -/
theorem friedlSudan_iteratedLineFailRate_le
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hq : 8192 ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16)
    (k : ℕ) :
    PCP.ALMSS.lineFailRate
        (((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f)
        (PCP.ALMSS.bestLineOracle
          (((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f) d) ≤
      PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      let g := ((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f
      have hfailure_nonneg :
          0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
        Probability.eventProb_nonneg _
      have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hgδ :
          PCP.ALMSS.lineFailRate g (PCP.ALMSS.bestLineOracle g d) ≤ 1 / 16 := by
        exact ih.trans <| (div_le_self hfailure_nonneg hpow).trans hδ
      have hstep := friedlSudan_correctedLineFailRate_le_half g hd hq hgδ
      rw [Function.iterate_succ_apply']
      calc
        PCP.ALMSS.lineFailRate (PCP.ALMSS.fhat g d)
            (PCP.ALMSS.bestLineOracle (PCP.ALMSS.fhat g d) d) ≤
            PCP.ALMSS.lineFailRate g (PCP.ALMSS.bestLineOracle g d) / 2 := hstep
        _ ≤ (PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) / (2 : ℝ) ^ k) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
        _ = PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]
          ring

/-- Zero failure of the best degree-`d` line oracle means that every
affine-line restriction is represented by its selected degree-`d` polynomial. -/
theorem friedlSudan_isLineLowDegree_of_lineFailRate_eq_zero
    (f : (Fin m → F) → F) (d : ℕ)
    (hzero : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) = 0) :
    PCP.ALMSS.IsLineLowDegree f d := by
  rw [PCP.ALMSS.lineFailRate, Probability.eventProb_eq_zero_iff_forall_not] at hzero
  intro x h
  refine ⟨PCP.ALMSS.bestLineOracle f d (x, h),
    PCP.ALMSS.bestLineOracle_degreeLE f d (x, h), ?_⟩
  intro t
  exact (not_ne_iff.mp (hzero ((x, h), t))).symm

/-- After finitely many Friedl--Sudan corrections, granularity of the finite
line-test sample space upgrades geometric decay to exactly zero failure. -/
theorem friedlSudan_exists_zero_failure_iterate
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hq : 8192 ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    ∃ k : ℕ,
      PCP.ALMSS.lineFailRate
          (((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f)
          (PCP.ALMSS.bestLineOracle
            (((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f) d) = 0 := by
  let Ω := ((Fin m → F) × (Fin m → F)) × F
  let N := Fintype.card Ω
  let g := ((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[N]) f
  have hNpos : 0 < N := by
    exact Fintype.card_pos
  have hNreal : (0 : ℝ) < N := by
    exact_mod_cast hNpos
  have hpow : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  have hiter := friedlSudan_iteratedLineFailRate_le f hd hq hδ N
  have hfailure_le_one :
      PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 :=
    Probability.eventProb_le_one _
  have hsmall :
      PCP.ALMSS.lineFailRate g (PCP.ALMSS.bestLineOracle g d) < 1 / (N : ℝ) := by
    calc
      PCP.ALMSS.lineFailRate g (PCP.ALMSS.bestLineOracle g d) ≤
          PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) / (2 : ℝ) ^ N := by
        simpa only [g] using hiter
      _ ≤ 1 / (2 : ℝ) ^ N :=
        div_le_div_of_nonneg_right hfailure_le_one (by positivity)
      _ < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hNreal hpow
  refine ⟨N, ?_⟩
  exact PCP.BSVW03.eventProb_eq_zero_of_lt_one_div
    (fun p : Ω =>
      (PCP.ALMSS.bestLineOracle g d p.1).eval p.2 ≠
        g (PCP.ALMSS.lineMap p.1.1 p.1.2 p.2)) (by
      simpa only [PCP.ALMSS.lineFailRate, Ω, N] using hsmall)

/-- The zero-failure iterate is a total-degree-`d` polynomial, by the
ALMSS line-local characterization. -/
theorem friedlSudan_exists_lowDegree_iterate
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hq : 8192 ≤ Fintype.card F) (hdegree : 2 * d < Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    ∃ (k : ℕ) (p : MvPolynomial (Fin m) F),
      p.totalDegree ≤ d ∧
        ∀ x : Fin m → F,
          MvPolynomial.eval x p =
            ((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f x := by
  rcases friedlSudan_exists_zero_failure_iterate f hd hq hδ with ⟨k, hzero⟩
  let g := ((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f
  have hline : PCP.ALMSS.IsLineLowDegree g d :=
    friedlSudan_isLineLowDegree_of_lineFailRate_eq_zero g d hzero
  rcases PCP.ALMSS.totalDegree_le_of_isLineLowDegree d g hdegree hline with
    ⟨p, hpdegree, hp⟩
  exact ⟨k, p, hpdegree, hp⟩

/-- Relative Hamming distance on the ALMSS point tables satisfies the triangle
inequality used to telescope successive Friedl--Sudan corrections. -/
theorem friedlSudan_dist_triangle
    (f g h : (Fin m → F) → F) :
    PCP.ALMSS.dist f h ≤ PCP.ALMSS.dist f g + PCP.ALMSS.dist g h := by
  unfold PCP.ALMSS.dist
  calc
    Probability.eventProb (fun x : Fin m → F => f x ≠ h x) ≤
        Probability.eventProb (fun x : Fin m → F => f x ≠ g x ∨ g x ≠ h x) := by
      apply Probability.eventProb_mono
      intro x hfh
      by_contra hfggh
      push Not at hfggh
      exact hfh (hfggh.1.trans hfggh.2)
    _ ≤ Probability.eventProb (fun x : Fin m → F => f x ≠ g x) +
        Probability.eventProb (fun x : Fin m → F => g x ≠ h x) :=
      Probability.eventProb_or_le _ _

/-- The Hamming distance accumulated by the first `k` Friedl--Sudan correction
rounds is bounded by the paper's geometric correction budget. -/
theorem friedlSudan_dist_iterate_le_geometricSum
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hq : 8192 ≤ Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16)
    (k : ℕ) :
    PCP.ALMSS.dist f
        (((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f) ≤
      ∑ i ∈ Finset.range k,
        4 * ((1 / 2 : ℝ) ^ i *
          PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
  induction k with
  | zero =>
      simp [PCP.ALMSS.dist, Probability.eventProb_false]
  | succ k ih =>
      let g := ((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f
      have hiter := friedlSudan_iteratedLineFailRate_le f hd hq hδ k
      have hstep :
          PCP.ALMSS.dist g (PCP.ALMSS.fhat g d) ≤
            4 * ((1 / 2 : ℝ) ^ k *
              PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
        calc
          PCP.ALMSS.dist g (PCP.ALMSS.fhat g d) ≤
              2 * PCP.ALMSS.lineFailRate g (PCP.ALMSS.bestLineOracle g d) :=
            PCP.ALMSS.dist_fhat_le_two_lineFailRate g d
          _ ≤ 2 * (PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) /
              (2 : ℝ) ^ k) := by
            exact mul_le_mul_of_nonneg_left (by simpa only [g] using hiter) (by norm_num)
          _ ≤ 4 * ((1 / 2 : ℝ) ^ k *
              PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
            have hfailure_nonneg :
                0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
              Probability.eventProb_nonneg _
            rw [div_eq_mul_inv, ← inv_pow]
            norm_num [div_eq_mul_inv]
            nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k)
              hfailure_nonneg]
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      calc
        PCP.ALMSS.dist f (PCP.ALMSS.fhat g d) ≤
            PCP.ALMSS.dist f g + PCP.ALMSS.dist g (PCP.ALMSS.fhat g d) :=
          friedlSudan_dist_triangle f g (PCP.ALMSS.fhat g d)
        _ ≤ (∑ i ∈ Finset.range k,
              4 * ((1 / 2 : ℝ) ^ i *
                PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d))) +
            4 * ((1 / 2 : ℝ) ^ k *
              PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) :=
          add_le_add ih hstep

/-- The set of functions `F^m → F` induced by polynomials of `P_{m,d}`. -/
def lowDegreeFns (F : Type*) [Field F] (m d : ℕ) : Set ((Fin m → F) → F) :=
  {f | ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧ f = fun x => MvPolynomial.eval x p}

/-- **`Δ(f, P_{m,d})`**: the distance of `f` from the set of low-degree
polynomials. -/
def distToLowDegree (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ)
    (f : (Fin m → F) → F) : ℝ :=
  PCP.RobustLTC.distanceToCode (lowDegreeFns F m d) f

/-- The finite minimum defining `distToLowDegree` is attained by the evaluation
of a polynomial in `P_{m,d}`. -/
theorem exists_poly_relativeDistance_eq_distToLowDegree
    (f : (Fin m → F) → F) :
    ∃ p : polySpace F m d,
      distToLowDegree F m d f =
        PCP.RobustLTC.relativeDistance f (fun r => MvPolynomial.eval r p.1) := by
  classical
  let candidates :=
    (Finset.univ : Finset ((Fin m → F) → F)).filter
      (fun g => g ∈ lowDegreeFns F m d)
  have hzero : (fun _ : Fin m → F => (0 : F)) ∈ lowDegreeFns F m d := by
    refine ⟨0, by simp, ?_⟩
    funext x
    simp
  have hcandidates : candidates.Nonempty := by
    exact ⟨fun _ => 0, by simp [candidates, hzero]⟩
  unfold distToLowDegree PCP.RobustLTC.distanceToCode
  dsimp
  rw [dite_eq_left hcandidates]
  obtain ⟨g, hg, hmin⟩ :=
    Finset.exists_mem_eq_inf' hcandidates
      (fun g => PCP.RobustLTC.relativeDistance f g)
  have hgcode : g ∈ lowDegreeFns F m d := (Finset.mem_filter.mp hg).2
  rcases hgcode with ⟨p, hp, rfl⟩
  exact ⟨⟨p, mem_polySpace.mpr hp⟩, hmin⟩

namespace CompatiblePair

/-- **GS Lemma 3.1's first-stage bound in distance-to-code form**:
under a uniform cover, the random function is close
to the degree-`d` code only with the polynomial-union probability. -/
theorem randomFn_distToLowDegree_lowerTail_le
    {R : Fin n → Line F m} {c : ℕ}
    (hcov : UniformCover R c) (hc : 0 < c) (hn : 0 < n)
    (hdF : d ≤ Fintype.card F) (w : Fin n → Sym F (d + 1)) :
    Probability.eventProb (fun σ : PointChoice R =>
        distToLowDegree F m d (randomFn R w σ) <
          (1 / 2 : ℝ) * (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.distanceToCode (truncCodewords d R) w) ≤
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 10 : ℝ) *
          ((1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.distanceToCode (truncCodewords d R) w) *
          (Fintype.card (Fin m → F) : ℝ))) := by
  apply (Probability.eventProb_mono ?_).trans
    (randomFn_exists_close_poly_le hcov hc hn hdF w)
  intro σ hσ
  obtain ⟨p, hp⟩ :=
    exists_poly_relativeDistance_eq_distToLowDegree (d := d) (randomFn R w σ)
  refine ⟨p, ?_⟩
  rw [← hp]
  exact hσ

/-- **GS Lemma 3.1's almost-uniform first-stage bound in
distance-to-code form**: the attained closest
degree-`d` polynomial turns the existential union bound into a bound for
`distToLowDegree`. -/
theorem randomFn_distToLowDegree_lowerTail_le_of_card_bounds
    {R : Fin n → Line F m} {lo hi : ℕ} (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (hn : 0 < n) (hdF : d ≤ Fintype.card F)
    (w : Fin n → Sym F (d + 1)) :
    Probability.eventProb (fun σ : PointChoice R =>
        distToLowDegree F m d (randomFn R w σ) <
          (1 / 2 : ℝ) * ((lo : ℝ) / (hi : ℝ)) *
            (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.distanceToCode (truncCodewords d R) w) ≤
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 10 : ℝ) *
          (((lo : ℝ) / (hi : ℝ)) *
            (1 - (d : ℝ) / Fintype.card F) *
            PCP.RobustLTC.distanceToCode (truncCodewords d R) w) *
          (Fintype.card (Fin m → F) : ℝ))) := by
  apply (Probability.eventProb_mono ?_).trans
    (randomFn_exists_close_poly_le_of_card_bounds hlo hbounds hn hdF w)
  intro σ hσ
  obtain ⟨p, hp⟩ :=
    exists_poly_relativeDistance_eq_distToLowDegree (d := d) (randomFn R w σ)
  refine ⟨p, ?_⟩
  rw [← hp]
  exact hσ

end CompatiblePair

/-- **GS Lemma 3.1's corrected point-first first-stage bound in
distance-to-code form.**  The closest degree-`d` polynomial is attained, so
the full-domain low-degree-distance event is contained in the compiled finite
polynomial union. -/
theorem pointFirstRandomFn_distToLowDegree_lowerTail_le_of_exceptionalIncidenceMass
    {R : Fin n → Line F m} (ρ : ℝ) (hn : 0 < n)
    (hdF : d ≤ Fintype.card F) (w : Fin n → Sym F (d + 1))
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    Probability.eventProb (fun σ : CoveredPointChoice R =>
        distToLowDegree F m d (pointFirstRandomFn R w σ) <
          (1 / 2 : ℝ) * (2 / 3 : ℝ) *
            ((1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.distanceToCode (truncCodewords d R) w - ρ)) ≤
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 10 : ℝ) *
          ((2 / 3 : ℝ) *
            ((1 - (d : ℝ) / Fintype.card F) *
              PCP.RobustLTC.distanceToCode (truncCodewords d R) w - ρ)) *
          (Fintype.card (Fin m → F) : ℝ))) := by
  apply (Probability.eventProb_mono ?_).trans
    (pointFirstRandomFn_exists_close_poly_le_of_exceptionalIncidenceMass
      ρ hn hdF w hexceptional)
  intro σ hσ
  obtain ⟨p, hp⟩ :=
    exists_poly_relativeDistance_eq_distToLowDegree
      (d := d) (pointFirstRandomFn R w σ)
  refine ⟨p, ?_⟩
  rw [← hp]
  exact hσ

/-- The exact incidence disintegration used in GS's second stage: the uniform
sampled `(line, parameter)` average becomes the point average weighted by the
normalized marked-column size. -/
theorem meanMarkedCard_mul_avg_prod_eq_avg_normalizedCard_mul_avgOn
    {R : Fin n → Line F m} (hn : 0 < n)
    (g : (Fin m → F) → (Fin n × F) → ℝ) :
    ((n : ℝ) / (Fintype.card F : ℝ) ^ m) *
        Probability.avg (fun jt : Fin n × F => g ((R jt.1).eval jt.2) jt) =
      Probability.avg (fun r : Fin m → F =>
        ((markedAt R r).card : ℝ) / Fintype.card F *
          Probability.avgOn (markedAt R r) (g r)) := by
  classical
  let Incidence : (Fin m → F) → Type _ :=
    fun r => {jt : Fin n × F // jt ∈ markedAt R r}
  let byEntry : (Σ r : Fin m → F, Incidence r) ≃ Fin n × F :=
  {
    toFun z := z.2.1
    invFun jt := ⟨(R jt.1).eval jt.2, ⟨jt, mem_markedAt.mpr rfl⟩⟩
    left_inv z := by
      rcases z with ⟨r, ⟨jt, hjt⟩⟩
      simp only [mem_markedAt] at hjt
      subst r
      rfl
    right_inv jt := rfl
  }
  have hincCard (r : Fin m → F) :
      Fintype.card (Incidence r) = (markedAt R r).card :=
    Fintype.card_coe _
  have hlocal (r : Fin m → F) :
      ((markedAt R r).card : ℝ) / Fintype.card F *
          Probability.avgOn (markedAt R r) (g r) =
        (∑ a : Incidence r, g r a.1) / Fintype.card F := by
    have hsum :
        (∑ a : Incidence r, g r a.1) = (markedAt R r).sum (g r) := by
      change (∑ a ∈ (markedAt R r).attach, g r a.1) =
        (markedAt R r).sum (g r)
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach (markedAt R r) (g r))
    unfold Probability.avgOn
    by_cases hcard : (markedAt R r).card = 0
    · have hincZero : Fintype.card (Incidence r) = 0 := by rw [hincCard, hcard]
      letI : IsEmpty (Incidence r) := Fintype.card_eq_zero_iff.mp hincZero
      simp [hcard]
    · simp only [hcard, ↓reduceDIte]
      rw [← hsum]
      field_simp
  have hsumEquiv :
      (∑ jt : Fin n × F, g ((R jt.1).eval jt.2) jt) =
        ∑ z : Σ r : Fin m → F, Incidence r, g z.1 z.2.1 := by
    symm
    exact Fintype.sum_equiv byEntry
      (fun z : Σ r : Fin m → F, Incidence r => g z.1 z.2.1)
      (fun jt : Fin n × F => g ((R jt.1).eval jt.2) jt)
      (fun z => by
        change g z.1 z.2.1 = g ((R z.2.1.1).eval z.2.1.2) z.2.1
        rw [mem_markedAt.mp z.2.2])
  have hrightSum :
      (∑ r : Fin m → F,
          ((markedAt R r).card : ℝ) / Fintype.card F *
            Probability.avgOn (markedAt R r) (g r)) =
        (∑ jt : Fin n × F, g ((R jt.1).eval jt.2) jt) /
          Fintype.card F := by
    rw [Finset.sum_congr rfl (fun r _ => hlocal r), ← Finset.sum_div,
      hsumEquiv, Fintype.sum_sigma]
  unfold Probability.avg
  rw [hrightSum]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hq : (Fintype.card F : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- The point-first form of the sampled-line transport in GS Lemma 3.1.  It keeps the
exceptional incidence mass and the uncovered-point contribution separate; the uniform-cover
transport is a separate statement and is not used for this step. -/

theorem avg_pointFirstSampledLineDisagree_le_of_exceptionalIncidenceMass
    {R : Fin n → Line F m} (ρ : ℝ) (hn : 0 < n)
    (w : Fin n → Sym F (d + 1))
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :
    Probability.avg (fun σ : CoveredPointChoice R =>
        Probability.avg (fun i : Fin n =>
          lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
      (3 / 2 : ℝ) * (pointFirstTruncTester d R).rejProb w +
        ρ + (3 / 2 : ℝ) * Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
  classical
  have hcovered : Nonempty (CoveredPoint R) := by
    let j : Fin n := ⟨0, hn⟩
    refine ⟨⟨(R j).eval 0, ?_⟩⟩
    exact ⟨⟨j, 0⟩, mem_markedAt.mpr rfl⟩
  letI : Nonempty (CoveredPoint R) := hcovered
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  let μ : ℝ := (n : ℝ) / (Fintype.card F : ℝ) ^ m
  have hμpos : 0 < μ := by
    dsimp [μ]
    positivity
  let x (r : Fin m → F) : ℝ :=
    ((markedAt R r).card : ℝ) / Fintype.card F
  let bad (r : Fin m → F) : Prop :=
    x r < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x r
  have hexceptional' :
      Probability.avg (fun r : Fin m → F => x r * if bad r then (1 : ℝ) else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
    simpa [x, bad, mul_ite] using hexceptional
  have hexceptional'' :
      Probability.avg (fun r : Fin m → F => x r * if bad r then (1 : ℝ) else 0) ≤
        ρ * μ := by
    simpa [μ] using hexceptional'
  let hpoint (σ : CoveredPointChoice R) (r : Fin m → F) : ℝ :=
    Probability.avgOn (markedAt R r) fun jt =>
      if pointValue w jt ≠ pointFirstRandomFn R w σ r then (1 : ℝ) else 0
  have hpoint_nonneg (σ : CoveredPointChoice R) (r : Fin m → F) :
      0 ≤ hpoint σ r := by
    apply Probability.avgOn_nonneg_of_nonneg
    intro jt _
    split <;> norm_num
  have hpoint_le_one (σ : CoveredPointChoice R) (r : Fin m → F) :
      hpoint σ r ≤ 1 := by
    unfold hpoint Probability.avgOn
    by_cases hcard : (markedAt R r).card = 0
    · simp [hcard]
    · simp only [hcard, ↓reduceDIte]
      have hcardPos : (0 : ℝ) < (markedAt R r).card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.card_ne_zero.mp hcard)
      apply (div_le_iff₀ hcardPos).2
      calc
        ∑ x ∈ markedAt R r, (if pointValue w x ≠
            pointFirstRandomFn R w σ r then (1 : ℝ) else 0) ≤
            ∑ _x ∈ markedAt R r, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro jt hjt
          split <;> norm_num
        _ = 1 * (markedAt R r).card := by simp
  let sampledDisagreement (σ : CoveredPointChoice R) (jt : Fin n × F) : ℝ :=
    if pointValue w jt ≠
        pointFirstRandomFn R w σ ((R jt.1).eval jt.2) then (1 : ℝ) else 0
  have hlineBase (σ : CoveredPointChoice R) :
      Probability.avg (fun i : Fin n =>
        lineDisagree d (pointFirstRandomFn R w σ) (R i)) ≤
        Probability.avg (sampledDisagreement σ) := by
    rw [Probability.avg_prod_eq_avg_avg
      (fun i : Fin n => fun t : F => sampledDisagreement σ (i, t))]
    apply Probability.avg_le_avg
    intro i
    unfold lineDisagree
    have hbest := Finset.inf'_le
      (s := (Finset.univ : Finset (Sym F (d + 1))))
      (f := fun a => Probability.eventProb fun t : F =>
        symEval a t ≠ pointFirstRandomFn R w σ ((R i).eval t))
      (Finset.mem_univ (w i))
    calc
      _ ≤ Probability.eventProb (fun t : F =>
          symEval (w i) t ≠ pointFirstRandomFn R w σ ((R i).eval t)) := hbest
      _ = Probability.eventProb (fun t : F =>
          pointValue w (i, t) ≠ pointFirstRandomFn R w σ ((R i).eval t)) := by
        apply congrArg Probability.eventProb
        funext t
        rfl
      _ = Probability.avg (fun t : F => sampledDisagreement σ (i, t)) := by
        unfold Probability.eventProb Probability.avg
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : pointValue w (i, t) ≠
            pointFirstRandomFn R w σ ((R i).eval t) <;>
          simp [sampledDisagreement, ht]
  have hdis (σ : CoveredPointChoice R) :
      μ * Probability.avg (sampledDisagreement σ) =
        Probability.avg (fun r : Fin m → F =>
          x r * hpoint σ r) := by
    simpa only [μ, x, hpoint, sampledDisagreement] using
      (meanMarkedCard_mul_avg_prod_eq_avg_normalizedCard_mul_avgOn
        (R := R) hn
        (g := fun r (jt : Fin n × F) =>
          if pointValue w jt ≠ pointFirstRandomFn R w σ r then (1 : ℝ) else 0))
  have hweighted (σ : CoveredPointChoice R) :
      Probability.avg (fun r : Fin m → F => x r * hpoint σ r) ≤
        (3 / 2 : ℝ) * μ *
            Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then hpoint σ r else 0) +
          ρ * μ := by
    have hpointwise (r : Fin m → F) :
        x r * hpoint σ r ≤
          (3 / 2 : ℝ) * μ *
              (if (markedAt R r).Nonempty then hpoint σ r else 0) +
            x r * (if bad r then (1 : ℝ) else 0) := by
      by_cases hbad : bad r
      · rw [ite_eq_left hbad]
        by_cases hcovered : (markedAt R r).Nonempty
        · rw [ite_eq_left hcovered]
          have hxnonneg : 0 ≤ x r := by
            dsimp [x]
            positivity
          have hmul : x r * hpoint σ r ≤ x r := by
            simpa using mul_le_mul_of_nonneg_left (hpoint_le_one σ r) hxnonneg
          have hfirst : 0 ≤ (3 / 2 : ℝ) * μ * hpoint σ r := by
            exact mul_nonneg (mul_nonneg (by norm_num) hμpos.le)
              (hpoint_nonneg σ r)
          linarith
        · rw [ite_eq_right hcovered]
          have hcard : (markedAt R r).card = 0 := by
            rw [Finset.card_eq_zero]
            exact Finset.not_nonempty_iff_eq_empty.mp hcovered
          simp [x, hcard]
      · have hupper : x r ≤ (3 / 2 : ℝ) * μ := by
          have hupper0 : x r ≤
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m :=
            le_of_not_gt (not_or.mp hbad).2
          calc
            x r ≤ (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m := hupper0
            _ = (3 / 2 : ℝ) * μ := by
              dsimp [μ]
              ring
        by_cases hcovered : (markedAt R r).Nonempty
        · rw [ite_eq_left hcovered, ite_eq_right hbad]
          simpa [hbad] using mul_le_mul_of_nonneg_right hupper (hpoint_nonneg σ r)
        · rw [ite_eq_right hcovered]
          have hcard : (markedAt R r).card = 0 := by
            rw [Finset.card_eq_zero]
            exact Finset.not_nonempty_iff_eq_empty.mp hcovered
          simp [x, hcard]
    calc
      Probability.avg (fun r : Fin m → F => x r * hpoint σ r) ≤
          Probability.avg (fun r : Fin m → F =>
            (3 / 2 : ℝ) * μ *
                (if (markedAt R r).Nonempty then hpoint σ r else 0) +
              x r * (if bad r then (1 : ℝ) else 0)) :=
        Probability.avg_le_avg hpointwise
      _ = (3 / 2 : ℝ) * μ *
            Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then hpoint σ r else 0) +
          Probability.avg (fun r : Fin m → F => x r * (if bad r then (1 : ℝ) else 0)) := by
        rw [Probability.avg_add, Probability.avg_mul_left]
      _ ≤ (3 / 2 : ℝ) * μ *
            Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then hpoint σ r else 0) +
          ρ * μ := by
        simpa [add_comm, add_left_comm, add_assoc] using
          (add_le_add_left hexceptional''
            ((3 / 2 : ℝ) * μ *
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then hpoint σ r else 0)))
  have havgPointMismatch :
      Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then hpoint σ r else 0)) =
        Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) := by
    let pairMismatch (r : Fin m → F) : ℝ :=
      Probability.avgOn (markedAt R r) fun jt =>
        Probability.avgOn (markedAt R r) fun jt' =>
          if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0
    have hpairAt (r : Fin m → F) :
        Probability.avg (fun σ : CoveredPointChoice R =>
            if (markedAt R r).Nonempty then hpoint σ r else 0) =
          pairMismatch r := by
      by_cases hcovered : (markedAt R r).Nonempty
      · let rc : CoveredPoint R := ⟨r, hcovered⟩
        letI : Nonempty ↥(markedAt R r) :=
          ⟨⟨hcovered.choose, hcovered.choose_spec⟩⟩
        have hpoint_subtype (σ : CoveredPointChoice R) :
            hpoint σ r =
              Probability.avg (fun a : ↥(markedAt R r) =>
                if pointValue w a.1 ≠ pointValue w (σ rc).1 then (1 : ℝ) else 0) := by
          simpa [hpoint, pointFirstRandomFn, rc, hcovered] using
            (avg_coeFinset_eq_avgOn (markedAt R r) hcovered
              (fun jt : Fin n × F =>
                if pointValue w jt ≠ pointValue w (σ rc).1 then (1 : ℝ) else 0)).symm
        simp only [ite_eq_left hcovered]
        calc
          Probability.avg (fun σ : CoveredPointChoice R => hpoint σ r) =
              Probability.avg (fun σ : CoveredPointChoice R =>
                Probability.avg (fun a : ↥(markedAt R r) =>
                  if pointValue w a.1 ≠ pointValue w (σ rc).1 then (1 : ℝ) else 0)) := by
            apply congrArg Probability.avg
            funext σ
            exact hpoint_subtype σ
          _ = Probability.avg (fun a : ↥(markedAt R r) =>
                Probability.avg (fun σ : CoveredPointChoice R =>
                  if pointValue w a.1 ≠ pointValue w (σ rc).1 then (1 : ℝ) else 0)) :=
            Probability.avg_avg_comm _
          _ = Probability.avg (fun a : ↥(markedAt R r) =>
                Probability.avgOn (markedAt R r) (fun jt' =>
                  if pointValue w a.1 ≠ pointValue w jt' then (1 : ℝ) else 0)) := by
            apply congrArg Probability.avg
            funext a
            simpa using
              (avg_coveredPointChoice_eval (R := R) rc
                (fun jt' : Fin n × F =>
                  if pointValue w a.1 ≠ pointValue w jt' then (1 : ℝ) else 0))
          _ = pairMismatch r := by
            unfold pairMismatch
            simpa using
              (avg_coeFinset_eq_avgOn (markedAt R r) hcovered
                (fun jt : Fin n × F =>
                  Probability.avgOn (markedAt R r) (fun jt' =>
                    if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0)))
      · have hcard : (markedAt R r).card = 0 := by
          rw [Finset.card_eq_zero]
          exact Finset.not_nonempty_iff_eq_empty.mp hcovered
        simp only [ite_eq_right hcovered]
        rw [Probability.avg_const]
        simp [pairMismatch, Probability.avgOn, hcovered, hcard]
    calc
      Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then hpoint σ r else 0)) =
        Probability.avg (fun r : Fin m → F =>
          Probability.avg (fun σ : CoveredPointChoice R =>
            if (markedAt R r).Nonempty then hpoint σ r else 0)) :=
        Probability.avg_avg_comm _
      _ = Probability.avg (fun r : Fin m → F => pairMismatch r) := by
        apply congrArg Probability.avg
        funext r
        exact hpairAt r
      _ = Probability.avg (fun r : Fin m → F =>
          Probability.avgOn (markedAt R r) fun jt =>
            Probability.avgOn (markedAt R r) fun jt' =>
              if pointValue w jt ≠ pointValue w jt' then (1 : ℝ) else 0) := by
        rfl
  have hweightedAvg :
      μ * Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun i : Fin n =>
            lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
        (3 / 2 : ℝ) * μ *
            Probability.avg (fun σ : CoveredPointChoice R =>
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then hpoint σ r else 0)) +
          ρ * μ := by
    calc
      μ * Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun i : Fin n =>
            lineDisagree d (pointFirstRandomFn R w σ) (R i))) =
        Probability.avg (fun σ : CoveredPointChoice R =>
          μ * Probability.avg (fun i : Fin n =>
            lineDisagree d (pointFirstRandomFn R w σ) (R i))) := by
        rw [Probability.avg_mul_left]
      _ ≤ Probability.avg (fun σ : CoveredPointChoice R =>
          μ * Probability.avg (sampledDisagreement σ)) := by
        apply Probability.avg_le_avg
        intro σ
        exact mul_le_mul_of_nonneg_left (hlineBase σ) (le_of_lt hμpos)
      _ = Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun r : Fin m → F => x r * hpoint σ r)) := by
        apply congrArg Probability.avg
        funext σ
        exact hdis σ
      _ ≤ Probability.avg (fun σ : CoveredPointChoice R =>
          (3 / 2 : ℝ) * μ *
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then hpoint σ r else 0) +
            ρ * μ) := Probability.avg_le_avg (fun σ => hweighted σ)
      _ = (3 / 2 : ℝ) * μ *
            Probability.avg (fun σ : CoveredPointChoice R =>
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then hpoint σ r else 0)) +
          ρ * μ := by
        rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
  have hpointBound :
      Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then hpoint σ r else 0)) ≤
        (pointFirstTruncTester d R).rejProb w +
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
    rw [havgPointMismatch]
    exact avg_pointMismatch_le_pointFirstTruncTester_rejProb_add_uncoveredMass w
  have hmain :
      μ * Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun i : Fin n =>
            lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
        (3 / 2 : ℝ) * μ *
            ((pointFirstTruncTester d R).rejProb w +
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then (0 : ℝ) else 1)) +
          ρ * μ := by
    exact hweightedAvg.trans
      (add_le_add (mul_le_mul_of_nonneg_left hpointBound
        (by positivity)) (le_refl _))
  have hmain' :
      μ * Probability.avg (fun σ : CoveredPointChoice R =>
          Probability.avg (fun i : Fin n =>
            lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
        μ * ((3 / 2 : ℝ) *
            ((pointFirstTruncTester d R).rejProb w +
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then (0 : ℝ) else 1)) + ρ) := by
    calc
      _ ≤ (3 / 2 : ℝ) * μ *
            ((pointFirstTruncTester d R).rejProb w +
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then (0 : ℝ) else 1)) +
          ρ * μ := hmain
      _ = _ := by ring
  have hquot := le_of_mul_le_mul_left hmain' hμpos
  calc
    Probability.avg (fun σ : CoveredPointChoice R =>
        Probability.avg (fun i : Fin n =>
          lineDisagree d (pointFirstRandomFn R w σ) (R i))) ≤
        (3 / 2 : ℝ) *
            ((pointFirstTruncTester d R).rejProb w +
              Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then (0 : ℝ) else 1)) + ρ := hquot
    _ = (3 / 2 : ℝ) * (pointFirstTruncTester d R).rejProb w + ρ +
         (3 / 2 : ℝ) * Probability.avg (fun r : Fin m → F =>
           if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by ring

/-- The deterministic good/bad-function junction in GS Lemma 3.1.  The first-stage
tail supplies a lower bound on the sampled-line average for all but an `η` fraction
of point-first choices; the exceptional-incidence transport
`avg_pointFirstSampledLineDisagree_le_of_exceptionalIncidenceMass` then yields the
displayed lower bound on the point-first tester rejection probability. -/
theorem pointFirstTruncTester_rejProb_lower_bound_of_twoStage
    {R : Fin n → Line F m} (ρ η δ : ℝ) (hn : 0 < n)
    (w : Fin n → Sym F (d + 1)) (hδ : 0 ≤ δ)
    (hexceptional :
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0) ≤
        ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m))
    (hclose : Probability.eventProb (fun σ : CoveredPointChoice R =>
        distToLowDegree F m d (pointFirstRandomFn R w σ) < δ) ≤ η)
    (hsample : ∀ f : (Fin m → F) → F,
      δ ≤ distToLowDegree F m d f →
        (1 / 32 : ℝ) * δ ≤
          Probability.avg (fun i : Fin n => lineDisagree d f (R i))) :
    (1 / 48 : ℝ) * δ * (1 - η) - (2 / 3 : ℝ) * ρ -
        Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤
      (pointFirstTruncTester d R).rejProb w := by
  have hcovered : Nonempty (CoveredPoint R) := by
    let j : Fin n := ⟨0, hn⟩
    refine ⟨⟨(R j).eval 0, ?_⟩⟩
    exact ⟨⟨j, 0⟩, mem_markedAt.mpr rfl⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (CoveredPoint R) := hcovered
  letI (r : CoveredPoint R) : Nonempty ↥(markedAt R r.1) :=
    ⟨⟨r.2.choose, r.2.choose_spec⟩⟩
  letI : Nonempty (CoveredPointChoice R) := inferInstance
  let bad (σ : CoveredPointChoice R) : Prop :=
    distToLowDegree F m d (pointFirstRandomFn R w σ) < δ
  let sampledAverage (σ : CoveredPointChoice R) : ℝ :=
    Probability.avg (fun i : Fin n => lineDisagree d (pointFirstRandomFn R w σ) (R i))
  have hscale : 0 ≤ (1 / 32 : ℝ) * δ := mul_nonneg (by norm_num) hδ
  have hpoint (σ : CoveredPointChoice R) :
      (1 / 32 : ℝ) * δ * (if ¬ bad σ then (1 : ℝ) else 0) ≤ sampledAverage σ := by
    by_cases hbad : bad σ
    · rw [ite_eq_right (not_not.mpr hbad), mul_zero]
      exact Probability.avg_nonneg fun i =>
        lineDisagree_nonneg (pointFirstRandomFn R w σ) (R i)
    · rw [ite_eq_left hbad]
      simpa only [mul_one, sampledAverage] using
        hsample (pointFirstRandomFn R w σ) (le_of_not_gt hbad)
  have htransport := avg_pointFirstSampledLineDisagree_le_of_exceptionalIncidenceMass
    (R := R) ρ hn w hexceptional
  have hmain :
      (1 / 32 : ℝ) * δ * (1 - η) ≤
        (3 / 2 : ℝ) * (pointFirstTruncTester d R).rejProb w + ρ +
          (3 / 2 : ℝ) * Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
    calc
      (1 / 32 : ℝ) * δ * (1 - η) ≤
          (1 / 32 : ℝ) * δ * (1 - Probability.eventProb bad) := by
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hclose 1) hscale
      _ = (1 / 32 : ℝ) * δ * Probability.eventProb (fun σ => ¬ bad σ) := by
        rw [Probability.eventProb_not_eq_one_sub]
      _ = Probability.avg (fun σ : CoveredPointChoice R =>
            (1 / 32 : ℝ) * δ * (if ¬ bad σ then (1 : ℝ) else 0)) := by
        unfold Probability.eventProb
        rw [Probability.avg_mul_left]
        apply congrArg (fun z : ℝ => (1 / 32 : ℝ) * δ * z)
        apply congrArg Probability.avg
        funext σ
        by_cases hbad : bad σ <;> simp [hbad]
      _ ≤ Probability.avg sampledAverage := Probability.avg_le_avg hpoint
      _ ≤ (3 / 2 : ℝ) * (pointFirstTruncTester d R).rejProb w + ρ +
          (3 / 2 : ℝ) * Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) := htransport
  linarith

namespace CompatiblePair

/-- The good/bad-function averaging step that combines the two stages of GS
Lemma 3.1 for one uniformly covering line sample.  Close sampled functions
have total probability at most `η`; every other sampled function contributes
at least `δ/32` to the line-disagreement average. -/
theorem truncTester_rejProb_lower_bound_of_goodSample
    {R : Fin n → Line F m} {c : ℕ} (hcov : UniformCover R c) (hc : 0 < c)
    (w : Fin n → Sym F (d + 1)) (δ η : ℝ) (hδ : 0 ≤ δ)
    (hclose : Probability.eventProb (fun σ : PointChoice R =>
        distToLowDegree F m d (randomFn R w σ) < δ) ≤ η)
    (hsample : ∀ f : (Fin m → F) → F,
      δ ≤ distToLowDegree F m d f →
        (1 / 32 : ℝ) * δ ≤
          Probability.avg (fun i : Fin n => lineDisagree d f (R i))) :
    (1 / 32 : ℝ) * δ * (1 - η) ≤ (truncTester d R).rejProb w := by
  classical
  have hmarked : (markedAt R (fun _ => 0)).Nonempty := by
    rw [← Finset.card_pos, hcov]
    exact hc
  letI : Nonempty (Fin n) := ⟨hmarked.choose.1⟩
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, hcov r]
    exact hc
  letI (r : Fin m → F) : Nonempty ↥(markedAt R r) := hfiberNonempty r
  let bad (σ : PointChoice R) : Prop :=
    distToLowDegree F m d (randomFn R w σ) < δ
  let sampledAverage (σ : PointChoice R) : ℝ :=
    Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i))
  have hscale : 0 ≤ (1 / 32 : ℝ) * δ := mul_nonneg (by norm_num) hδ
  have hpoint (σ : PointChoice R) :
      (1 / 32 : ℝ) * δ * (if ¬ bad σ then (1 : ℝ) else 0) ≤ sampledAverage σ := by
    by_cases hbad : bad σ
    · rw [ite_eq_right (not_not.mpr hbad), mul_zero]
      exact Probability.avg_nonneg fun i => lineDisagree_nonneg (randomFn R w σ) (R i)
    · rw [ite_eq_left hbad]
      simpa only [mul_one, sampledAverage] using
        hsample (randomFn R w σ) (le_of_not_gt hbad)
  calc
    (1 / 32 : ℝ) * δ * (1 - η) ≤
        (1 / 32 : ℝ) * δ * (1 - Probability.eventProb bad) := by
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hclose 1) hscale
    _ = (1 / 32 : ℝ) * δ * Probability.eventProb (fun σ => ¬ bad σ) := by
      rw [Probability.eventProb_not_eq_one_sub]
    _ = Probability.avg (fun σ : PointChoice R =>
          (1 / 32 : ℝ) * δ * (if ¬ bad σ then (1 : ℝ) else 0)) := by
      unfold Probability.eventProb
      rw [Probability.avg_mul_left]
      apply congrArg (fun z : ℝ => (1 / 32 : ℝ) * δ * z)
      apply congrArg Probability.avg
      funext σ
      by_cases hbad : bad σ <;> simp [hbad]
    _ ≤ Probability.avg sampledAverage := Probability.avg_le_avg hpoint
    _ ≤ (truncTester d R).rejProb w :=
      avg_sampledLineDisagree_le_truncTester_rejProb hcov hc w

/-- The almost-uniform good/bad-function averaging step in GS Lemma 3.1.
The three powers of the incidence-density ratio enter only after averaging
over the good sampled functions. -/
theorem truncTester_rejProb_lower_bound_of_goodSample_of_card_bounds
    {R : Fin n → Line F m} {lo hi : ℕ} (hlo : 0 < lo)
    (hbounds : ∀ r : Fin m → F,
      lo ≤ (markedAt R r).card ∧ (markedAt R r).card ≤ hi)
    (w : Fin n → Sym F (d + 1)) (δ η : ℝ) (hδ : 0 ≤ δ)
    (hclose : Probability.eventProb (fun σ : PointChoice R =>
        distToLowDegree F m d (randomFn R w σ) < δ) ≤ η)
    (hsample : ∀ f : (Fin m → F) → F,
      δ ≤ distToLowDegree F m d f →
        (1 / 32 : ℝ) * δ ≤
          Probability.avg (fun i : Fin n => lineDisagree d f (R i))) :
    ((lo : ℝ) / (hi : ℝ)) ^ 3 * (1 / 32 : ℝ) * δ * (1 - η) ≤
      (truncTester d R).rejProb w := by
  classical
  have hmarked : (markedAt R (fun _ => 0)).Nonempty := by
    rw [← Finset.card_pos]
    exact hlo.trans_le (hbounds (fun _ => 0)).1
  letI : Nonempty (Fin n) := ⟨hmarked.choose.1⟩
  have hfiberNonempty (r : Fin m → F) : Nonempty ↥(markedAt R r) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe]
    exact hlo.trans_le (hbounds r).1
  letI (r : Fin m → F) : Nonempty ↥(markedAt R r) := hfiberNonempty r
  let bad (σ : PointChoice R) : Prop :=
    distToLowDegree F m d (randomFn R w σ) < δ
  let sampledAverage (σ : PointChoice R) : ℝ :=
    Probability.avg (fun i : Fin n => lineDisagree d (randomFn R w σ) (R i))
  have hscale : 0 ≤ (1 / 32 : ℝ) * δ := mul_nonneg (by norm_num) hδ
  have hpoint (σ : PointChoice R) :
      (1 / 32 : ℝ) * δ * (if ¬ bad σ then (1 : ℝ) else 0) ≤ sampledAverage σ := by
    by_cases hbad : bad σ
    · rw [ite_eq_right (not_not.mpr hbad), mul_zero]
      exact Probability.avg_nonneg fun i => lineDisagree_nonneg (randomFn R w σ) (R i)
    · rw [ite_eq_left hbad]
      simpa only [mul_one, sampledAverage] using
        hsample (randomFn R w σ) (le_of_not_gt hbad)
  have hgoodAverage :
      (1 / 32 : ℝ) * δ * (1 - η) ≤ Probability.avg sampledAverage := by
    calc
      (1 / 32 : ℝ) * δ * (1 - η) ≤
          (1 / 32 : ℝ) * δ * (1 - Probability.eventProb bad) := by
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hclose 1) hscale
      _ = (1 / 32 : ℝ) * δ * Probability.eventProb (fun σ => ¬ bad σ) := by
        rw [Probability.eventProb_not_eq_one_sub]
      _ = Probability.avg (fun σ : PointChoice R =>
            (1 / 32 : ℝ) * δ * (if ¬ bad σ then (1 : ℝ) else 0)) := by
        unfold Probability.eventProb
        rw [Probability.avg_mul_left]
        apply congrArg (fun z : ℝ => (1 / 32 : ℝ) * δ * z)
        apply congrArg Probability.avg
        funext σ
        by_cases hbad : bad σ <;> simp [hbad]
      _ ≤ Probability.avg sampledAverage := Probability.avg_le_avg hpoint
  have hratioNonneg : 0 ≤ (lo : ℝ) / (hi : ℝ) := by positivity
  have hcubedNonneg : 0 ≤ ((lo : ℝ) / (hi : ℝ)) ^ 3 :=
    pow_nonneg hratioNonneg 3
  calc
    ((lo : ℝ) / (hi : ℝ)) ^ 3 * (1 / 32 : ℝ) * δ * (1 - η) =
        ((lo : ℝ) / (hi : ℝ)) ^ 3 *
          ((1 / 32 : ℝ) * δ * (1 - η)) := by ring
    _ ≤ ((lo : ℝ) / (hi : ℝ)) ^ 3 * Probability.avg sampledAverage :=
      mul_le_mul_of_nonneg_left hgoodAverage hcubedNonneg
    _ ≤ (truncTester d R).rejProb w := by
      simpa only [sampledAverage] using
        cube_mul_avg_sampledLineDisagree_le_truncTester_rejProb_of_card_bounds
          (d := d) hlo hbounds w

end CompatiblePair

/-- In the small-error regime, the finite Friedl--Sudan correction sequence
produces a degree-`d` polynomial within eight times the original line failure. -/
theorem friedlSudan_distToLowDegree_le_eight_lineFailRate
    (f : (Fin m → F) → F) (hd : 65 * d ≤ Fintype.card F)
    (hq : 8192 ≤ Fintype.card F) (hdegree : 2 * d < Fintype.card F)
    (hδ : PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16) :
    distToLowDegree F m d f ≤
      8 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) := by
  rcases friedlSudan_exists_lowDegree_iterate f hd hq hdegree hδ with
    ⟨k, p, hpdegree, hp⟩
  let g := ((fun g : (Fin m → F) → F => PCP.ALMSS.fhat g d)^[k]) f
  have hgmem : g ∈ lowDegreeFns F m d := by
    refine ⟨p, hpdegree, ?_⟩
    funext x
    exact (hp x).symm
  have hcode : distToLowDegree F m d f ≤ PCP.RobustLTC.relativeDistance f g :=
    PCP.RobustLTC.distanceToCode_le hgmem
  have hdistEq : PCP.RobustLTC.relativeDistance f g = PCP.ALMSS.dist f g := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance PCP.ALMSS.dist
    rw [Probability.eventProb_eq_filter_card_div]
    congr 2
    apply congrArg Finset.card
    ext x
    simp
  have hgeom := friedlSudan_dist_iterate_le_geometricSum f hd hq hδ k
  have hfailure_nonneg :
      0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
    Probability.eventProb_nonneg _
  calc
    distToLowDegree F m d f ≤ PCP.RobustLTC.relativeDistance f g := hcode
    _ = PCP.ALMSS.dist f g := hdistEq
    _ ≤ ∑ i ∈ Finset.range k,
        4 * ((1 / 2 : ℝ) ^ i *
          PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d)) := by
      simpa only [g] using hgeom
    _ ≤ 8 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
      PCP.BSVW03.sum_geometric_halving_le hfailure_nonneg k

/-- At degree zero, the global plurality is a constant codeword within twice
the line-test failure.  This handles the case `d = 0`, where `C * d ≤ |F|` supplies
no lower bound on the field size. -/
theorem friedlSudan_degreeZero_distToLowDegree_le_two_lineFailRate
    (f : (Fin m → F) → F) :
    distToLowDegree F m 0 f ≤
      2 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := by
  let pairToLine :
      ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) := {
    toFun p := (p.1, PCP.ALMSS.lineMap p.1 p.2 1)
    invFun p := (p.1, fun i => p.2 i - p.1 i)
    left_inv p := by
      apply Prod.ext
      · rfl
      · funext i
        simp [PCP.ALMSS.lineMap]
    right_inv p := by
      apply Prod.ext
      · rfl
      · funext i
        simp [PCP.ALMSS.lineMap]
  }
  let basepointShear :
      ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) := {
    toFun p := (PCP.ALMSS.lineMap p.1 p.2 1, p.2)
    invFun p := (PCP.ALMSS.lineMap p.1 p.2 (-1), p.2)
    left_inv p := by
      apply Prod.ext
      · funext i
        simp only [PCP.ALMSS.lineMap]
        ring
      · rfl
    right_inv p := by
      apply Prod.ext
      · funext i
        simp only [PCP.ALMSS.lineMap]
        ring
      · rfl
  }
  let endpointCollision := fun p : (Fin m → F) × (Fin m → F) =>
    f p.1 ≠ f (PCP.ALMSS.lineMap p.1 p.2 1)
  let baseFailure := fun p : (Fin m → F) × (Fin m → F) =>
    (PCP.ALMSS.bestLineOracle f 0 p).eval 0 ≠ f p.1
  let endpointFailure := fun p : (Fin m → F) × (Fin m → F) =>
    (PCP.ALMSS.bestLineOracle f 0 p).eval 1 ≠
      f (PCP.ALMSS.lineMap p.1 p.2 1)
  have hpair :
      Probability.eventProb (fun p : (Fin m → F) × (Fin m → F) => f p.1 ≠ f p.2) =
        Probability.eventProb endpointCollision := by
    symm
    exact Probability.eventProb_equiv pairToLine endpointCollision
      (fun p : (Fin m → F) × (Fin m → F) => f p.1 ≠ f p.2) (fun _ => Iff.rfl)
  have hconstant (x h : Fin m → F) :
      (PCP.ALMSS.bestLineOracle f 0 (x, h)).eval 0 =
        (PCP.ALMSS.bestLineOracle f 0 (x, h)).eval 1 := by
    have hp := PCP.ALMSS.bestLineOracle_degreeLE f 0 (x, h)
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, Polynomial.eval_C, Polynomial.eval_C]
  have hcover : ∀ p, endpointCollision p → baseFailure p ∨ endpointFailure p := by
    intro p hp
    by_contra hfail
    push Not at hfail
    have hbaseEq : (PCP.ALMSS.bestLineOracle f 0 p).eval 0 = f p.1 := by
      apply not_ne_iff.mp
      simpa only [baseFailure] using hfail.1
    have hendpointEq : (PCP.ALMSS.bestLineOracle f 0 p).eval 1 =
        f (PCP.ALMSS.lineMap p.1 p.2 1) := by
      apply not_ne_iff.mp
      simpa only [endpointFailure] using hfail.2
    apply hp
    calc
      f p.1 = (PCP.ALMSS.bestLineOracle f 0 p).eval 0 := hbaseEq.symm
      _ = (PCP.ALMSS.bestLineOracle f 0 p).eval 1 := hconstant p.1 p.2
      _ = f (PCP.ALMSS.lineMap p.1 p.2 1) := hendpointEq
  have hbase :
      Probability.eventProb baseFailure =
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := by
    change PCP.ALMSS.basepointFailRate f 0 =
      PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0)
    exact PCP.ALMSS.basepointFailRate_eq_lineFailRate f 0
  have hendpoint :
      Probability.eventProb endpointFailure =
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := by
    calc
      Probability.eventProb endpointFailure = Probability.eventProb baseFailure := by
        exact Probability.eventProb_equiv basepointShear endpointFailure baseFailure (fun p => by
          change ((PCP.ALMSS.bestLineOracle f 0 p).eval 1 ≠
              f (PCP.ALMSS.lineMap p.1 p.2 1)) ↔
            ((PCP.ALMSS.bestLineOracle f 0
                (PCP.ALMSS.lineMap p.1 p.2 1, p.2)).eval 0 ≠
              f (PCP.ALMSS.lineMap p.1 p.2 1))
          rw [PCP.ALMSS.bestLineOracle_shear f 0 p.1 p.2 1])
      _ = PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := hbase
  have hcollision :
      Probability.eventProb (fun p : (Fin m → F) × (Fin m → F) => f p.1 ≠ f p.2) ≤
        2 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := by
    calc
      Probability.eventProb (fun p : (Fin m → F) × (Fin m → F) => f p.1 ≠ f p.2) =
          Probability.eventProb endpointCollision := hpair
      _ ≤ Probability.eventProb (fun p => baseFailure p ∨ endpointFailure p) :=
        Probability.eventProb_mono hcover
      _ ≤ Probability.eventProb baseFailure + Probability.eventProb endpointFailure :=
        Probability.eventProb_or_le _ _
      _ = 2 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := by
        rw [hbase, hendpoint]
        ring
  let c := PCP.ALMSS.pluralityValue f
  let constantFn : (Fin m → F) → F := fun _ => c
  have hconstantMem : constantFn ∈ lowDegreeFns F m 0 := by
    refine ⟨MvPolynomial.C c, by simp, ?_⟩
    funext x
    simp [constantFn]
  have hcode : distToLowDegree F m 0 f ≤
      PCP.RobustLTC.relativeDistance f constantFn :=
    PCP.RobustLTC.distanceToCode_le hconstantMem
  have hdistEq : PCP.RobustLTC.relativeDistance f constantFn =
      Probability.eventProb (fun x : Fin m → F => f x ≠ c) := by
    unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
    rw [Probability.eventProb_eq_filter_card_div]
    congr 2
    apply congrArg Finset.card
    ext x
    simp [constantFn]
  have hplurality := friedlSudan_pluralityMiss_le_collision f
  calc
    distToLowDegree F m 0 f ≤ PCP.RobustLTC.relativeDistance f constantFn := hcode
    _ = Probability.eventProb (fun x : Fin m → F => f x ≠ c) := hdistEq
    _ ≤ Probability.eventProb (fun p : (Fin m → F) × (Fin m → F) => f p.1 ≠ f p.2) := by
      simpa only [c] using hplurality
    _ ≤ 2 * PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) := hcollision

/-- **The point-vs-line low-degree analysis**: "by the relevant results
in [1, 2, 17], the average of `D_ℓ(f)` taken over all lines (i.e. over `L_m`) is linearly related
to the distance of `f` from `P_{m,d}`". The improved analysis of [17] is what allows
`|F| = Ω(d)` rather than `|F| = poly(d)`.

The proof here follows Friedl--Sudan Theorem 13: iterate the plurality correction
until finite-probability granularity gives zero line failure, reconstruct with the
ALMSS line-local theorem, and telescope the correction distances.  Degree zero is
handled separately by a direct constant-line/plurality argument. -/
theorem pointVsLine_lowDegree :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ),
        C * d ≤ Fintype.card F →
        ∀ f : (Fin m → F) → F,
          c₀ * distToLowDegree F m d f ≤ Probability.avg fun ℓ : Line F m => lineDisagree d f ℓ := by
  refine ⟨1 / 16, 8192, by norm_num, by norm_num, ?_⟩
  intro F _ _ _ m d hfield f
  rw [avg_lineDisagree_eq_bestLineFailRate]
  by_cases hdzero : d = 0
  · subst d
    have hdist := friedlSudan_degreeZero_distToLowDegree_le_two_lineFailRate f
    have hfailure_nonneg :
        0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) :=
      Probability.eventProb_nonneg _
    nlinarith
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hdzero
    have hfieldNat : 8192 * d ≤ Fintype.card F := by
      exact_mod_cast hfield
    have hq : 8192 ≤ Fintype.card F := by
      calc
        8192 = 8192 * 1 := by norm_num
        _ ≤ 8192 * d := Nat.mul_le_mul_left 8192 hdpos
        _ ≤ Fintype.card F := hfieldNat
    have hd : 65 * d ≤ Fintype.card F := by
      exact (Nat.mul_le_mul_right d (by norm_num : 65 ≤ 8192)).trans hfieldNat
    have hdegree : 2 * d < Fintype.card F := by
      exact (Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 8192) hdpos).trans_le hfieldNat
    by_cases hsmall :
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16
    · have hdist := friedlSudan_distToLowDegree_le_eight_lineFailRate
        f hd hq hdegree hsmall
      have hfailure_nonneg :
          0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
        Probability.eventProb_nonneg _
      nlinarith
    · let zeroFn : (Fin m → F) → F := fun _ => 0
      have hzeroMem : zeroFn ∈ lowDegreeFns F m d := by
        refine ⟨0, by simp, ?_⟩
        funext x
        simp [zeroFn]
      have hcode : distToLowDegree F m d f ≤
          PCP.RobustLTC.relativeDistance f zeroFn :=
        PCP.RobustLTC.distanceToCode_le hzeroMem
      have hdistEq : PCP.RobustLTC.relativeDistance f zeroFn =
          PCP.ALMSS.dist f zeroFn := by
        unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance PCP.ALMSS.dist
        rw [Probability.eventProb_eq_filter_card_div]
        congr 2
        apply congrArg Finset.card
        ext x
        simp [zeroFn]
      have hdist_le_one : distToLowDegree F m d f ≤ 1 := by
        calc
          distToLowDegree F m d f ≤ PCP.RobustLTC.relativeDistance f zeroFn := hcode
          _ = PCP.ALMSS.dist f zeroFn := hdistEq
          _ ≤ 1 := Probability.eventProb_le_one _
      have hfailure_gt : 1 / 16 <
          PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
        lt_of_not_ge hsmall
      nlinarith

/-- The explicit constants established by `pointVsLine_lowDegree`, exposed for
the quantitative union bound in Lemma 3.1's second stage. -/
theorem one_sixteenth_distToLowDegree_le_avg_lineDisagree
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F)
    (f : (Fin m → F) → F) :
    (1 / 16 : ℝ) * distToLowDegree F m d f ≤
      Probability.avg fun ℓ : Line F m => lineDisagree d f ℓ := by
  rw [avg_lineDisagree_eq_bestLineFailRate]
  by_cases hdzero : d = 0
  · subst d
    have hdist := friedlSudan_degreeZero_distToLowDegree_le_two_lineFailRate f
    have hfailure_nonneg :
        0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f 0) :=
      Probability.eventProb_nonneg _
    nlinarith
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hdzero
    have hfieldNat : 8192 * d ≤ Fintype.card F := by
      exact_mod_cast hfield
    have hq : 8192 ≤ Fintype.card F := by
      calc
        8192 = 8192 * 1 := by norm_num
        _ ≤ 8192 * d := Nat.mul_le_mul_left 8192 hdpos
        _ ≤ Fintype.card F := hfieldNat
    have hd : 65 * d ≤ Fintype.card F := by
      exact (Nat.mul_le_mul_right d (by norm_num : 65 ≤ 8192)).trans hfieldNat
    have hdegree : 2 * d < Fintype.card F := by
      exact (Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 8192) hdpos).trans_le hfieldNat
    by_cases hsmall :
        PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) ≤ 1 / 16
    · have hdist := friedlSudan_distToLowDegree_le_eight_lineFailRate
        f hd hq hdegree hsmall
      have hfailure_nonneg :
          0 ≤ PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
        Probability.eventProb_nonneg _
      nlinarith
    · let zeroFn : (Fin m → F) → F := fun _ => 0
      have hzeroMem : zeroFn ∈ lowDegreeFns F m d := by
        refine ⟨0, by simp, ?_⟩
        funext x
        simp [zeroFn]
      have hcode : distToLowDegree F m d f ≤
          PCP.RobustLTC.relativeDistance f zeroFn :=
        PCP.RobustLTC.distanceToCode_le hzeroMem
      have hdistEq : PCP.RobustLTC.relativeDistance f zeroFn =
          PCP.ALMSS.dist f zeroFn := by
        unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance PCP.ALMSS.dist
        rw [Probability.eventProb_eq_filter_card_div]
        congr 2
        apply congrArg Finset.card
        ext x
        simp [zeroFn]
      have hdist_le_one : distToLowDegree F m d f ≤ 1 := by
        calc
          distToLowDegree F m d f ≤ PCP.RobustLTC.relativeDistance f zeroFn := hcode
          _ = PCP.ALMSS.dist f zeroFn := hdistEq
          _ ≤ 1 := Probability.eventProb_le_one _
      have hfailure_gt : 1 / 16 <
          PCP.ALMSS.lineFailRate f (PCP.ALMSS.bestLineOracle f d) :=
        lt_of_not_ge hsmall
      nlinarith

/-- GS Lemma 3.1's second-stage union bound, restricted to functions at a
positive distance scale `δ`.  This is the repair of the paper's invalid
mean-free `exp(-|R_m|)` union bound. -/
theorem randomLines_exists_far_low_lineDisagree_le
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ∃ f : (Fin m → F) → F,
          δ ≤ distToLowDegree F m d f ∧
          ∑ i : Fin n, lineDisagree d f (R i) <
            (1 / 32 : ℝ) * δ * (n : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
        Real.exp (-((1 / 160 : ℝ) * δ * (n : ℝ))) := by
  classical
  let bad (f : (Fin m → F) → F) (R : Fin n → Line F m) : Prop :=
    δ ≤ distToLowDegree F m d f ∧
      ∑ i : Fin n, lineDisagree d f (R i) <
        (1 / 32 : ℝ) * δ * (n : ℝ)
  let tail : ℝ := Real.exp (-((1 / 160 : ℝ) * δ * (n : ℝ)))
  have hsingle (f : (Fin m → F) → F) : Probability.eventProb (bad f) ≤ tail := by
    by_cases hf : δ ≤ distToLowDegree F m d f
    · have hfull := randomLines_lineDisagree_sum_lowerTail_le (n := n) (d := d) f
      have hmean := one_sixteenth_distToLowDegree_le_avg_lineDisagree
        (d := d) hfield f
      have hδmean : (1 / 16 : ℝ) * δ ≤
          Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) := by
        nlinarith
      have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      calc
        Probability.eventProb (bad f) ≤
            Probability.eventProb (fun R : Fin n → Line F m =>
              ∑ i : Fin n, lineDisagree d f (R i) <
                (1 / 2 : ℝ) * (n : ℝ) *
                  Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ)) := by
          apply Probability.eventProb_mono
          intro R hR
          exact hR.2.trans_le (by nlinarith)
        _ ≤ Real.exp (-((1 / 10 : ℝ) *
              Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) * (n : ℝ))) := hfull
        _ ≤ tail := by
          dsimp [tail]
          apply Real.exp_le_exp.mpr
          nlinarith
    · have hzero : Probability.eventProb (bad f) = 0 := by
        apply (Probability.eventProb_eq_zero_iff_forall_not (bad f)).2
        intro R hR
        exact hf hR.1
      rw [hzero]
      exact Real.exp_nonneg _
  change Probability.eventProb (fun R : Fin n → Line F m =>
      ∃ f : (Fin m → F) → F, bad f R) ≤
        (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) * tail
  calc
    Probability.eventProb (fun R : Fin n → Line F m =>
        ∃ f : (Fin m → F) → F, bad f R) ≤
        ∑ f : (Fin m → F) → F, Probability.eventProb (bad f) :=
      Probability.eventProb_exists_le_sum bad
    _ ≤ ∑ _f : (Fin m → F) → F, tail := by
      apply Finset.sum_le_sum
      intro f _
      exact hsingle f
    _ = (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) * tail := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      norm_cast
      simp [Fintype.card_fun]

/-! The fixed-distance version above is useful for a single threshold, but the paper's
second-stage statement keeps the distance of each function in its own Chernoff threshold. -/

/-- **GS Lemma 3.1's relative sampled-line union bound**: after
union-bounding over all functions, every function whose low-degree distance is at least
`δ` has its sampled-line disagreement average at least one thirty-second of *that function's*
distance, except with the displayed tail.  Keeping the function-dependent distance is the
paper step needed by the final `RejectsFar` statement; fixing the threshold to `δ` would only
give a constant lower bound and could not scale with the received word's code distance. -/
theorem randomLines_exists_far_relative_lineDisagree_le
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ∃ f : (Fin m → F) → F,
          δ ≤ distToLowDegree F m d f ∧
          ∑ i : Fin n, lineDisagree d f (R i) <
            (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)) ≤
      (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
        Real.exp (-((1 / 160 : ℝ) * δ * (n : ℝ))) := by
  classical
  let bad (f : (Fin m → F) → F) (R : Fin n → Line F m) : Prop :=
    δ ≤ distToLowDegree F m d f ∧
      ∑ i : Fin n, lineDisagree d f (R i) <
        (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)
  let tail : ℝ := Real.exp (-((1 / 160 : ℝ) * δ * (n : ℝ)))
  have hsingle (f : (Fin m → F) → F) : Probability.eventProb (bad f) ≤ tail := by
    by_cases hf : δ ≤ distToLowDegree F m d f
    · have hfull := randomLines_lineDisagree_sum_lowerTail_le (n := n) (d := d) f
      have hmean := one_sixteenth_distToLowDegree_le_avg_lineDisagree
        (d := d) hfield f
      have hdistNonneg : 0 ≤ distToLowDegree F m d f := by
        exact le_trans hδ hf
      have hsumThreshold (R : Fin n → Line F m) :
          (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ) ≤
            (1 / 2 : ℝ) * (n : ℝ) *
              Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) := by
        have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hscaled := mul_le_mul_of_nonneg_right hmean hnNonneg
        nlinarith
      have hdistTail :
          Real.exp (-((1 / 10 : ℝ) *
              Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) * (n : ℝ))) ≤
            Real.exp (-((1 / 160 : ℝ) *
              distToLowDegree F m d f * (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hscaled := mul_le_mul_of_nonneg_right hmean hnNonneg
        nlinarith
      have hδTail :
          Real.exp (-((1 / 160 : ℝ) *
              distToLowDegree F m d f * (n : ℝ))) ≤ tail := by
        dsimp [tail]
        apply Real.exp_le_exp.mpr
        have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hscaled := mul_le_mul_of_nonneg_right hf hnNonneg
        nlinarith
      calc
        Probability.eventProb (bad f) ≤
            Probability.eventProb (fun R : Fin n → Line F m =>
              ∑ i : Fin n, lineDisagree d f (R i) <
                (1 / 2 : ℝ) * (n : ℝ) *
                  Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ)) := by
          apply Probability.eventProb_mono
          intro R hR
          exact hR.2.trans_le (hsumThreshold R)
        _ ≤ Real.exp (-((1 / 10 : ℝ) *
              Probability.avg (fun ℓ : Line F m => lineDisagree d f ℓ) * (n : ℝ))) := hfull
        _ ≤ Real.exp (-((1 / 160 : ℝ) *
              distToLowDegree F m d f * (n : ℝ))) := hdistTail
        _ ≤ tail := hδTail
    · have hzero : Probability.eventProb (bad f) = 0 := by
        apply (Probability.eventProb_eq_zero_iff_forall_not (bad f)).2
        intro R hR
        exact hf hR.1
      rw [hzero]
      exact Real.exp_nonneg _
  change Probability.eventProb (fun R : Fin n → Line F m =>
      ∃ f : (Fin m → F) → F, bad f R) ≤
    (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) * tail
  calc
    Probability.eventProb (fun R : Fin n → Line F m =>
        ∃ f : (Fin m → F) → F, bad f R) ≤
      ∑ f : (Fin m → F) → F, Probability.eventProb (bad f) :=
      Probability.eventProb_exists_le_sum bad
    _ ≤ ∑ _f : (Fin m → F) → F, tail := by
      apply Finset.sum_le_sum
      intro f _
      exact hsingle f
    _ = (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) * tail := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      norm_cast
      simp [Fintype.card_fun]

set_option maxHeartbeats 800000 in
/-- The quantitative GS Lemma 3.1 under explicit first- and second-stage tail budgets, stated
separately from the printed asymptotic lemma.  The hypotheses are the four error budgets in the
paper's proof, each supplied by the preceding Chernoff and finite-union theorems: the first-stage
polynomial union tail, exceptional incidence mass, uncovered-point mass, and the relative
sampled-line union tail.  The conclusion retains both uncovered-point and exceptional-incidence
events alongside rejection failure, so one sampled family has soundness and distance. -/
theorem lemma3_1_of_tail_budget
    (γ : ℝ) (hγ : 0 < γ) (hn : 0 < n)
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F)
    (_hfieldSize : (Fintype.card F : ℝ) < Real.exp ((m : ℝ) ^ m))
    (hfirst :
      (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
          Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card F : ℝ) ^ m)) ≤
        1 / 2)
    (hincidence :
      ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
          Real.exp (-((1 / 10 : ℝ) *
            ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
        ((γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) ≤ γ / 3)
    (huncovered :
      (2 * Real.exp (-((1 / 10 : ℝ) *
          (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ)))) / (γ / 10) ≤ γ / 3)
    (hsampled :
      (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
          Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3) :
    Probability.eventProb (fun R : Fin n → Line F m =>
        ¬ (truncTester d R).RejectsFar (truncCodewords d R) (1 / 4096) γ ∨
          γ / 10 ≤ Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let x := ((markedAt R r).card : ℝ) / Fintype.card F
              if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
                then x else 0)) ≤ γ := by
  let ρ : ℝ := γ / 10
  let incidenceBad (R : Fin n → Line F m) : Prop :=
    ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
      Probability.avg (fun r : Fin m → F =>
        let x := ((markedAt R r).card : ℝ) / Fintype.card F
        if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
            (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
          then x else 0)
  let uncoveredBad (R : Fin n → Line F m) : Prop :=
    ρ ≤ Probability.avg (fun r : Fin m → F =>
      if (markedAt R r).Nonempty then (0 : ℝ) else 1)
  let sampledBad (R : Fin n → Line F m) : Prop :=
    ∃ f : (Fin m → F) → F,
      γ ≤ distToLowDegree F m d f ∧
        ∑ i : Fin n, lineDisagree d f (R i) <
          (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hIncidenceProb : Probability.eventProb incidenceBad ≤ γ / 3 := by
    dsimp [incidenceBad]
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let x := ((markedAt R r).card : ℝ) / Fintype.card F
              if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
                then x else 0)) ≤
          ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
            Real.exp (-((1 / 10 : ℝ) *
              ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
            (ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :=
        randomLines_exceptionalIncidenceMass_tail_le (n := n) ρ hρ hn
      _ ≤ γ / 3 := by
        simpa [ρ] using hincidence
  have hUncoveredProb : Probability.eventProb uncoveredBad ≤ γ / 3 := by
    dsimp [uncoveredBad]
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ρ ≤ Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1)) ≤
          (2 * Real.exp (-((1 / 10 : ℝ) *
            (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ)))) / ρ :=
        randomLines_uncoveredPointMass_tail_le (n := n) ρ hρ hn
      _ ≤ γ / 3 := by
        simpa [ρ] using huncovered
  have hSampleProb : Probability.eventProb sampledBad ≤ γ / 3 := by
    dsimp [sampledBad]
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          ∃ f : (Fin m → F) → F,
            γ ≤ distToLowDegree F m d f ∧
              ∑ i : Fin n, lineDisagree d f (R i) <
                (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)) ≤
          (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
            Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) :=
        randomLines_exists_far_relative_lineDisagree_le (n := n) (d := d)
          γ hγ.le hfield
      _ ≤ γ / 3 := hsampled
  have hbadProb :
      Probability.eventProb (fun R : Fin n → Line F m =>
        incidenceBad R ∨ uncoveredBad R ∨ sampledBad R) ≤ γ := by
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          incidenceBad R ∨ uncoveredBad R ∨ sampledBad R) ≤
          Probability.eventProb incidenceBad +
            Probability.eventProb (fun R => uncoveredBad R ∨ sampledBad R) :=
        Probability.eventProb_or_le _ _
      _ ≤ Probability.eventProb incidenceBad +
            (Probability.eventProb uncoveredBad + Probability.eventProb sampledBad) := by
        gcongr
        exact Probability.eventProb_or_le _ _
      _ ≤ γ / 3 + (γ / 3 + γ / 3) := by
        gcongr
      _ ≤ γ := by linarith
  have hfieldNat : 8192 * d ≤ Fintype.card F := by
    exact_mod_cast hfield
  have hdF : d ≤ Fintype.card F := by omega
  have hqpos : (0 : ℝ) < Fintype.card F := by positivity
  have hratio : (d : ℝ) / Fintype.card F ≤ 1 / 8192 := by
    apply (div_le_iff₀ hqpos).2
    nlinarith [hfield]
  have hfactor : (1 / 2 : ℝ) ≤ 1 - (d : ℝ) / Fintype.card F := by
    nlinarith [hratio]
  have hgoodReject (R : Fin n → Line F m)
      (hR : ¬ (incidenceBad R ∨ uncoveredBad R ∨ sampledBad R)) :
      (truncTester d R).RejectsFar (truncCodewords d R) (1 / 4096) γ := by
    have hincGood : ¬ incidenceBad R := by
      intro h
      exact hR (Or.inl h)
    have huncoveredGood : ¬ uncoveredBad R := by
      intro h
      exact hR (Or.inr (Or.inl h))
    have hsampleGood : ¬ sampledBad R := by
      intro h
      exact hR (Or.inr (Or.inr h))
    have hIncidence :
        Probability.avg (fun r : Fin m → F =>
          let x := ((markedAt R r).card : ℝ) / Fintype.card F
          if x < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < x
            then x else 0) ≤
          ρ * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
      apply le_of_not_ge
      intro hbad
      apply hincGood
      exact hbad
    have hUncovered :
        Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ ρ := by
      apply le_of_not_ge
      intro hbad
      apply huncoveredGood
      exact hbad
    intro w
    let D : ℝ := PCP.RobustLTC.distanceToCode (truncCodewords d R) w
    have hDnonneg : 0 ≤ D := by
      dsimp [D]
      exact PCP.RobustLTC.distanceToCode_nonneg _ _
    change (1 / 4096 : ℝ) * D - γ ≤ (truncTester d R).rejProb w
    by_cases hsmall : D ≤ 4096 * γ
    · have hrej : 0 ≤ (truncTester d R).rejProb w := Probability.eventProb_nonneg _
      nlinarith
    · have hDlarge : 4096 * γ < D := lt_of_not_ge hsmall
      let δ : ℝ := (1 / 2 : ℝ) * (2 / 3 : ℝ) *
        ((1 - (d : ℝ) / Fintype.card F) * D - ρ)
      have hAD :
          (1 / 2 : ℝ) * D ≤ (1 - (d : ℝ) / Fintype.card F) * D := by
        exact mul_le_mul_of_nonneg_right hfactor hDnonneg
      have hgap : 3 * γ ≤
          (1 - (d : ℝ) / Fintype.card F) * D - ρ := by
        dsimp [ρ]
        nlinarith [hAD, hDlarge]
      have hgap₁ : γ ≤
          (1 - (d : ℝ) / Fintype.card F) * D - ρ := by
        nlinarith [hgap]
      have hδfloor : γ ≤ δ := by
        dsimp [δ]
        nlinarith [hgap]
      have hδ : 0 ≤ δ := hγ.le.trans hδfloor
      have hρD : ρ ≤ D / 4 := by
        dsimp [ρ]
        nlinarith [hDlarge, hγ]
      have hADgap : D / 4 ≤
          (1 - (d : ℝ) / Fintype.card F) * D - ρ := by
        nlinarith [hAD, hρD]
      have hδD : D / 12 ≤ δ := by
        dsimp [δ]
        nlinarith [hADgap]
      have hclose₀ :=
        pointFirstRandomFn_distToLowDegree_lowerTail_le_of_exceptionalIncidenceMass
          (R := R) ρ hn hdF w hIncidence
      have htailCompare :
          (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
              Real.exp (-((1 / 10 : ℝ) * ((2 / 3 : ℝ) *
                ((1 - (d : ℝ) / Fintype.card F) * D - ρ)) *
                (Fintype.card (Fin m → F) : ℝ))) ≤
            (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
              Real.exp (-((1 / 15 : ℝ) * γ *
                (Fintype.card F : ℝ) ^ m)) := by
        have hcardFn : (Fintype.card (Fin m → F) : ℝ) =
            (Fintype.card F : ℝ) ^ m := by
          simp [Fintype.card_fun]
        rw [hcardFn]
        have hqpowNonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by positivity
        have hscaled : γ * (Fintype.card F : ℝ) ^ m ≤
            ((1 - (d : ℝ) / Fintype.card F) * D - ρ) *
              (Fintype.card F : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hgap₁ hqpowNonneg
        have hexp :
            Real.exp (-((1 / 10 : ℝ) * ((2 / 3 : ℝ) *
                ((1 - (d : ℝ) / Fintype.card F) * D - ρ)) *
                (Fintype.card (Fin m → F) : ℝ))) ≤
              Real.exp (-((1 / 15 : ℝ) * γ *
                (Fintype.card F : ℝ) ^ m)) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hscaled]
        simpa [hcardFn] using mul_le_mul_of_nonneg_left hexp (by positivity)
      have hclose :
          Probability.eventProb (fun σ : CoveredPointChoice R =>
            distToLowDegree F m d (pointFirstRandomFn R w σ) < δ) ≤ 1 / 2 := by
        have hclose' := hclose₀.trans (htailCompare.trans hfirst)
        simpa [D, δ] using hclose'
      have hsampleDelta : ∀ f : (Fin m → F) → F,
          δ ≤ distToLowDegree F m d f →
            (1 / 32 : ℝ) * δ ≤
              Probability.avg (fun i : Fin n => lineDisagree d f (R i)) := by
        intro f hf
        have hfgamma : γ ≤ distToLowDegree F m d f := hδfloor.trans hf
        have hnot : ¬ (∑ i : Fin n, lineDisagree d f (R i) <
            (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ)) := by
          intro hsum
          apply hsampleGood
          exact ⟨f, hfgamma, hsum⟩
        have hsumge :
            (1 / 32 : ℝ) * distToLowDegree F m d f * (n : ℝ) ≤
              ∑ i : Fin n, lineDisagree d f (R i) := le_of_not_gt hnot
        have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
        have havg :
            (1 / 32 : ℝ) * distToLowDegree F m d f ≤
              Probability.avg (fun i : Fin n => lineDisagree d f (R i)) := by
          rw [Probability.avg_fin_eq_sum_div]
          exact (le_div_iff₀ hnreal).2 hsumge
        have hdist : 0 ≤ distToLowDegree F m d f := by
          exact PCP.RobustLTC.distanceToCode_nonneg _ _
        nlinarith
      have hdet := pointFirstTruncTester_rejProb_lower_bound_of_twoStage
        (R := R) ρ (1 / 2 : ℝ) δ hn w hδ hIncidence hclose hsampleDelta
      have htarget :
          (1 / 4096 : ℝ) * D - γ ≤
            (1 / 48 : ℝ) * δ * (1 - (1 / 2 : ℝ)) -
              (2 / 3 : ℝ) * ρ -
                Probability.avg (fun r : Fin m → F =>
                  if (markedAt R r).Nonempty then (0 : ℝ) else 1) := by
        have hUncovered' :
            Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 := by
          simpa [ρ] using hUncovered
        dsimp [ρ]
        nlinarith [hδD, hUncovered', hγ]
      have hdet' :
          (1 / 48 : ℝ) * δ * (1 - (1 / 2 : ℝ)) -
              (2 / 3 : ℝ) * ρ -
                Probability.avg (fun r : Fin m → F =>
                  if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤
            (truncTester d R).rejProb w := by
        simpa only [truncTester] using hdet
      exact htarget.trans hdet'
  apply (Probability.eventProb_mono ?_).trans hbadProb
  intro R hR
  rcases hR with hreject | huncoveredR | hincidenceR
  · by_contra hgood
    exact hreject (hgoodReject R hgood)
  · exact Or.inr (Or.inl (by simpa [uncoveredBad, ρ] using huncoveredR))
  · exact Or.inl (by simpa [incidenceBad, ρ] using hincidenceR)

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1**, in the finite-rate form justified by its proof sketch.

GS states the result asymptotically as `Ω(ε) - o(1)` for a `1 - o(1)` fraction of line
families.  The four displayed tail budgets below are the explicit finite version of those two
`o(1)` terms: first-stage polynomial union, exceptional incidence, uncovered points, and the
relative sampled-line union.  A version assuming only
`n ≥ C * |F|^m * log |F| / γ` would claim more than the printed proof supplies, because that
hypothesis does not control the function-dependent distance in the second-stage Chernoff
threshold. -/
theorem lemma3_1 :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (m d n : ℕ) (γ : ℝ), 0 < γ →
        C * d ≤ Fintype.card F →
        (Fintype.card F : ℝ) < Real.exp ((m : ℝ) ^ m) →
        0 < n →
        (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
            Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card F : ℝ) ^ m)) ≤ 1 / 2 →
        ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
            Real.exp (-((1 / 10 : ℝ) *
              ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
          ((γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) ≤ γ / 3 →
        (2 * Real.exp (-((1 / 10 : ℝ) *
            (1 / (Fintype.card F : ℝ) ^ m) * (n : ℝ)))) / (γ / 10) ≤ γ / 3 →
        (Fintype.card F : ℝ) ^ (Fintype.card F ^ m) *
            Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3 →
        Probability.eventProb (fun R : Fin n → Line F m =>
            ¬ (truncTester d R).RejectsFar (truncCodewords d R) c₀ γ) ≤ γ := by
  refine ⟨1 / 4096, 8192, by norm_num, by norm_num, ?_⟩
  intro F _ _ _ m d n γ hγ hfield hfieldSize hn hfirst hincidence huncovered hsampled
  refine (Probability.eventProb_mono ?_).trans
    (lemma3_1_of_tail_budget γ hγ hn hfield hfieldSize hfirst
      hincidence huncovered hsampled)
  intro R hreject
  exact Or.inl hreject

/-! ### Fixed-parameter eventual form of Lemma 3.1 -/

/-- For fixed `F,m,d,γ`, the three `n`-dependent tail budgets in Lemma 3.1 eventually hold.

This is the asymptotic form supplied by the displayed finite proof: the
first-stage polynomial-union budget is assumed, while the incidence, uncovered-point, and
sampled-line union tails vanish as the number of sampled lines tends to infinity. The conclusion
is an additive-slack `RejectsFar` statement; it does not identify this fixed
parameter limit with the exact finite `LocallyTestable` predicate or assert the separate
`O(|F|^m log |F|)` rate. -/
theorem lemma3_1_eventually_in_lineCount
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hfield : (8192 : ℝ) * d ≤ Fintype.card F)
    (hfieldSize : (Fintype.card F : ℝ) < Real.exp ((m : ℝ) ^ m))
    (hfirst : (Fintype.card F : ℝ) ^ Nat.choose (m + d) d *
        Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card F : ℝ) ^ m)) ≤ 1 / 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Probability.eventProb (fun R : Fin n → Line F m =>
        ¬ (truncTester d R).RejectsFar (truncCodewords d R) (1 / 4096) γ) ≤ γ := by
  let qR : ℝ := Fintype.card F
  let qM : ℝ := qR ^ m
  have hqR : 0 < qR := by
    dsimp [qR]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hqM : 0 < qM := by
    dsimp [qM]
    positivity
  let x : ℕ → ℝ := fun n => (n : ℝ) / qM
  let incidence : ℕ → ℝ := fun n =>
    ((2 * x n + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x n))) /
      ((γ / 10) * x n)
  let uncovered : ℕ → ℝ := fun n =>
    (2 * Real.exp (-((1 / 10 : ℝ) * (1 / qM) * (n : ℝ)))) / (γ / 10)
  let sampled : ℕ → ℝ := fun n =>
    qR ^ (Fintype.card F ^ m) * Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ)))
  have hx : Filter.Tendsto x Filter.atTop Filter.atTop := by
    dsimp [x]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hqM
  have hnegX : Filter.Tendsto (fun z : ℝ => -(1 / 10 : ℝ) * z)
      Filter.atTop Filter.atBot := by
    have hC : -(1 / 10 : ℝ) < 0 := by
      exact neg_lt_zero.mpr (by positivity)
    simpa only [Function.id_def] using
      (Filter.Tendsto.neg_mul_atTop (C := -(1 / 10 : ℝ)) hC
        (tendsto_const_nhds :
          Filter.Tendsto (fun _ : ℝ => -(1 / 10 : ℝ))
            Filter.atTop (nhds (-(1 / 10 : ℝ))))
        Filter.tendsto_id)
  have hexpX : Filter.Tendsto
      (fun n : ℕ => Real.exp (-((1 / 10 : ℝ) * x n)))
      Filter.atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (hnegX.comp hx)
    simpa [Function.comp_def] using h
  have hincidence : Filter.Tendsto incidence Filter.atTop (𝓝 0) := by
    have hfactor : Filter.Tendsto
        (fun n : ℕ => (2 + (5 / 2 : ℝ) / x n) *
          Real.exp (-((1 / 10 : ℝ) * x n))) Filter.atTop (𝓝 0) := by
      have hleft : Filter.Tendsto (fun n : ℕ => 2 + (5 / 2 : ℝ) / x n)
          Filter.atTop (𝓝 2) := by
        have hdiv : Filter.Tendsto (fun n : ℕ => (5 / 2 : ℝ) / x n)
            Filter.atTop (𝓝 0) := by
          exact (tendsto_const_nhds (x := (5 / 2 : ℝ))).div_atTop hx
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).add hdiv
      simpa only [mul_zero] using hleft.mul hexpX
    have hscaled : Filter.Tendsto
        (fun n : ℕ => (10 / γ) *
          ((2 + (5 / 2 : ℝ) / x n) *
            Real.exp (-((1 / 10 : ℝ) * x n))))
        Filter.atTop (𝓝 0) := by
      simpa using hfactor.const_mul (10 / γ)
    apply Filter.Tendsto.congr' ?_ hscaled
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hxn : 0 < x n := by
      dsimp [x]
      exact div_pos hnR hqM
    dsimp [incidence]
    field_simp [hxn.ne', hγ.ne']
  have hexpN : Filter.Tendsto
      (fun n : ℕ => Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))))
      Filter.atTop (𝓝 0) := by
    have hnegN : Filter.Tendsto
        (fun n : ℕ => -((1 / 160 : ℝ) * γ) * (n : ℝ))
        Filter.atTop Filter.atBot := by
      have hC : -((1 / 160 : ℝ) * γ) < 0 := by
        exact neg_lt_zero.mpr (by positivity)
      simpa only [Function.id_def] using
        (Filter.Tendsto.neg_mul_atTop (C := -((1 / 160 : ℝ) * γ)) hC
          (tendsto_const_nhds :
            Filter.Tendsto (fun _ : ℕ => -((1 / 160 : ℝ) * γ))
              Filter.atTop (nhds (-((1 / 160 : ℝ) * γ))))
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hnegN' : Filter.Tendsto
        (fun n : ℕ => -((1 / 160 : ℝ) * γ * (n : ℝ)))
        Filter.atTop Filter.atBot := by
      convert hnegN using 1 <;> ring
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hnegN'
  have huncovered : Filter.Tendsto uncovered Filter.atTop (𝓝 0) := by
    have hscaled : Filter.Tendsto
        (fun n : ℕ => (2 / (γ / 10)) *
          Real.exp (-((1 / 10 : ℝ) * x n))) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hexpX.const_mul (2 / (γ / 10))
    apply Filter.Tendsto.congr' ?_ hscaled
    filter_upwards [] with n
    dsimp [uncovered, x]
    have harg : -((1 / 10 : ℝ) * (1 / qM) * (n : ℝ)) =
        -((1 / 10 : ℝ) * ((n : ℝ) / qM)) := by ring
    rw [harg]
    ring
  have hsampled : Filter.Tendsto sampled Filter.atTop (𝓝 0) := by
    have hscaled : Filter.Tendsto
        (fun n : ℕ => qR ^ (Fintype.card F ^ m) *
          Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))))
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using hexpN.const_mul (qR ^ (Fintype.card F ^ m))
    simpa [sampled] using hscaled
  have hi : ∀ᶠ n : ℕ in Filter.atTop, incidence n < γ / 3 :=
    hincidence.eventually (Iio_mem_nhds (by linarith))
  have hu : ∀ᶠ n : ℕ in Filter.atTop, uncovered n < γ / 3 :=
    huncovered.eventually (Iio_mem_nhds (by linarith))
  have hs : ∀ᶠ n : ℕ in Filter.atTop, sampled n < γ / 3 :=
    hsampled.eventually (Iio_mem_nhds (by linarith))
  have hn : ∀ᶠ n : ℕ in Filter.atTop, 0 < n :=
    Filter.eventually_gt_atTop 0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hi.and (hu.and (hs.and hn)))
  refine ⟨N, ?_⟩
  intro n hnN
  have htails := hN n hnN
  obtain ⟨hiN, huN, hsN, hnNpos⟩ := htails
  refine (Probability.eventProb_mono ?_).trans
    (lemma3_1_of_tail_budget γ hγ hnNpos (by simpa [qR] using hfield)
      (by simpa [qR] using hfieldSize) hfirst
      (by simpa [incidence, x, qM, qR] using hiN.le)
      (by simpa [uncovered, qM, qR] using huN.le)
      (by simpa [sampled, qM, qR] using hsN.le))
  intro R hreject
  exact Or.inl hreject

/-- Eventually, a prime field in the corrected parameter-one window admits a line family
whose truncated tester has the additive-slack soundness conclusion of GS Lemma 3.1.

The prime proof is bound before the `letI` so the dependent `ZMod q` field structure is
available in the witness type. -/
theorem eventually_primeField_parameter_one_good_truncTester (γ : ℝ) (hγ : 0 < γ)
    (hγ1 : γ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
        letI : Fact (Nat.Prime q) := ⟨hqprime⟩
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∃ R : Fin n → Line (ZMod q) m,
              (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  filter_upwards [eventually_primeField_parameter_one,
    eventually_firstStageBudget_parameter_one γ hγ,
    Filter.eventually_ge_atTop 2] with m hprime hfirst hm2
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize⟩ := hprime
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤ Fintype.card (ZMod q) := by
    simpa [ZMod.card] using (show (8192 : ℝ) * (m ^ m : ℕ) ≤ q by
      exact_mod_cast hqLower)
  have hfieldSize : (Fintype.card (ZMod q) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    simpa [ZMod.card] using hqSize
  have hfirst' : (Fintype.card (ZMod q) : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
      Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card (ZMod q) : ℝ) ^ m)) ≤ 1 / 2 := by
    simpa [ZMod.card] using hfirst q hm2 hqLower hqUpper
  obtain ⟨N, hN⟩ := lemma3_1_eventually_in_lineCount (ZMod q) m (m ^ m) γ hγ
    hfield hfieldSize hfirst'
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, N, ?_⟩
  intro n hnN
  have hbad := hN n hnN
  by_contra hnone
  push Not at hnone
  have hgoodZero : Probability.eventProb (fun R : Fin n → Line (ZMod q) m =>
      (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ) = 0 :=
    (Probability.eventProb_eq_zero_iff_forall_not _).2 hnone
  have hbadOne := Probability.eventProb_not_eq_one_sub
    (fun R : Fin n → Line (ZMod q) m =>
      (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ)
  rw [hgoodZero, sub_zero] at hbadOne
  rw [hbadOne] at hbad
  linarith

/-! ### Lemma 3.1 at the paper's line-count scale -/

/-- The categorywise finite-tail calculation at the paper's line-count scale, over an arbitrary
finite field.  The hypotheses retain the first-stage polynomial-union budget and the two exact
cardinality thresholds used to discharge the line-collision, uncovered-query, and sampled-word
categories of GS Lemma 3.1. -/
theorem paperScale_good_truncTester_of_card_bounds (γ : ℝ) (hγ : 0 < γ)
    (hγ34 : γ < 3 / 4)
    (m : ℕ)
    (hqLarge : (135 / γ ^ 2 : ℝ) ≤ Fintype.card F)
    (hqExp : Real.exp (γ / 320) ≤ Fintype.card F)
    (hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤ Fintype.card F)
    (hfieldSize : (Fintype.card F : ℝ) < Real.exp ((m : ℝ) ^ m))
    (hfirst :
      (Fintype.card F : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
          Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card F : ℝ) ^ m)) ≤ 1 / 2) :
    ∃ n : ℕ, 0 < n ∧
      truncLength (320 / γ) (Fintype.card F) m ≤ (n : ℝ) ∧
      (n : ℝ) ≤ truncLength (320 / γ) (Fintype.card F) m + 1 ∧
      ∃ R : Fin n → Line F m,
        (truncTester (d := m ^ m) R).RejectsFar
            (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∧
          Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
          Probability.avg (fun r : Fin m → F =>
            let z := ((markedAt R r).card : ℝ) / Fintype.card F
            if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
              then z else 0) ≤
            (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
  let q : ℕ := Fintype.card F
  have hqTwo : (2 : ℝ) ≤ (q : ℝ) := by
    have htwo : (2 : ℝ) ≤ 135 / γ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
      have hγsq : γ ^ 2 ≤ γ := by nlinarith [hγ, hγ34]
      nlinarith [hγsq]
    exact htwo.trans (by simpa [q] using hqLarge)
  have hlogq : γ / 320 ≤ Real.log (q : ℝ) := by
    have hmono := Real.log_le_log (Real.exp_pos (γ / 320))
      (by simpa [q] using hqExp)
    simpa using hmono
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCten : (1 : ℝ) ≤ C / 10 := by
    dsimp [C]
    have h : (1 : ℝ) ≤ 32 / γ := by
      apply (le_div_iff₀ hγ).mpr
      nlinarith [hγ34]
    calc
      (1 : ℝ) ≤ 32 / γ := h
      _ = (320 / γ) / 10 := by ring
  have hCLog : (1 : ℝ) ≤ C * Real.log (q : ℝ) := by
    calc
      (1 : ℝ) = C * (γ / 320) := by
        dsimp [C]
        field_simp
      _ ≤ C * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogq hC.le
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hqTwo
  have hqMpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  let n : ℕ := ⌈truncLength C q m⌉₊
  have htruncPos : 0 < truncLength C q m := by
    unfold truncLength
    exact mul_pos (mul_pos hC hqMpos) (by linarith [hlogq])
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.ceil_pos.mpr htruncPos
  have hnLower : truncLength C q m ≤ (n : ℝ) := by
    dsimp [n]
    exact Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ truncLength C q m + 1 := by
    dsimp [n]
    exact (Nat.ceil_lt_add_one htruncPos.le).le
  let x : ℝ := (n : ℝ) / (q : ℝ) ^ m
  have hxLower : C * Real.log (q : ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hqMpos).mpr
    calc
      C * Real.log (q : ℝ) * (q : ℝ) ^ m = truncLength C q m := by
        unfold truncLength
        ring
      _ ≤ (n : ℝ) := hnLower
  have hxOne : (1 : ℝ) ≤ x := hCLog.trans hxLower
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hxOne
  have hscaled : Real.log (q : ℝ) ≤ x / 10 := by
    have hCLogTen : Real.log (q : ℝ) ≤ (C / 10) * Real.log (q : ℝ) :=
      by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hCten (le_of_lt (by linarith [hlogq])))
    have hxscaled : (C / 10) * Real.log (q : ℝ) ≤ x / 10 := by
      nlinarith [hxLower]
    exact hCLogTen.trans hxscaled
  have hexpNeg : Real.exp (-x / 10) ≤ (q : ℝ)⁻¹ := by
    have harg : -x / 10 ≤ -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-x / 10) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr harg
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
  have hinvQ : (q : ℝ)⁻¹ ≤ γ ^ 2 / 135 := by
    calc
      (q : ℝ)⁻¹ = 1 / (q : ℝ) := by simp [one_div]
      _ ≤ 1 / (135 / γ ^ 2) :=
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 135 / γ ^ 2)
          (by simpa [q] using hqLarge)
      _ = γ ^ 2 / 135 := by field_simp
  have hincidence :
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
          ((γ / 10) * x) ≤ γ / 3 := by
    have hratio : (2 * x + 5 / 2) / x ≤ (9 / 2 : ℝ) := by
      apply (div_le_iff₀ hxpos).mpr
      nlinarith [hxOne]
    have hrewrite :
        ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := by
      field_simp [hγ.ne', hxpos.ne']
    calc
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := hrewrite
      _ ≤ (10 / γ) * (9 / 2) * Real.exp (-x / 10) := by
        gcongr
      _ = (45 / γ) * Real.exp (-x / 10) := by ring
      _ ≤ (45 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (45 / γ) * (q : ℝ)⁻¹ ≤ (45 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ = γ / 3 := by field_simp; ring
  have huncovered :
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
          (γ / 10) ≤ γ / 3 := by
    have hrewrite :
        (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := by
      dsimp [x]
      field_simp [hγ.ne', hqMpos.ne']
      ring
    calc
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := hrewrite
      _ ≤ (20 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (20 / γ) * (q : ℝ)⁻¹ ≤ (20 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ ≤ γ / 3 := by
            have hcoef : (20 : ℝ) / 135 ≤ 1 / 3 := by norm_num
            calc
              (20 / γ) * (γ ^ 2 / 135) = (20 / 135) * γ := by
                field_simp [hγ.ne']
              _ ≤ (1 / 3) * γ := mul_le_mul_of_nonneg_right hcoef hγ.le
              _ = γ / 3 := by ring
  have hsampled :
      (q : ℝ) ^ (q ^ m) * Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3 := by
    have hqpowExp : (q : ℝ) ^ (q ^ m) =
        Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
      congr 1
      ring
    have hnSample : (q ^ m : ℕ) * Real.log (q : ℝ) ≤
        (1 / 160 : ℝ) * γ * (n : ℝ) - Real.log (q : ℝ) := by
      have hqmOne : (1 : ℝ) ≤ (q : ℝ) ^ m := by
        have hqOne : (1 : ℝ) ≤ (q : ℝ) := by linarith [hqTwo]
        exact (one_le_pow₀ hqOne : (1 : ℝ) ≤ (q : ℝ) ^ m)
      have hqmlog : Real.log (q : ℝ) ≤ (q ^ m : ℕ) * Real.log (q : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := by
          linarith [hlogq, hγ]
        have hqlog := mul_le_mul_of_nonneg_right hqmOne hlogqNonneg
        simpa only [one_mul, hcast] using hqlog
      have hnC : C * (q : ℝ) ^ m * Real.log (q : ℝ) ≤ (n : ℝ) := by
        simpa [truncLength] using hnLower
      have hgammaC : (2 : ℝ) = (1 / 160 : ℝ) * γ * C := by
        dsimp [C]
        field_simp
        norm_num
      have hmain : (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        calc
          (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) =
              (1 / 160 : ℝ) * γ *
                (C * (q : ℝ) ^ m * Real.log (q : ℝ)) := by
                rw [hgammaC]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hnC (by positivity)
      have hmain' : (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        calc
          (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) =
              (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) := by
                rw [hcast]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) := hmain
      have hsum : (q ^ m : ℕ) * Real.log (q : ℝ) + Real.log (q : ℝ) ≤
          2 * ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
        nlinarith [hqmlog]
      have hsum' := hsum.trans hmain'
      linarith
    rw [hqpowExp, ← Real.exp_add]
    have hwhole :
        (q ^ m : ℕ) * Real.log (q : ℝ) -
            (1 / 160 : ℝ) * γ * (n : ℝ) ≤ -Real.log (q : ℝ) := by
      linarith
    calc
      Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ) -
          (1 / 160 : ℝ) * γ * (n : ℝ)) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr hwhole
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
      _ ≤ γ ^ 2 / 135 := hinvQ
      _ ≤ γ / 3 := by nlinarith [hγ]
  have hbadJoint := lemma3_1_of_tail_budget
    (F := F) (m := m) (d := m ^ m) (n := n)
    γ hγ hnpos hfield hfieldSize hfirst
      (by simpa [q, x] using hincidence)
      (by simpa [q] using huncovered)
      (by simpa [q] using hsampled)
  have hIncidenceProb :
      Probability.eventProb (fun R : Fin n → Line F m =>
        (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
          Probability.avg (fun r : Fin m → F =>
            let z := ((markedAt R r).card : ℝ) / Fintype.card F
            if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
              then z else 0)) ≤ γ / 3 := by
    calc
      Probability.eventProb (fun R : Fin n → Line F m =>
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0)) ≤
          ((2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) + 5 / 2) *
              Real.exp (-((1 / 10 : ℝ) *
                ((n : ℝ) / (Fintype.card F : ℝ) ^ m)))) /
            ((γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) :=
        randomLines_exceptionalIncidenceMass_tail_le
          (n := n) (γ / 10) (by positivity) hnpos
      _ ≤ γ / 3 := by simpa [q] using hincidence
  have hbadAll :
      Probability.eventProb (fun R : Fin n → Line F m =>
        (¬ (truncTester (d := m ^ m) R).RejectsFar
              (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
            γ / 10 ≤ Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then (0 : ℝ) else 1)) ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0)) ≤ γ + γ / 3 := by
    calc
      _ ≤ Probability.eventProb (fun R : Fin n → Line F m =>
            ¬ (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
              γ / 10 ≤ Probability.avg (fun r : Fin m → F =>
                if (markedAt R r).Nonempty then (0 : ℝ) else 1)) +
          Probability.eventProb (fun R : Fin n → Line F m =>
            (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
              Probability.avg (fun r : Fin m → F =>
                let z := ((markedAt R r).card : ℝ) / Fintype.card F
                if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                    (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                  then z else 0)) := Probability.eventProb_or_le _ _
      _ ≤ γ + γ / 3 := by
        apply add_le_add ?_ hIncidenceProb
        refine (Probability.eventProb_mono ?_).trans hbadJoint
        intro R hR
        exact hR.elim Or.inl (fun hU => Or.inr (Or.inl hU))
  have hgood : ∃ R : Fin n → Line F m,
      (truncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∧
        Probability.avg (fun r : Fin m → F =>
          if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
        Probability.avg (fun r : Fin m → F =>
          let z := ((markedAt R r).card : ℝ) / Fintype.card F
          if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
              (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
            then z else 0) ≤
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) := by
    by_contra hnone
    have hbadSure : ∀ R : Fin n → Line F m,
        (¬ (truncTester (d := m ^ m) R).RejectsFar
              (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
            γ / 10 ≤ Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then (0 : ℝ) else 1)) ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0) := by
      intro R
      by_cases hR : (truncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ
      · by_cases hcoverage : Probability.avg (fun r : Fin m → F =>
            if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10
        · by_cases hregular : Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0) ≤
              (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)
          · exact False.elim (hnone ⟨R, hR, hcoverage, hregular⟩)
          · exact Or.inr (le_of_not_ge hregular)
        · exact Or.inl (Or.inr (le_of_not_ge hcoverage))
      · exact Or.inl (Or.inl hR)
    have hbadOne : Probability.eventProb (fun R : Fin n → Line F m =>
        (¬ (truncTester (d := m ^ m) R).RejectsFar
              (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
            γ / 10 ≤ Probability.avg (fun r : Fin m → F =>
              if (markedAt R r).Nonempty then (0 : ℝ) else 1)) ∨
          (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
            Probability.avg (fun r : Fin m → F =>
              let z := ((markedAt R r).card : ℝ) / Fintype.card F
              if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                  (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                then z else 0)) = 1 := by
      calc
        Probability.eventProb (fun R : Fin n → Line F m =>
            (¬ (truncTester (d := m ^ m) R).RejectsFar
                  (truncCodewords (d := m ^ m) R) (1 / 4096) γ ∨
                γ / 10 ≤ Probability.avg (fun r : Fin m → F =>
                  if (markedAt R r).Nonempty then (0 : ℝ) else 1)) ∨
              (γ / 10) * ((n : ℝ) / (Fintype.card F : ℝ) ^ m) ≤
                Probability.avg (fun r : Fin m → F =>
                  let z := ((markedAt R r).card : ℝ) / Fintype.card F
                  if z < (1 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m ∨
                      (3 / 2 : ℝ) * (n : ℝ) / (Fintype.card F : ℝ) ^ m < z
                    then z else 0)) =
            Probability.eventProb (fun _R : Fin n → Line F m => True) := by
              apply congrArg Probability.eventProb
              funext R
              apply propext
              simp only [iff_true]
              exact hbadSure R
        _ = 1 := by simp [Probability.eventProb_const, Probability.propIndicator]
    rw [hbadOne] at hbadAll
    nlinarith [hγ34]
  refine ⟨n, hnpos, ?_, ?_, hgood⟩
  · simpa [C, q] using hnLower
  · simpa [C, q] using hnUpper

/-- The GS parameter-one choice at the paper's line-count scale, in the additive-slack
form given by `lemma3_1`.  The ceiling is selected explicitly so all four finite tail
budgets are discharged before the good line family is extracted. -/
theorem eventually_primeField_parameter_one_paperScale_good_truncTester (γ : ℝ) (hγ : 0 < γ)
    (hγ1 : γ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
        letI : Fact (Nat.Prime q) := ⟨hqprime⟩
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ n : ℕ, 0 < n ∧
            truncLength (320 / γ) q m ≤ (n : ℝ) ∧
            (n : ℝ) ≤ truncLength (320 / γ) q m + 1 ∧
            ∃ R : Fin n → Line (ZMod q) m,
              (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  let Q₁ : ℕ := ⌈(135 / γ ^ 2 : ℝ)⌉₊
  let Q₂ : ℕ := ⌈Real.exp (γ / 320)⌉₊
  let Q : ℕ := max Q₁ Q₂
  have hQ₁ : (135 / γ ^ 2 : ℝ) ≤ (Q₁ : ℝ) := by
    dsimp [Q₁]
    exact Nat.le_ceil _
  have hQ₂ : Real.exp (γ / 320) ≤ (Q₂ : ℝ) := by
    dsimp [Q₂]
    exact Nat.le_ceil _
  filter_upwards [eventually_primeField_parameter_one,
    eventually_firstStageBudget_parameter_one γ hγ,
    Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop Q] with
      m hprime hfirst hm2 hmQ
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize⟩ := hprime
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.one_le_of_lt hm2)
  have hmlepow : (m : ℝ) ≤ (m : ℝ) ^ m := by
    calc
      (m : ℝ) = (m : ℝ) ^ 1 := by simp
      _ ≤ (m : ℝ) ^ m := pow_le_pow_right₀ hm1R (by omega)
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hQq : (Q : ℝ) ≤ (q : ℝ) := by
    have hQm : (Q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmQ
    have hscale : (m : ℝ) ^ m ≤ (8192 : ℝ) * (m : ℝ) ^ m := by
      calc
        (m : ℝ) ^ m = 1 * (m : ℝ) ^ m := by ring
        _ ≤ (8192 : ℝ) * (m : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact hQm.trans (hmlepow.trans (hscale.trans hqLowerR))
  have hQ₁q : (Q₁ : ℝ) ≤ (q : ℝ) := by
    have hQ₁Q : Q₁ ≤ Q := by
      dsimp [Q]
      exact le_max_left _ _
    have hQqNat : Q ≤ q := by
      exact_mod_cast hQq
    exact_mod_cast (hQ₁Q.trans hQqNat)
  have hQ₂q : (Q₂ : ℝ) ≤ (q : ℝ) := by
    have hQ₂Q : Q₂ ≤ Q := by
      dsimp [Q]
      exact le_max_right _ _
    have hQqNat : Q ≤ q := by
      exact_mod_cast hQq
    exact_mod_cast (hQ₂Q.trans hQqNat)
  have hqLarge : (135 / γ ^ 2 : ℝ) ≤ (q : ℝ) := hQ₁.trans (hQ₁q)
  have hqExp : Real.exp (γ / 320) ≤ (q : ℝ) := hQ₂.trans hQ₂q
  have hqTwo : (2 : ℝ) ≤ (q : ℝ) := by
    have htwo : (2 : ℝ) ≤ 135 / γ ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
      have hγsq : γ ^ 2 ≤ γ := by nlinarith [hγ, hγ1]
      nlinarith [hγsq]
    exact htwo.trans hqLarge
  have hlogq : γ / 320 ≤ Real.log (q : ℝ) := by
    have hmono := Real.log_le_log (Real.exp_pos (γ / 320)) hqExp
    simpa using hmono
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCten : (1 : ℝ) ≤ C / 10 := by
    dsimp [C]
    have h : (1 : ℝ) ≤ 32 / γ := by
      apply (le_div_iff₀ hγ).mpr
      nlinarith [hγ1]
    convert h using 1 <;> ring
  have hCLog : (1 : ℝ) ≤ C * Real.log (q : ℝ) := by
    calc
      (1 : ℝ) = C * (γ / 320) := by
        dsimp [C]
        field_simp
      _ ≤ C * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogq hC.le
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) hqTwo
  have hqMpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  let n : ℕ := ⌈truncLength C q m⌉₊
  have htruncPos : 0 < truncLength C q m := by
    unfold truncLength
    exact mul_pos (mul_pos hC hqMpos) (by linarith [hlogq])
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.ceil_pos.mpr htruncPos
  have hnLower : truncLength C q m ≤ (n : ℝ) := by
    dsimp [n]
    exact Nat.le_ceil _
  have hnUpper : (n : ℝ) ≤ truncLength C q m + 1 := by
    dsimp [n]
    exact (Nat.ceil_lt_add_one htruncPos.le).le
  let x : ℝ := (n : ℝ) / (q : ℝ) ^ m
  have hxLower : C * Real.log (q : ℝ) ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ hqMpos).mpr
    calc
      C * Real.log (q : ℝ) * (q : ℝ) ^ m = truncLength C q m := by
        unfold truncLength
        ring
      _ ≤ (n : ℝ) := hnLower
  have hxOne : (1 : ℝ) ≤ x := hCLog.trans hxLower
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hxOne
  have hscaled : Real.log (q : ℝ) ≤ x / 10 := by
    have hCLogTen : Real.log (q : ℝ) ≤ (C / 10) * Real.log (q : ℝ) :=
      by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hCten (le_of_lt (by linarith [hlogq])))
    have hxscaled : (C / 10) * Real.log (q : ℝ) ≤ x / 10 := by
      nlinarith [hxLower]
    exact hCLogTen.trans hxscaled
  have hexpNeg : Real.exp (-x / 10) ≤ (q : ℝ)⁻¹ := by
    have harg : -x / 10 ≤ -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-x / 10) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr harg
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
  have hinvQ : (q : ℝ)⁻¹ ≤ γ ^ 2 / 135 := by
    calc
      (q : ℝ)⁻¹ = 1 / (q : ℝ) := by simp [one_div]
      _ ≤ 1 / (135 / γ ^ 2) :=
        one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 135 / γ ^ 2) hqLarge
      _ = γ ^ 2 / 135 := by field_simp
  have hincidence :
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
          ((γ / 10) * x) ≤ γ / 3 := by
    have hratio : (2 * x + 5 / 2) / x ≤ (9 / 2 : ℝ) := by
      apply (div_le_iff₀ hxpos).mpr
      nlinarith [hxOne]
    have hrewrite :
        ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := by
      field_simp [hγ.ne', hxpos.ne'] <;> ring
    calc
      ((2 * x + 5 / 2) * Real.exp (-((1 / 10 : ℝ) * x))) /
            ((γ / 10) * x) =
          (10 / γ) * ((2 * x + 5 / 2) / x) * Real.exp (-x / 10) := hrewrite
      _ ≤ (10 / γ) * (9 / 2) * Real.exp (-x / 10) := by
        gcongr
      _ = (45 / γ) * Real.exp (-x / 10) := by ring
      _ ≤ (45 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (45 / γ) * (q : ℝ)⁻¹ ≤ (45 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ = γ / 3 := by field_simp; ring
  have huncovered :
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
          (γ / 10) ≤ γ / 3 := by
    have hrewrite :
        (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := by
      dsimp [x]
      field_simp [hγ.ne', hqMpos.ne'] <;> ring
    calc
      (2 * Real.exp (-((1 / 10 : ℝ) * (1 / (q : ℝ) ^ m) * (n : ℝ)))) /
            (γ / 10) = (20 / γ) * Real.exp (-x / 10) := hrewrite
      _ ≤ (20 / γ) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hexpNeg (by positivity)
      _ ≤ γ / 3 := by
        calc
          (20 / γ) * (q : ℝ)⁻¹ ≤ (20 / γ) * (γ ^ 2 / 135) :=
            mul_le_mul_of_nonneg_left hinvQ (by positivity)
          _ ≤ γ / 3 := by
            have hcoef : (20 : ℝ) / 135 ≤ 1 / 3 := by norm_num
            calc
              (20 / γ) * (γ ^ 2 / 135) = (20 / 135) * γ := by
                field_simp [hγ.ne']
              _ ≤ (1 / 3) * γ := mul_le_mul_of_nonneg_right hcoef hγ.le
              _ = γ / 3 := by ring
  have hsampled :
      (q : ℝ) ^ (q ^ m) * Real.exp (-((1 / 160 : ℝ) * γ * (n : ℝ))) ≤ γ / 3 := by
    have hqpowExp : (q : ℝ) ^ (q ^ m) =
        Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqpos]
      congr 1
      ring
    have hnSample : (q ^ m : ℕ) * Real.log (q : ℝ) ≤
        (1 / 160 : ℝ) * γ * (n : ℝ) - Real.log (q : ℝ) := by
      have hqmOne : (1 : ℝ) ≤ (q : ℝ) ^ m := by
        have hqOne : (1 : ℝ) ≤ (q : ℝ) := by linarith [hqTwo]
        exact (one_le_pow₀ hqOne : (1 : ℝ) ≤ (q : ℝ) ^ m)
      have hqmlog : Real.log (q : ℝ) ≤ (q ^ m : ℕ) * Real.log (q : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        have hlogqNonneg : 0 ≤ Real.log (q : ℝ) := by
          linarith [hlogq, hγ]
        have hqlog := mul_le_mul_of_nonneg_right hqmOne hlogqNonneg
        simpa only [one_mul, hcast] using hqlog
      have hnC : C * (q : ℝ) ^ m * Real.log (q : ℝ) ≤ (n : ℝ) := by
        simpa [truncLength] using hnLower
      have hgammaC : (2 : ℝ) = (1 / 160 : ℝ) * γ * C := by
        dsimp [C]
        field_simp
        norm_num
      have hmain : (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        calc
          (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) =
              (1 / 160 : ℝ) * γ * (C * (q : ℝ) ^ m * Real.log (q : ℝ)) := by
                rw [hgammaC]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hnC (by positivity)
      have hmain' : (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) ≤
          (1 / 160 : ℝ) * γ * (n : ℝ) := by
        have hcast : ((q ^ m : ℕ) : ℝ) = (q : ℝ) ^ m := by
          norm_num [Nat.cast_pow]
        calc
          (2 : ℝ) * (((q ^ m : ℕ) : ℝ) * Real.log (q : ℝ)) =
              (2 : ℝ) * (q : ℝ) ^ m * Real.log (q : ℝ) := by
                rw [hcast]
                ring
          _ ≤ (1 / 160 : ℝ) * γ * (n : ℝ) := hmain
      have hsum : (q ^ m : ℕ) * Real.log (q : ℝ) + Real.log (q : ℝ) ≤
          2 * ((q ^ m : ℕ) * Real.log (q : ℝ)) := by
        nlinarith [hqmlog]
      have hsum' := hsum.trans hmain'
      linarith
    rw [hqpowExp, ← Real.exp_add]
    have hwhole :
        (q ^ m : ℕ) * Real.log (q : ℝ) -
            (1 / 160 : ℝ) * γ * (n : ℝ) ≤ -Real.log (q : ℝ) := by
      linarith
    calc
      Real.exp ((q ^ m : ℕ) * Real.log (q : ℝ) -
          (1 / 160 : ℝ) * γ * (n : ℝ)) ≤ Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_le_exp.mpr hwhole
      _ = (q : ℝ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hqpos]
      _ ≤ γ ^ 2 / 135 := hinvQ
      _ ≤ γ / 3 := by nlinarith [hγ]
  have hfield : (8192 : ℝ) * (m ^ m : ℕ) ≤ Fintype.card (ZMod q) := by
    simpa [ZMod.card] using (show (8192 : ℝ) * (m ^ m : ℕ) ≤ q by
      exact_mod_cast hqLower)
  have hfieldSize : (Fintype.card (ZMod q) : ℝ) < Real.exp ((m : ℝ) ^ m) := by
    simpa [ZMod.card] using hqSize
  have hfirst' : (Fintype.card (ZMod q) : ℝ) ^ Nat.choose (m + m ^ m) (m ^ m) *
      Real.exp (-((1 / 15 : ℝ) * γ * (Fintype.card (ZMod q) : ℝ) ^ m)) ≤ 1 / 2 := by
    simpa [ZMod.card] using hfirst q hm2 hqLower hqUpper
  have hbadJoint := lemma3_1_of_tail_budget
    (F := ZMod q) (m := m) (d := m ^ m) (n := n)
    γ hγ hnpos hfield hfieldSize hfirst'
      (by simpa [ZMod.card, x] using hincidence)
      (by simpa [ZMod.card] using huncovered)
      (by simpa [ZMod.card] using hsampled)
  have hbad : Probability.eventProb (fun R : Fin n → Line (ZMod q) m =>
      ¬ (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ) ≤ γ := by
    refine (Probability.eventProb_mono ?_).trans hbadJoint
    intro R hreject
    exact Or.inl hreject
  have hgood : ∃ R : Fin n → Line (ZMod q) m,
      (truncTester (d := m ^ m) R).RejectsFar
        (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
    by_contra hnone
    push Not at hnone
    have hgoodZero : Probability.eventProb (fun R : Fin n → Line (ZMod q) m =>
        (truncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ) = 0 :=
      (Probability.eventProb_eq_zero_iff_forall_not _).2 hnone
    have hbadOne := Probability.eventProb_not_eq_one_sub
      (fun R : Fin n → Line (ZMod q) m =>
        (truncTester (d := m ^ m) R).RejectsFar
          (truncCodewords (d := m ^ m) R) (1 / 4096) γ)
    rw [hgoodZero, sub_zero] at hbadOne
    rw [hbadOne] at hbad
    linarith
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, ?_, ?_, hgood⟩
  · simpa [C] using hnLower
  · simpa [C] using hnUpper

/-- The paper-scale choice of parameter setting 1 for the block code: eventually there are a prime
field size `q` in the window `[8192 m^m, 16384 m^m]` and a line count `n` within one of
`truncLength (320/γ) q m`, satisfying the almost-linear length bound, and a line family whose
block code is linear with codewords `truncCodewords` and whose truncated tester satisfies
the additive-slack conclusion of Lemma 3.1. -/
theorem eventually_primeField_parameter_one_paperScale_blockFamily (γ : ℝ) (hγ : 0 < γ)
    (hγ1 : γ < 1) :
    ∃ A : ℝ, 0 < A ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
          letI : Fact (Nat.Prime q) := ⟨hqprime⟩
          8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
            (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
            ∃ n : ℕ, 0 < n ∧
              truncLength (320 / γ) q m ≤ (n : ℝ) ∧
              (n : ℝ) ≤ truncLength (320 / γ) q m + 1 ∧
              truncLength (320 / γ) q m ≤
                Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
                  Real.log (Real.log (messageLength m (m ^ m)))) *
                  messageLength m (m ^ m) ∧
              ∃ R : Fin n → Line (ZMod q) m,
                BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
                BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                  truncCodewords (d := m ^ m) R ∧
                (truncTester (d := m ^ m) R).RejectsFar
                  (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  let C : ℝ := 320 / γ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨A, hA, hwindow⟩ := parameterSetting_one_window C hC
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_primeField_parameter_one_paperScale_good_truncTester γ hγ hγ1,
    hwindow, Filter.eventually_ge_atTop 2] with m hsel hrate hm2
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper, hgood⟩ := hsel
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hrate' : truncLength (320 / γ) q m ≤
      Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
        Real.log (Real.log (messageLength m (m ^ m)))) * messageLength m (m ^ m) := by
    simpa [C] using hrate q hm2 hqLower hqUpper
  obtain ⟨R, hR⟩ := hgood
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper, hrate', R, ?_, ?_, hR⟩
  · exact truncBlockCode_isBlockLinearCode (d := m ^ m) R
  · exact truncBlockCode_codewords_eq (d := m ^ m) R

end

end
end PCP.GoldreichSudan
