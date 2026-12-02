import PCP.MRTwoQuery.Statements.Core
import PCP.Dinur.ShortPCP.Seed
import PCP.Repetition.Sequential
import PCP.Repetition.ExpanderWalkHitter

/-!
# Theorems 6 and 7: the almost-linear PCP and the randomness-efficient hitter

This file proves `theorem7_main`, item 1 of Theorem 7 of Moshkovitz–Raz, *Two Query PCP with
Sub-Constant Error*, by composing a Theorem-6 almost-linear constant-error PCP with a
randomness-efficient hitter/repetition construction.

Theorem 6 (`theorem6_main`) comes from the short-PCP seed `combpcpLemma83_shortPCPSeed`
(Lemma 8.3 of Dinur, *The PCP theorem by gap amplification*, from Ben-Sasson–Sudan: a size
`n · polylog n` two-query constraint graph with gap `1 / polylog n`), followed by the routed
Hadamard `O(loglog n)` Dinur tail and the fixed-graph verifier construction.  Uniform proof
length is obtained by finite maxima and proof-table padding, and a uniform random space by
edge-count normalization: `PCP.Dinur.EdgePadding` pads each graph in a finite family to a
common edge count, preserving satisfiability and losing only a factor two in `UNSAT`, and
`ConstraintGraphVerifierFamily.familyVerifierCommonEdgeCount` then uses one `Fin edgeCount`
random space.

## Main definitions and results

1. `Theorem6AlmostLinearPCPFamily`: the data of Theorem 6
   (`3Sat ∈ PCP_{1,1/2}[log n + O(loglog n), O(1)]`), with the same pattern as
   `Theorem7LowErrorPCPFamily`.  `theorem6_main` proves it from the routed Dinur tail and the
   uniform Goldreich random-bit bound.
2. `RandomnessEfficientHitterSampler`: the randomness-efficient hitter/repetition sampler the
   paper cites (additive randomness cost `log |Rand| + O(t)`, unlike the multiplicative
   `t * log |Rand|` of plain independent repetition, `PCP.Repetition.Independent`).
   `randomnessEfficientHitter_main` obtains it from `PCP.goldreich_expanderWalk_hitter_half`
   (in `PCP.Repetition.ExpanderWalkHitter`), the Goldreich expander-walk hitter built from the
   RVW (Reingold–Vadhan–Wigderson) zig-zag expander family.  It fixes the base density `1/2` and
   chooses the walk length `t = O(log(1/ε))` itself; a version for arbitrary given `t` and `s`
   would be false (e.g. vacuously at `t = 0`).
3. `queryCountRepeat`: sequential repetition at the `QueryPCPVerifier` level.
   `HitterSampler.sequentialRepeat` (in `PCP.Repetition.Sequential`) proves the transfer of
   completeness and soundness for the untyped `PCPVerifier`, but its `accepts` is an opaque
   `Prop`, so the query count is lost; `theorem7_main` needs it
   (`Theorem7LowErrorPCPFamily.queryCount_bound`, an `O(log(1/η))` bound).  This section proves
   the same transfer with an explicit `t * q`-query repeated verifier.
-/

namespace PCP.MRTwoQuery
section

open DHK

noncomputable section

/-!
## 1. `Theorem6AlmostLinearPCPFamily`
-/

/--
The data of Theorem 6: an almost-linear-size, constant-query, constant-soundness-error PCP for
3SAT,

  `3SAT ∈ PCP_{1,1/2}[log n + O(log log n), O(1)]`.

The direct 3SAT source constraint graph has only the quantized `1/size` gap, so it suffices for
Dinur's ordinary `O(log n)` PCP theorem but not by itself for this almost-linear `O(loglog n)`
theorem.  The seed is instead the short-PCP graph
`PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_shortPCPSeed` (Dinur's Lemma 8.3, from
Ben-Sasson–Sudan); its composition with the routed Hadamard tail is
`combpcpLemma83_tail_constantGap_of_supply`.  The finite graph-verifier step is
`combpcpLemma83_tail_commonEdgeFamilyVerifier`: for each input size, statement-dependent final
graphs are padded to one proof length and to one common edge count, so the verifier uses a single
`Fin edgeCount` random space rather than product randomness.  The density-parametric
repetition step to soundness `1/2` is `theorem6_halfSoundnessVerifier_from_shortPCPSeed`, with one
global walk length and hence explicit positive proof/random spaces, `O(1)` query and answer-bit
bounds, and the common edge-count/proof-length bounds produced by the graph-size theorem.
`theorem6_main` assembles these into `Theorem6AlmostLinearPCPFamily`: the tail-size budget folds
into `n * 2^(O(loglog n))`, and the uniform Goldreich additive random-bit constant folds into
`log n + O(loglog n)`.
-/
structure Theorem6AlmostLinearPCPFamily where
  proofSize : ℕ → ℕ
  answerBits : ℕ → ℕ
  queryCount : ℕ → ℕ
  Rand : ℕ → Type*
  randFintype : ∀ n : ℕ, Fintype (Rand n)
  verifier :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
        (proofSize n) (answerBits n) (queryCount n) (Rand n) (randFintype n)
  proofSize_pos : ∀ n : ℕ, 0 < proofSize n
  validProof_iff_satisfiable :
    ∀ (n : ℕ) (φ : PCP.SizedThreeSAT n),
      @PCP.QueryPCPVerifier.HasValidProof (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) (queryCount n) (randFintype n) (verifier n) φ ↔
        PCP.sizedThreeSATSatisfiable φ
  completeness :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier.CompletenessOne (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) (queryCount n) (randFintype n) (verifier n)
  /-- Constant soundness error `1/2`, unlike `Theorem7LowErrorPCPFamily`'s caller-chosen `η`. -/
  soundness :
    ∀ n : ℕ,
      @PCP.QueryPCPVerifier.Soundness (PCP.SizedThreeSAT n) (Rand n)
        (proofSize n) (answerBits n) (queryCount n) (randFintype n) (verifier n) (1 / 2)
  randCard_pos : ∀ n : ℕ, 0 < Fintype.card (Rand n)
  answerBits_pos : ∀ n : ℕ, 0 < answerBits n
  queryCount_pos : ∀ n : ℕ, 0 < queryCount n
  /-- `O(1)` queries. -/
  queryCount_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (queryCount n : ℝ) ≤ C
  /-- `O(1)` answer alphabet (the paper's Theorem 6 has a constant-size alphabet). -/
  answerBits_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (answerBits n : ℝ) ≤ C
  /-- `log n + O(log log n)` random bits. -/
  randomBits_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        Real.log ((Fintype.card (Rand n) : ℝ)) / Real.log 2 ≤
          PCP.logInputSize n + C * theorem7LogLogScale n
  /-- Almost-linear proof size `n * 2^(O(log log n))`. -/
  proofSize_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        (proofSize n : ℝ) ≤ (n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n)

/-- At real input sizes `n ≥ 2`, the stabilized base-2 input log is the usual
`logb 2 n`. -/
theorem theorem6_logInputSize_eq_logb {n : ℕ} (hn2 : 2 ≤ n) :
    PCP.logInputSize n = Real.logb 2 (n : ℝ) := by
  unfold PCP.logInputSize Real.logb
  congr 2
  exact_mod_cast Nat.max_eq_left hn2

/-- The integer base-2 logarithm is bounded by the real base-2 input log. -/
theorem theorem6_natLog_two_le_logInputSize {n : ℕ} (hn2 : 2 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) ≤ PCP.logInputSize n := by
  have h := Real.natLog_le_logb n 2
  rw [theorem6_logInputSize_eq_logb hn2]
  exact h

/-- The stabilized `loglog` scale is uniformly bounded below by `log 3` for
`n ≥ 2`.  This is the constant-absorption fact used to turn additive constants
into multiples of `theorem7LogLogScale n`. -/
theorem theorem6_logLogScale_ge_log_three {n : ℕ} (hn2 : 2 ≤ n) :
    Real.log 3 ≤ theorem7LogLogScale n := by
  unfold theorem7LogLogScale
  have hlogInput_ge : (1 : ℝ) ≤ PCP.logInputSize n := by
    rw [theorem6_logInputSize_eq_logb hn2]
    calc (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
  exact Real.log_le_log (by norm_num) (by linarith)

/-- The second integer logarithm appearing in the routed Dinur tail is bounded
by the real `loglog` scale, up to the base-change factor `log 2`. -/
theorem theorem6_natLog_natLog_add_two_le_logLogScale_div {n : ℕ} (hn2 : 2 ≤ n) :
    ((Nat.log 2 (Nat.log 2 n + 2) : ℕ) : ℝ) ≤
      theorem7LogLogScale n / Real.log 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnat := Real.natLog_le_logb (Nat.log 2 n + 2) 2
  have harg_pos : (0 : ℝ) < ((Nat.log 2 n + 2 : ℕ) : ℝ) := by positivity
  have harg_le : ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ PCP.logInputSize n + 2 := by
    have h := theorem6_natLog_two_le_logInputSize hn2
    norm_num at h ⊢
    linarith
  have hmono :
      Real.logb 2 ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤
        Real.logb 2 (PCP.logInputSize n + 2) :=
    Real.logb_le_logb_of_le (by norm_num) harg_pos harg_le
  calc ((Nat.log 2 (Nat.log 2 n + 2) : ℕ) : ℝ)
      ≤ Real.logb 2 ((Nat.log 2 n + 2 : ℕ) : ℝ) := hnat
    _ ≤ Real.logb 2 (PCP.logInputSize n + 2) := hmono
    _ = theorem7LogLogScale n / Real.log 2 := by
        unfold theorem7LogLogScale Real.logb
        rfl

/-- The graph-size budget produced by the Lemma-8.3 seed plus routed Dinur
tail has the almost-linear Theorem-6 shape.  This is the proof-size envelope
used by `theorem6_main`: the polynomial in `log n` and the fixed-base
`B ^ O(loglog n)` tail both fold into `2^(C * theorem7LogLogScale n)`. -/
theorem theorem6_tailSizeBudget_le
    (B : ℝ) (pSize pGap : ℕ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize) ≤
          (n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n) := by
  let log2 : ℝ := Real.log 2
  let log3 : ℝ := Real.log 3
  let cExp : ℝ := (pGap : ℝ) * (1 / log2 + 1 / log3) + 1 / log3
  let cB : ℝ := cExp * Real.log B / log2
  let cA : ℝ := (pSize : ℝ) / log2
  let C : ℝ := cB + cA + 1
  have hlog2_pos : 0 < log2 := by
    dsimp [log2]
    exact Real.log_pos (by norm_num)
  have hlog3_pos : 0 < log3 := by
    dsimp [log3]
    exact Real.log_pos (by norm_num)
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  have hcExp_nonneg : 0 ≤ cExp := by
    dsimp [cExp]
    positivity
  have hcB_nonneg : 0 ≤ cB := by
    dsimp [cB]
    positivity
  have hcA_nonneg : 0 ≤ cA := by
    dsimp [cA]
    positivity
  have hC_pos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro n hn2
  let L : ℝ := theorem7LogLogScale n
  let A : ℝ := (Nat.log 2 n : ℝ) + 2
  let e : ℕ := pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1
  have hL_ge_log3 : log3 ≤ L := by
    dsimp [L, log3]
    exact theorem6_logLogScale_ge_log_three hn2
  have hL_nonneg : 0 ≤ L := le_trans (le_of_lt hlog3_pos) hL_ge_log3
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hA_le : A ≤ PCP.logInputSize n + 2 := by
    dsimp [A]
    have h := theorem6_natLog_two_le_logInputSize hn2
    linarith
  have hlogA_le : Real.log A ≤ L := by
    dsimp [L]
    exact Real.log_le_log hA_pos hA_le
  have hApow_le : A ^ pSize ≤ Real.rpow 2 (cA * L) := by
    have hlog_pow : Real.log (A ^ pSize) = (pSize : ℝ) * Real.log A := by
      rw [Real.log_pow]
    apply Real.le_rpow_of_log_le (by norm_num : (0 : ℝ) < 2)
    rw [hlog_pow]
    have hmul := mul_le_mul_of_nonneg_left hlogA_le (Nat.cast_nonneg pSize)
    have hrewrite : (cA * L) * Real.log 2 = (pSize : ℝ) * L := by
      dsimp [cA, log2]
      field_simp [hlog2_pos.ne']
    rw [hrewrite]
    exact hmul
  have hL_over_log3 : (1 : ℝ) ≤ L / log3 := by
    rw [le_div_iff₀ hlog3_pos]
    simpa [one_mul] using hL_ge_log3
  have hloglog_le : ((Nat.log 2 (Nat.log 2 n + 2) : ℕ) : ℝ) ≤ L / log2 := by
    dsimp [L, log2]
    exact theorem6_natLog_natLog_add_two_le_logLogScale_div hn2
  have hinner :
      ((Nat.log 2 (Nat.log 2 n + 2) : ℕ) : ℝ) + 1 ≤ L / log2 + L / log3 := by
    linarith
  have he_le : (e : ℝ) ≤ cExp * L := by
    have hmul := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg pGap)
    have hbase :
        (pGap : ℝ) * (((Nat.log 2 (Nat.log 2 n + 2) : ℕ) : ℝ) + 1) + 1 ≤
          (pGap : ℝ) * (L / log2 + L / log3) + L / log3 := by
      linarith
    have hcast :
        (e : ℝ) =
          (pGap : ℝ) * (((Nat.log 2 (Nat.log 2 n + 2) : ℕ) : ℝ) + 1) + 1 := by
      dsimp [e]
      norm_num
    have htarget :
        cExp * L = (pGap : ℝ) * (L / log2 + L / log3) + L / log3 := by
      dsimp [cExp]
      field_simp [hlog2_pos.ne', hlog3_pos.ne']
    rw [hcast, htarget]
    exact hbase
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBpow_le : B ^ e ≤ Real.rpow 2 (cB * L) := by
    have hlog_pow : Real.log (B ^ e) = (e : ℝ) * Real.log B := by
      rw [Real.log_pow]
    apply Real.le_rpow_of_log_le (by norm_num : (0 : ℝ) < 2)
    rw [hlog_pow]
    have hmul := mul_le_mul_of_nonneg_right he_le hlogB_nonneg
    have hrewrite : (cB * L) * Real.log 2 = cExp * L * Real.log B := by
      dsimp [cB, log2]
      field_simp [hlog2_pos.ne']
    rw [hrewrite]
    exact hmul
  have hfactor :
      B ^ e * A ^ pSize ≤ Real.rpow 2 ((cB + cA) * L) := by
    have h2B_nonneg : 0 ≤ Real.rpow 2 (cB * L) := Real.rpow_nonneg (by norm_num) _
    have hApow_nonneg : 0 ≤ A ^ pSize := pow_nonneg hA_pos.le _
    calc B ^ e * A ^ pSize
        ≤ Real.rpow 2 (cB * L) * Real.rpow 2 (cA * L) :=
            mul_le_mul hBpow_le hApow_le hApow_nonneg h2B_nonneg
      _ = Real.rpow 2 (cB * L + cA * L) := by
          exact (Real.rpow_add (by norm_num : (0 : ℝ) < 2) (cB * L) (cA * L)).symm
      _ = Real.rpow 2 ((cB + cA) * L) := by ring_nf
  have hfactorC :
      B ^ e * A ^ pSize ≤ Real.rpow 2 (C * L) := by
    refine hfactor.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [C]
    nlinarith [hL_nonneg]
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  calc B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
          ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize)
      = (n : ℝ) * (B ^ e * A ^ pSize) := by
          dsimp [e, A]
          ring
    _ ≤ (n : ℝ) * Real.rpow 2 (C * L) :=
        mul_le_mul_of_nonneg_left hfactorC hn_nonneg
    _ = (n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n) := by
        rw [show L = theorem7LogLogScale n from rfl]

/-- Taking the base-2 logarithm of the tail envelope splits exactly into the
input logarithm plus the chosen `loglog` overhead.  This is the conversion used
for the random-bit field in `theorem6_main`. -/
theorem theorem6_log_tailEnvelope_eq {n : ℕ} (hn2 : 2 ≤ n) (C : ℝ) :
    Real.log ((n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n)) / Real.log 2 =
      PCP.logInputSize n + C * theorem7LogLogScale n := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hn2)
  have hrpow_pos : 0 < Real.rpow 2 (C * theorem7LogLogScale n) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  rw [Real.log_mul hn_pos.ne' hrpow_pos.ne']
  change (Real.log (n : ℝ) + Real.log ((2 : ℝ) ^ (C * theorem7LogLogScale n))) /
      Real.log 2 =
    PCP.logInputSize n + C * theorem7LogLogScale n
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), theorem6_logInputSize_eq_logb hn2]
  unfold Real.logb
  field_simp [hlog2_pos.ne']

/-!
## 2. `RandomnessEfficientHitterSampler`
-/

/--
A `HitterSampler` (from `PCP.Repetition.Sequential`) whose sample space has additive randomness
cost `log |Sample| ≤ log |Rand| + O(t)`, instead of the multiplicative `t * log |Rand|` that plain
independent repetition (`HitterSampler.independent` in `PCP.Repetition.Independent`) gives.
This is the randomness-efficiency ingredient that item 1 of Theorem 7 cites (e.g. an
expander-walk sampler).

The constant in the `O(t)` term is not fixed here; the structure records only the additive
shape the composition needs. -/
structure RandomnessEfficientHitterSampler (Rand Sample : Type*) [Fintype Rand] [Fintype Sample]
    (t : ℕ) (s ε : ℝ) extends PCP.HitterSampler Rand Sample t s ε where
  randomBits_bound :
    ∃ C : ℝ, 0 < C ∧
      Real.log ((Fintype.card Sample : ℝ)) / Real.log 2 ≤
        Real.log ((Fintype.card Rand : ℝ)) / Real.log 2 + C * (t : ℝ)

/-- Existence of a `RandomnessEfficientHitterSampler`, in the form the Goldreich
expander-walk construction provides.

The base density is fixed at `1/2` (matching Theorem 6's constant-error verifier) and the walk
length `t` is part of the conclusion, of size `O(log(1/ε))` for the target certificate error `ε`.
The statement cannot take `t` and the base density `s` as inputs: at `t = 0`,
`HitterSampler.sound`'s `∀ j : Fin 0, ...` hypothesis is vacuous, forcing
`eventProb ... ≤ ε` for `eventProb = 1`, which fails whenever `ε < 1`.  The proof repackages
`PCP.goldreich_expanderWalk_hitter_half` (in `PCP.Repetition.ExpanderWalkHitter`), whose
`HitterSampler` and `AdditiveRandomBitsBound` output is bundled as a
`RandomnessEfficientHitterSampler`. -/
theorem randomnessEfficientHitter_main
    (Rand : Type) [Fintype Rand] [Nonempty Rand] (ε : ℝ) (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) :
    ∃ (t : ℕ) (Sample : Type) (sampleFintype : Fintype Sample), 0 < t ∧
      PCP.GoldreichWalkLengthBound t ε ∧
        Nonempty (@RandomnessEfficientHitterSampler Rand Sample _ sampleFintype t (1 / 2) ε) := by
  obtain ⟨t, Sample, sampleFintype, ht, hwlb, H, hbound⟩ :=
    PCP.goldreich_expanderWalk_hitter_half Rand ε hε_pos hε_le_one
  exact ⟨t, Sample, sampleFintype, ht, hwlb, ⟨{ H with randomBits_bound := hbound }⟩⟩

/-!
## 3. `queryCountRepeat`: sequential repetition with an explicit query count

Given any `q`-query `QueryPCPVerifier` and any `HitterSampler` with `t` samples, repeating along
the sampler gives a `t * q`-query `QueryPCPVerifier`, with completeness and soundness transferred
exactly as `HitterSampler.sequentialRepeat` (in `PCP.Repetition.Sequential`) does for the untyped
`PCPVerifier`.  The content is the same; this section keeps the query count, which the
opacity of `PCPVerifier.accepts` hides.
-/

variable {Stmt : Type*} {proofSize answerBits q : ℕ} {Rand Sample : Type*} [Fintype Rand]
  [Fintype Sample] {t : ℕ} {s ε : ℝ}

/-- Sequential repetition of a `QueryPCPVerifier` along a fixed hitter sampler, with an explicit
`t * q`-query count (unlike `HitterSampler.sequentialRepeat`'s untyped `PCPVerifier` version,
whose repeated `accepts` is an opaque `Prop`). -/
def queryCountRepeat (V : PCP.QueryPCPVerifier Stmt proofSize answerBits q Rand)
    (H : PCP.HitterSampler Rand Sample t s ε) :
    PCP.QueryPCPVerifier Stmt proofSize answerBits (t * q) Sample where
  query := fun φ ω i => V.query φ (H.queries ω (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  acceptLocal := fun φ ω ans =>
    ∀ j : Fin t, V.acceptLocal φ (H.queries ω j) (fun k : Fin q => ans (finProdFinEquiv (j, k)))
  validProof := V.validProof

/-- `queryCountRepeat`'s acceptance predicate is the conjunction of the base verifier's acceptance
at each of the `t` sampled random strings; the reindexing `Fin (t*q) ≃ Fin t × Fin q` cancels
after unfolding. -/
theorem queryCountRepeat_accepts
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits q Rand)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (φ : Stmt) (π : PCP.QueryProof proofSize answerBits) (ω : Sample) :
    (queryCountRepeat V H).accepts φ π ω ↔ ∀ j : Fin t, V.accepts φ π (H.queries ω j) := by
  unfold PCP.QueryPCPVerifier.accepts PCP.QueryPCPVerifier.localView queryCountRepeat
  simp only [Equiv.symm_apply_apply]

/-- Perfect completeness is preserved by `queryCountRepeat`. -/
theorem queryCountRepeat_completenessOne
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits q Rand)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hV : V.CompletenessOne) :
    (queryCountRepeat V H).CompletenessOne := by
  intro φ hvalid
  obtain ⟨π, hπ⟩ := hV φ hvalid
  refine ⟨π, fun ω => (queryCountRepeat_accepts V H φ π ω).mpr fun j => hπ (H.queries ω j)⟩

/-- Soundness transfers from the base verifier's soundness at the hitter's own base measure `s`
to the sampler's certificate error `ε`, via `queryCountRepeat_accepts` plus the hitter's `sound`
property applied to the base bad-event set. -/
theorem queryCountRepeat_soundness
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits q Rand)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hV : V.Soundness s) :
    (queryCountRepeat V H).Soundness ε := by
  intro φ hno π
  let A : Rand → Prop := fun R => V.accepts φ π R
  have hA : Probability.eventProb A ≤ s := hV φ hno π
  have hEq : (queryCountRepeat V H).acceptanceProb φ π =
      Probability.eventProb (fun ω : Sample => ∀ j : Fin t, A (H.queries ω j)) := by
    unfold PCP.QueryPCPVerifier.acceptanceProb
    congr 1
    funext ω
    exact propext (queryCountRepeat_accepts V H φ π ω)
  rw [hEq]
  exact H.sound A hA

/-- Completeness and soundness of `queryCountRepeat` together: perfect completeness is preserved
and the soundness error becomes the hitter's certificate error `ε`, with the repeated query count
`t * q` explicit in the type of the verifier. -/
theorem queryCountRepeat_complete_sound
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits q Rand)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hcomplete : V.CompletenessOne) (hsound : V.Soundness s) :
    (queryCountRepeat V H).CompletenessOne ∧ (queryCountRepeat V H).Soundness ε :=
  ⟨queryCountRepeat_completenessOne V H hcomplete, queryCountRepeat_soundness V H hsound⟩

/-!
## 4. Constant-error verifier from the short-PCP seed tail
-/

/-- From the Lemma-8.3 seed and the routed Dinur tail, the density-parametric Goldreich
expander-walk hitter reduces the constant soundness error `1 - gamma < 1` to `1/2`, preserving
perfect completeness and the exact valid-proof predicate.  This is the finite verifier-level
part of `theorem6_main`; it gives one global walk length and hence explicit positive proof and
random spaces, constant query and answer-bit bounds, the raw tail-size budget, and a uniform
additive random-bit constant.  `theorem6_main` below turns those raw bounds into the final
`log n + O(loglog n)` random-bit bound and the almost-linear proof-size bound. -/
theorem theorem6_halfSoundnessVerifier_from_shortPCPSeed :
    ∃ gamma B queryBound answerBound randomExtra : ℝ, ∃ pSize pGap : ℕ,
      0 < gamma ∧ gamma ≤ 1 ∧ 1 ≤ B ∧ 0 < pSize ∧ 0 < pGap ∧
      0 < queryBound ∧ 0 < answerBound ∧ 0 < randomExtra ∧
      ∀ n : ℕ,
        let sizeBudget : ℝ :=
          B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize)
        ∃ (proofSize answerBits queryCount baseRandomSize : ℕ)
          (Rand : Type) (randFintype : Fintype Rand),
          letI : Fintype Rand := randFintype
          ∃ V : PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
            proofSize answerBits queryCount Rand,
            0 < proofSize ∧ 0 < baseRandomSize ∧ 0 < Fintype.card Rand ∧
            0 < answerBits ∧ 0 < queryCount ∧
            (baseRandomSize : ℝ) ≤ max 1 sizeBudget ∧
            (proofSize : ℝ) ≤ max 1 sizeBudget ∧
            Real.log ((Fintype.card Rand : ℕ) : ℝ) / Real.log 2 ≤
              Real.log (baseRandomSize : ℝ) / Real.log 2 + randomExtra ∧
            (∀ φ,
              V.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ) ∧
            V.CompletenessOne ∧ V.Soundness (1 / 2) ∧
            (queryCount : ℝ) ≤ queryBound ∧ (answerBits : ℝ) ≤ answerBound := by
  classical
  obtain ⟨gamma, _B, _pSize, _pGap, hgamma_pos, hgamma_le_one, _hB,
    _hpSize, _hpGap, hbase⟩ :=
    PCP.Dinur.ConstraintGraph.RoutedPrep1.combpcpLemma83_tail_commonEdgeFamilyVerifier
  set theta : ℝ := (1 + (1 - gamma)) / 2 with htheta_def
  have htheta_pos : 0 < theta := by
    rw [htheta_def]
    linarith
  have htheta_lt_one : theta < 1 := by
    rw [htheta_def]
    linarith
  obtain ⟨t, htpos, htheta_le, _htbound⟩ :=
    PCP.exists_geometric_walkLength htheta_pos htheta_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hs_nonneg : 0 ≤ 1 - gamma := by linarith
  have hs_lt_one : 1 - gamma < 1 := by linarith
  obtain ⟨randomC, hrandomC_pos, hSampler⟩ :=
    PCP.goldreich_expanderWalk_hitter_density_of_walkLength_uniformRandomBits
      (1 - gamma) (1 / 2) hs_nonneg hs_lt_one t htpos (by
        simpa [htheta_def] using htheta_le)
  have hrandomExtra_pos : 0 < randomC * (t : ℝ) := by
    positivity
  refine ⟨gamma, _B, (t * 2 : ℝ), 8, randomC * (t : ℝ), _pSize, _pGap,
    hgamma_pos, hgamma_le_one, _hB, _hpSize, _hpGap, ?_, by norm_num,
    hrandomExtra_pos, ?_⟩
  · exact_mod_cast Nat.mul_pos htpos (by norm_num : 0 < 2)
  intro n
  obtain ⟨Vtx, instF, instD, G, edgeCount, hEdgeCount, hpack⟩ := hbase n
  obtain ⟨hedgeCount_pos, hpack⟩ := hpack
  obtain ⟨hedgeCount_bound, hpack⟩ := hpack
  obtain ⟨hproofSize_bound, hpack⟩ := hpack
  obtain ⟨hvalid, hpack⟩ := hpack
  obtain ⟨hcomplete, hsound⟩ := hpack
  let : ∀ φ, Fintype (Vtx φ) := instF
  let : ∀ φ, DecidableEq (Vtx φ) := instD
  let Rand0 : Type := Fin edgeCount
  let : Nonempty Rand0 := ⟨⟨0, hedgeCount_pos⟩⟩
  let baseVerifier :=
    PCP.Dinur.ConstraintGraph.familyVerifierCommonEdgeCount Vtx G edgeCount hEdgeCount
  obtain ⟨Sample, sampleFintype, hSamplePos, ⟨H, hbits⟩⟩ := hSampler Rand0
  let : Fintype Sample := sampleFintype
  let rawProofSize :=
    PCP.QueryPCPVerifier.uniformProofSize
      (PCP.Dinur.ConstraintGraph.familyProofLen Vtx)
  let proofSize := max 1 rawProofSize
  let answerBits := PCP.Dinur.ConstraintGraph.verifierAnswerBits (Fin 8)
  let queryCount := t * 2
  let rawVerifier :=
    queryCountRepeat baseVerifier H
  have hpad : rawProofSize ≤ proofSize := by
    simp [proofSize]
  have hProofSizeBound :
      (proofSize : ℝ) ≤
        max 1
          (_B ^ (_pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ _pSize)) := by
    change ((max 1 rawProofSize : ℕ) : ℝ) ≤ max 1 _
    rw [Nat.cast_max]
    exact max_le
      (show ((1 : ℕ) : ℝ) ≤ max 1
          (_B ^ (_pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ _pSize)) by
        norm_num)
      hproofSize_bound
  let repeatedVerifier :=
    rawVerifier.padProofSize hpad
  refine ⟨proofSize, answerBits, queryCount, edgeCount, Sample, sampleFintype,
    repeatedVerifier, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [proofSize]
  · exact hedgeCount_pos
  · exact hSamplePos
  · simp [answerBits, PCP.Dinur.ConstraintGraph.verifierAnswerBits]
  · have hq : 0 < t * 2 := Nat.mul_pos htpos (by norm_num)
    simpa [queryCount] using hq
  · exact hedgeCount_bound
  · exact hProofSizeBound
  · simpa [Rand0] using hbits
  · intro φ
    rw [PCP.QueryPCPVerifier.padProofSize_hasValidProof_iff]
    change baseVerifier.HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ
    exact hvalid φ
  · exact PCP.QueryPCPVerifier.padProofSize_completenessOne rawVerifier hpad
      (queryCountRepeat_completenessOne baseVerifier H hcomplete)
  · exact PCP.QueryPCPVerifier.padProofSize_soundness rawVerifier hpad
      (queryCountRepeat_soundness baseVerifier H hsound)
  · simp [queryCount]
  · simp [answerBits, PCP.Dinur.ConstraintGraph.verifierAnswerBits]

/-- Theorem 6 of Moshkovitz–Raz, assembled from the routed Lemma-8.3 short-PCP seed tail, the
common-edge verifier construction, and the uniform Goldreich expander-walk repetition above.

The finite verifier construction and both quantitative bounds are proved here; the theorem
depends on the short-PCP seed `combpcpLemma83_shortPCPSeed`. -/
theorem theorem6_main : Nonempty Theorem6AlmostLinearPCPFamily.{0} := by
  classical
  obtain ⟨gamma, B, queryBound, answerBound, randomExtra, pSize, pGap,
    _hgamma_pos, _hgamma_le_one, hB, _hpSize, _hpGap, hqueryBound_pos,
    hanswerBound_pos, hrandomExtra_pos, hfamily⟩ :=
    theorem6_halfSoundnessVerifier_from_shortPCPSeed
  choose proofSize answerBits queryCount baseRandomSize Rand randFintype verifier hpack using hfamily
  obtain ⟨sizeC, hsizeC_pos, hsizeC⟩ := theorem6_tailSizeBudget_le B pSize pGap hB
  let randomC : ℝ := sizeC + randomExtra / Real.log 3 + 1
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hrandomC_pos : 0 < randomC := by
    dsimp [randomC]
    positivity
  have htailMax :
      ∀ n : ℕ, 2 ≤ n →
        max 1
          (B ^ (pGap * (Nat.log 2 (Nat.log 2 n + 2) + 1) + 1) *
            ((n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ pSize)) ≤
          (n : ℝ) * Real.rpow 2 (sizeC * theorem7LogLogScale n) := by
    intro n hn2
    have htail := hsizeC n hn2
    have hL_ge_log3 := theorem6_logLogScale_ge_log_three hn2
    have hL_nonneg : 0 ≤ theorem7LogLogScale n :=
      le_trans (le_of_lt hlog3_pos) hL_ge_log3
    have hexp_nonneg : 0 ≤ sizeC * theorem7LogLogScale n :=
      mul_nonneg hsizeC_pos.le hL_nonneg
    have hrpow_ge_one :
        (1 : ℝ) ≤ Real.rpow 2 (sizeC * theorem7LogLogScale n) :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hexp_nonneg
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hn2)
    have htail_ge_one :
        (1 : ℝ) ≤ (n : ℝ) * Real.rpow 2 (sizeC * theorem7LogLogScale n) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (n : ℝ) * Real.rpow 2 (sizeC * theorem7LogLogScale n) :=
            mul_le_mul hn_ge_one hrpow_ge_one (by norm_num) (Nat.cast_nonneg n)
    exact max_le htail_ge_one htail
  refine ⟨{
    proofSize := proofSize
    answerBits := answerBits
    queryCount := queryCount
    Rand := Rand
    randFintype := randFintype
    verifier := verifier
    proofSize_pos := ?_
    validProof_iff_satisfiable := ?_
    completeness := ?_
    soundness := ?_
    randCard_pos := ?_
    answerBits_pos := ?_
    queryCount_pos := ?_
    queryCount_bound := ?_
    answerBits_bound := ?_
    randomBits_bound := ?_
    proofSize_bound := ?_
  }⟩
  · intro n
    rcases hpack n with ⟨hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hproofSize_pos
  · intro n φ
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hvalid φ
  · intro n
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, _hvalid, hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hcomplete
  · intro n
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, _hvalid, _hcomplete, hsound, _hqueryBound, _hanswerBound⟩
    exact hsound
  · intro n
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hrand_pos
  · intro n
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hanswerBits_pos
  · intro n
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
      _hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hqueryCount_pos
  · exact ⟨queryBound, hqueryBound_pos, fun n _hn2 => by
      rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
        _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
        _hbits, _hvalid, _hcomplete, _hsound, hqueryBound, _hanswerBound⟩
      exact hqueryBound⟩
  · exact ⟨answerBound, hanswerBound_pos, fun n _hn2 => by
      rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
        _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, _hproofSize_bound,
        _hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, hanswerBound⟩
      exact hanswerBound⟩
  · refine ⟨randomC, hrandomC_pos, ?_⟩
    intro n hn2
    rcases hpack n with ⟨_hproofSize_pos, hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, hbaseRandomSize_bound, _hproofSize_bound,
      hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    have hbase_tail :
        (baseRandomSize n : ℝ) ≤
          (n : ℝ) * Real.rpow 2 (sizeC * theorem7LogLogScale n) :=
      hbaseRandomSize_bound.trans (htailMax n hn2)
    have hbase_pos_real : (0 : ℝ) < (baseRandomSize n : ℝ) := by
      exact_mod_cast hbaseRandomSize_pos
    have hbase_log_le :
        Real.log ((baseRandomSize n : ℕ) : ℝ) / Real.log 2 ≤
          PCP.logInputSize n + sizeC * theorem7LogLogScale n := by
      have hlog :=
        Real.log_le_log hbase_pos_real hbase_tail
      have hdiv :
          Real.log ((baseRandomSize n : ℕ) : ℝ) / Real.log 2 ≤
            Real.log ((n : ℝ) * Real.rpow 2 (sizeC * theorem7LogLogScale n)) / Real.log 2 :=
        (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
      rwa [theorem6_log_tailEnvelope_eq hn2 sizeC] at hdiv
    have hL_ge_log3 := theorem6_logLogScale_ge_log_three hn2
    have hrandomExtra_le : randomExtra ≤ randomExtra / Real.log 3 * theorem7LogLogScale n := by
      have hcoeff_nonneg : 0 ≤ randomExtra / Real.log 3 := by
        positivity
      have hmul :=
        mul_le_mul_of_nonneg_left hL_ge_log3 hcoeff_nonneg
      have hleft : randomExtra / Real.log 3 * Real.log 3 = randomExtra := by
        field_simp [hlog3_pos.ne']
      linarith
    calc
      Real.log ((Fintype.card (Rand n) : ℕ) : ℝ) / Real.log 2
          ≤ Real.log ((baseRandomSize n : ℕ) : ℝ) / Real.log 2 + randomExtra := hbits
      _ ≤ PCP.logInputSize n + sizeC * theorem7LogLogScale n + randomExtra :=
          by nlinarith [hbase_log_le]
      _ ≤ PCP.logInputSize n + randomC * theorem7LogLogScale n := by
          dsimp [randomC]
          nlinarith [hrandomExtra_le]
  · refine ⟨sizeC, hsizeC_pos, ?_⟩
    intro n hn2
    rcases hpack n with ⟨_hproofSize_pos, _hbaseRandomSize_pos, _hrand_pos,
      _hanswerBits_pos, _hqueryCount_pos, _hbaseRandomSize_bound, hproofSize_bound,
      _hbits, _hvalid, _hcomplete, _hsound, _hqueryBound, _hanswerBound⟩
    exact hproofSize_bound.trans (htailMax n hn2)

/-!
## 5. Theorem 7 item 1 from Theorem 6 and Goldreich repetition
-/

/-- For `0 < eta < 1`, the stabilized error-log scale dominates the fixed
positive constant `log 3`. -/
theorem theorem7_errorLogScale_ge_log_three {eta : ℝ} (heta_pos : 0 < eta)
    (heta_lt_one : eta < 1) :
    Real.log 3 ≤ errorLogScale eta := by
  unfold errorLogScale PCP.inverseErrorScale
  have hinv_ge_one : (1 : ℝ) ≤ 1 / eta := by
    rw [le_div_iff₀ heta_pos]
    linarith
  have harg : (3 : ℝ) ≤ 1 / eta + 2 := by
    linarith
  exact Real.log_le_log (by norm_num) harg

/-- The unstabilized `log (1 / eta)` term is bounded by the stabilized
`errorLogScale eta`. -/
theorem theorem7_log_inv_le_errorLogScale {eta : ℝ} (heta_pos : 0 < eta) :
    Real.log ((1 : ℝ) / eta) ≤ errorLogScale eta := by
  unfold errorLogScale PCP.inverseErrorScale
  have hinv_pos : (0 : ℝ) < 1 / eta := div_pos one_pos heta_pos
  have hle : (1 : ℝ) / eta ≤ 1 / eta + 2 := by linarith
  exact Real.log_le_log hinv_pos hle

/-- Converts Goldreich's walk-length bound `C * log (1 / eta) + C` into a multiple of the
stabilized `errorLogScale eta`. -/
theorem theorem7_walkLength_le_errorLogScale {eta C : ℝ} {t : ℕ}
    (hC_pos : 0 < C) (heta_pos : 0 < eta) (heta_lt_one : eta < 1)
    (ht : (t : ℝ) ≤ C * Real.log ((1 : ℝ) / eta) + C) :
    (t : ℝ) ≤ (C + C / Real.log 3) * errorLogScale eta := by
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_le := theorem7_log_inv_le_errorLogScale heta_pos
  have hscale_ge := theorem7_errorLogScale_ge_log_three heta_pos heta_lt_one
  have hC_const : C ≤ C / Real.log 3 * errorLogScale eta := by
    have hcoeff_nonneg : 0 ≤ C / Real.log 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hscale_ge hcoeff_nonneg
    have hleft : C / Real.log 3 * Real.log 3 = C := by
      field_simp [hlog3_pos.ne']
    linarith
  calc (t : ℝ)
      ≤ C * Real.log ((1 : ℝ) / eta) + C := ht
    _ ≤ C * errorLogScale eta + C := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le hC_pos.le]
    _ ≤ C * errorLogScale eta + C / Real.log 3 * errorLogScale eta := by
        nlinarith [hC_const]
    _ = (C + C / Real.log 3) * errorLogScale eta := by ring

/-- Theorem 7 item 1 of Moshkovitz–Raz, assembled from `theorem6_main`, the
query-count-explicit sequential repetition construction, and the uniform
Goldreich expander-walk hitter. -/
theorem theorem7_main (eta : ℕ → ℝ)
    (heta_pos : ∀ n : ℕ, 0 < eta n) (heta_lt_one : ∀ n : ℕ, eta n < 1) :
    Nonempty (Theorem7LowErrorPCPFamily.{0} eta) := by
  classical
  obtain ⟨T6⟩ := theorem6_main
  obtain ⟨walkC, hwalkC_pos, hwalk⟩ :=
    PCP.exists_geometric_walkLength_uniform
      (theta := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨samplerC, hsamplerC_pos, hsampler⟩ :=
    PCP.goldreich_expanderWalk_hitter_density_uniformRandomBits
      (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let walkScale : ℝ := walkC + walkC / Real.log 3
  have hwalkScale_pos : 0 < walkScale := by
    dsimp [walkScale]
    positivity
  have hsampleData :
      ∀ n : ℕ,
        ∃ (t : ℕ) (Sample : Type) (sampleFintype : Fintype Sample),
          0 < t ∧ 0 < @Fintype.card Sample sampleFintype ∧
          (t : ℝ) ≤ walkScale * errorLogScale (eta n) ∧
          ∃ H : @PCP.HitterSampler (T6.Rand n) Sample (T6.randFintype n)
              sampleFintype t (1 / 2) (eta n),
            Real.log ((@Fintype.card Sample sampleFintype : ℕ) : ℝ) / Real.log 2 ≤
              Real.log (((@Fintype.card (T6.Rand n) (T6.randFintype n) : ℕ) : ℝ)) / Real.log 2 +
                samplerC * (t : ℝ) := by
    intro n
    let : Fintype (T6.Rand n) := T6.randFintype n
    have : Nonempty (T6.Rand n) := Fintype.card_pos_iff.mp (T6.randCard_pos n)
    obtain ⟨t, htpos, htheta, htbound⟩ :=
      hwalk (eta n) (heta_pos n) (le_of_lt (heta_lt_one n))
    have htheta' : ((1 + (1 / 2 : ℝ)) / 2) ^ (t - 1) ≤ eta n := by
      norm_num
      exact htheta
    obtain ⟨Sample, sampleFintype, hSample_pos, ⟨H, hbits⟩⟩ :=
      hsampler (eta n) t htpos htheta' (T6.Rand n)
    refine ⟨t, Sample, sampleFintype, htpos, hSample_pos, ?_, H, hbits⟩
    exact theorem7_walkLength_le_errorLogScale hwalkC_pos (heta_pos n) (heta_lt_one n) htbound
  choose repeatCount Sample sampleFintype hrepeatCount_pos hsampleCard_pos hrepeatCount_bound
    sampler hsampleBits using hsampleData
  let proofSize : ℕ → ℕ := fun n => max (T6.proofSize n) n
  let verifier : ∀ n : ℕ,
      @PCP.QueryPCPVerifier (PCP.SizedThreeSAT n)
        (proofSize n) (T6.answerBits n) (repeatCount n * T6.queryCount n)
        (Sample n) (sampleFintype n) :=
    fun n =>
      letI : Fintype (T6.Rand n) := T6.randFintype n
      letI : Fintype (Sample n) := sampleFintype n
      (queryCountRepeat (T6.verifier n) (sampler n)).padProofSize
        (by
          dsimp [proofSize]
          exact le_max_left _ _)
  refine ⟨{
    η_pos := heta_pos
    η_lt_one := heta_lt_one
    proofSize := proofSize
    answerBits := T6.answerBits
    queryCount := fun n => repeatCount n * T6.queryCount n
    Rand := Sample
    randFintype := sampleFintype
    verifier := verifier
    proofSize_pos := ?_
    validProof_iff_satisfiable := ?_
    completeness := ?_
    soundness := ?_
    randomBits_bound := ?_
    proofSize_bound := ?_
    answerBits_bound := T6.answerBits_bound
    queryCount_bound := ?_
    randCard_pos := ?_
    answerBits_pos := T6.answerBits_pos
    queryCount_pos := ?_
    ldrcInputSize_lower := ?_
  }⟩
  · intro n
    dsimp [proofSize]
    exact lt_of_lt_of_le (T6.proofSize_pos n) (le_max_left _ _)
  · intro n φ
    let : Fintype (T6.Rand n) := T6.randFintype n
    let : Fintype (Sample n) := sampleFintype n
    dsimp [verifier]
    rw [PCP.QueryPCPVerifier.padProofSize_hasValidProof_iff]
    change (T6.verifier n).HasValidProof φ ↔ PCP.sizedThreeSATSatisfiable φ
    exact T6.validProof_iff_satisfiable n φ
  · intro n
    let : Fintype (T6.Rand n) := T6.randFintype n
    let : Fintype (Sample n) := sampleFintype n
    dsimp [verifier]
    exact PCP.QueryPCPVerifier.padProofSize_completenessOne
      (queryCountRepeat (T6.verifier n) (sampler n)) _ <|
        queryCountRepeat_completenessOne (T6.verifier n) (sampler n) (T6.completeness n)
  · intro n
    let : Fintype (T6.Rand n) := T6.randFintype n
    let : Fintype (Sample n) := sampleFintype n
    dsimp [verifier]
    exact PCP.QueryPCPVerifier.padProofSize_soundness
      (queryCountRepeat (T6.verifier n) (sampler n)) _ <|
        queryCountRepeat_soundness (T6.verifier n) (sampler n) (T6.soundness n)
  · obtain ⟨baseC, hbaseC_pos, hbaseC⟩ := T6.randomBits_bound
    let C : ℝ := baseC + samplerC * walkScale + 1
    have hC_pos : 0 < C := by
      dsimp [C]
      positivity
    refine ⟨C, hC_pos, ?_⟩
    intro n hn2
    let : Fintype (T6.Rand n) := T6.randFintype n
    let : Fintype (Sample n) := sampleFintype n
    have hbase := hbaseC n hn2
    have hbits := hsampleBits n
    have ht := hrepeatCount_bound n
    have hTLL_nonneg : 0 ≤ theorem7LogLogScale n :=
      le_trans (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
        (theorem6_logLogScale_ge_log_three hn2)
    have hELS_nonneg : 0 ≤ errorLogScale (eta n) :=
      le_trans (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
        (theorem7_errorLogScale_ge_log_three (heta_pos n) (heta_lt_one n))
    have hsample_extra :
        samplerC * (repeatCount n : ℝ) ≤
          samplerC * walkScale * errorLogScale (eta n) := by
      calc samplerC * (repeatCount n : ℝ)
          ≤ samplerC * (walkScale * errorLogScale (eta n)) :=
              mul_le_mul_of_nonneg_left ht hsamplerC_pos.le
        _ = samplerC * walkScale * errorLogScale (eta n) := by ring
    calc
      Real.log ((Fintype.card (Sample n) : ℕ) : ℝ) / Real.log 2
          ≤ Real.log ((Fintype.card (T6.Rand n) : ℕ) : ℝ) / Real.log 2 +
              samplerC * (repeatCount n : ℝ) := hbits
      _ ≤ PCP.logInputSize n + baseC * theorem7LogLogScale n +
              samplerC * walkScale * errorLogScale (eta n) := by
          nlinarith [hbase, hsample_extra]
      _ ≤ PCP.logInputSize n + C * theorem7LogLogScale n +
              C * errorLogScale (eta n) := by
          set S : ℝ := samplerC * walkScale with hSdef
          have hS_nonneg : 0 ≤ S := by
            rw [hSdef]
            positivity
          have hcoefA : baseC ≤ baseC + S + 1 := by linarith
          have hcoefB : S ≤ baseC + S + 1 := by linarith
          have hA := mul_le_mul_of_nonneg_right hcoefA hTLL_nonneg
          have hB := mul_le_mul_of_nonneg_right hcoefB hELS_nonneg
          dsimp [C]
          rw [← hSdef]
          nlinarith [hA, hB]
  · obtain ⟨baseC, hbaseC_pos, hbaseC⟩ := T6.proofSize_bound
    let C : ℝ := baseC + 1
    have hC_pos : 0 < C := by
      dsimp [C]
      positivity
    refine ⟨C, hC_pos, ?_⟩
    intro n hn2
    have hbase := hbaseC n hn2
    have hTLL_ge_log3 := theorem6_logLogScale_ge_log_three hn2
    have hTLL_nonneg : 0 ≤ theorem7LogLogScale n :=
      le_trans (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3))) hTLL_ge_log3
    have hELS_nonneg : 0 ≤ errorLogScale (eta n) :=
      le_trans (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
        (theorem7_errorLogScale_ge_log_three (heta_pos n) (heta_lt_one n))
    have hexp_base_le :
        baseC * theorem7LogLogScale n ≤
          C * theorem7LogLogScale n + C * errorLogScale (eta n) := by
      dsimp [C]
      nlinarith [hTLL_nonneg, hELS_nonneg]
    have hpow_base_le :
        Real.rpow 2 (baseC * theorem7LogLogScale n) ≤
          Real.rpow 2 (C * theorem7LogLogScale n + C * errorLogScale (eta n)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_base_le
    have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hproof_le :
        (T6.proofSize n : ℝ) ≤
          (n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n + C * errorLogScale (eta n)) :=
      hbase.trans (mul_le_mul_of_nonneg_left hpow_base_le hn_nonneg)
    have hexp_nonneg :
        0 ≤ C * theorem7LogLogScale n + C * errorLogScale (eta n) := by
      positivity
    have hrpow_ge_one :
        (1 : ℝ) ≤ Real.rpow 2
          (C * theorem7LogLogScale n + C * errorLogScale (eta n)) :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hexp_nonneg
    have hn_le :
        (n : ℝ) ≤
          (n : ℝ) * Real.rpow 2 (C * theorem7LogLogScale n + C * errorLogScale (eta n)) := by
      calc (n : ℝ) = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * Real.rpow 2
            (C * theorem7LogLogScale n + C * errorLogScale (eta n)) :=
            mul_le_mul_of_nonneg_left hrpow_ge_one hn_nonneg
    dsimp [proofSize]
    rw [Nat.cast_max]
    exact max_le hproof_le hn_le
  · obtain ⟨queryC, hqueryC_pos, hqueryC⟩ := T6.queryCount_bound
    let C : ℝ := queryC * walkScale
    have hC_pos : 0 < C := by
      dsimp [C]
      positivity
    refine ⟨C, hC_pos, ?_⟩
    intro n hn2
    have hq := hqueryC n hn2
    have ht := hrepeatCount_bound n
    calc ((repeatCount n * T6.queryCount n : ℕ) : ℝ)
        = (repeatCount n : ℝ) * (T6.queryCount n : ℝ) := by norm_num
      _ ≤ (repeatCount n : ℝ) * queryC :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ ≤ (walkScale * errorLogScale (eta n)) * queryC :=
          mul_le_mul_of_nonneg_right ht hqueryC_pos.le
      _ = C * errorLogScale (eta n) := by
          dsimp [C]
          ring
  · intro n
    exact hsampleCard_pos n
  · intro n
    exact Nat.mul_pos (hrepeatCount_pos n) (T6.queryCount_pos n)
  · intro n
    dsimp [proofSize]
    have hanswer_one : 1 ≤ T6.answerBits n := T6.answerBits_pos n
    calc n ≤ max (T6.proofSize n) n := le_max_right _ _
      _ = max (T6.proofSize n) n * 1 := by rw [Nat.mul_one]
      _ ≤ max (T6.proofSize n) n * T6.answerBits n :=
          Nat.mul_le_mul_left _ hanswer_one

end

end
end PCP.MRTwoQuery
