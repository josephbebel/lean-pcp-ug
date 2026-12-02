import PCP.GoldreichSudan.Theorem57.MainCode
import PCP.GoldreichSudan.PCPComposition
import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.GoldreichSudan.Theorem22.OuterLines
import PCP.GoldreichSudan.Theorem22.SampledTester
import PCP.GoldreichSudan.Codes.BinaryMessageCode
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find

/-!
# Goldreich–Sudan §2 — the three headline theorems

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file states **Theorem 2.1**, **Theorem 2.2** and
**Theorem 2.3** — the three results §2 advertises — and points to where each is proved in
this component.

* Theorem 2.1 (§5.4): `theorem57` in `PCP.GoldreichSudan.Theorem57.Family`, restated as
  `theorem21` in `PCP.GoldreichSudan.Theorem21`.
* Theorem 2.2 Part 1 (§3.2): the distance-carrying regularized truncated-FS family, with
  integer block length, alphabet, distance and two-query testing with vanishing slack.
* Theorem 2.2 Part 2 (§3.4): the selected-inner binary tester over the truncated-FS family: an
  injective binary linear code with exact tester range, rate, `1/4` distance and uniform
  soundness with vanishing slack.
* Theorem 2.3 (§4.3): `PCPComposition.theorem23`, the corrected Small-PCP theorem.

Part 1 of Theorem 2.2 includes constant relative distance and the rounded integer
block-length bound in a single family whose additive slack tends to zero.
Part 2 has a positive soundness slope uniform in the field, family index and
additive slack, and 1/4 pairwise distance on one vanishing-slack family.
Its explicit binary encoder is injective and linear, with exactly the tester's
codeword range. The binary input-bit count dominates the family index, so
message sizes are unbounded. The whole dimension window shares one field;
the dense-code version is `theorem22_part2_dense` in `PCP.GoldreichSudan.Theorem22.PartTwo`.
Theorem 2.1 is stated in the module `PCP.GoldreichSudan.Theorem21`, which imports this one,
because its proof uses the final rate module, which in turn reuses the parameter lemmas below.
Theorem 2.3 is obtained from the circuit-size-aware version of Harsha–Sudan's Small-PCP
theorem (`ERRATA.md` E49).

## Modeling notes

* **"Distance `Ω(n)`"** is `∃ ρ > 0, ρ ≤ C.minDistance`, with `Code.minDistance` the *relative*
  minimum distance, as everywhere else in this component.
* **"Linear in a suitable sense"**: for the binary codes it is `IsLinearCode` (the
  alphabet *is* the field). For Part 1's large alphabet `Σ = F^ℓ` it is `IsBlockLinearCode` below
  — `F`-linearity of `encode` computed coordinatewise inside the blocks, which is exactly what
  `TruncatedFS.truncEncode_linear` proves for the truncated FS-code.
* **The alphabet of Part 1** is `Σ = F^ℓ` for a finite field `F` that the statement *produces*
  (existentially, together with its `Field`/`Fintype`/`DecidableEq` instances) rather than takes
  as a parameter. GS only asks for a finite field with `|F| = Θ(d)`, and §3.2 chooses it; fixing
  a concrete carrier here would be an artefact. `log|Σ| = ℓ·log|F|`.

## Main results

* `theorem21` — Theorem 2.1, stated in `PCP.GoldreichSudan.Theorem21`.
* `theorem22_part1` — Part 1, with integer length, relative distance and vanishing slack.
  `theorem22_part1_fixedSlack` is the version at a fixed slack, used in the diagonal argument.
  `theorem22_part1_primeField` is the prime-field version, which bounds only the nominal length.
* `theorem22_part2` — Theorem 2.2 Part 2, in its asymptotic additive form.
* `theorem23'` — corrected Theorem 2.3, proved from
  `PCPComposition.theorem23`.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators

noncomputable section

/-- **"Linear in a suitable sense"** for a code over a block alphabet
`Σ = F^ℓ`: the encoding is `F`-linear when the blocks are read coordinatewise as tuples of field
elements. This is the form `TruncatedFS.truncEncode_linear` establishes for the truncated
FS-code, before it is flattened to the `F`-alphabet `Code` of `TruncatedFS.truncCode`. -/
def IsBlockLinearCode {F : Type*} [Field F] {ℓ k n : ℕ} (C : Code (Sym F ℓ) k n) : Prop :=
  ∀ (a b : F) (p q : Fin k → Sym F ℓ),
    C.encode (a • p + b • q) = a • C.encode p + b • C.encode q

/-! ## Theorem 2.1

The declaration `theorem21` is in `PCP.GoldreichSudan.Theorem21`, a module that imports this one,
so that it can use the final balanced-family construction while the rate proof reuses
the Theorem-2.2 parameter lemmas below. Its statement keeps the paper's
`Omega(epsilon) - o(1)` tester soundness rather than an exact finite statement. -/

/-! ## Theorem 2.2 -/

/-! **Theorem 2.2, Part 1**:

> For every `c > 0.5` and infinitely many `k`'s, there exist locally testable codes with
> non-binary alphabet `Σ` such that `n = exp((log k)^c)·k = k^{1+o(1)}` and
> `log|Σ| = exp((log k)^c) = k^{o(1)}`. Furthermore, the tester makes two queries.
> [… ] the codes are linear in a suitable sense and have distance `Ω(n)`.

This is §3.2's randomly truncated FS-code: `TruncatedFS.truncCode` with the two-query
`TruncatedFS.truncTester`, whose query count `2` is structural (`LinearCodewordTester F n (d+1) 2
(TruncRand R)`) and whose perfect completeness is
`truncTester_perfectCompleteness`.

The theorem is stated below after the parameter lemmas used in its proof.  Its block-family and
additive `RejectsFar` conclusion keep the paper's asymptotic quantifiers. -/

/-! ### Part 1 in block-code form

The declarations below keep the paper's message scale `K = |P_{m,d}|/(d+1)`, block alphabet
`F^(d+1)`, and additive `RejectsFar` soundness.  They hold for all large parameters of the
parameter-one construction, and do not claim exact finite local testability. -/

theorem theorem22_part1_subcritical_growth (A c : ℝ) (hA : 0 < A) (hc : 1 / 2 < c) :
    ∀ᶠ S : ℝ in Filter.atTop,
      A * Real.sqrt S * Real.log S ≤ S ^ c := by
  let ε : ℝ := (c - 1 / 2) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hpow : ∀ᶠ S : ℝ in Filter.atTop, A / ε ≤ S ^ ε := by
    exact (tendsto_rpow_atTop hε).eventually_ge_atTop _
  filter_upwards [hpow, Filter.eventually_ge_atTop (Real.exp 1)] with S hpow hS
  have hSpos : 0 < S := lt_of_lt_of_le (Real.exp_pos 1) hS
  have hlogSpos : 0 < Real.log S := by
    apply Real.log_pos
    have : (1 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact lt_of_lt_of_le this hS
  have hlogSone : (1 : ℝ) ≤ Real.log S := by
    have h := Real.log_le_log (Real.exp_pos 1) hS
    simpa using h
  have hlogS : Real.log S ≤ S ^ ε / ε :=
    Real.log_le_rpow_div hSpos.le hε
  have hterm : A * Real.sqrt S * Real.log S ≤
      A * Real.sqrt S * (S ^ ε / ε) := by
    exact mul_le_mul_of_nonneg_left hlogS (by positivity)
  calc
    A * Real.sqrt S * Real.log S ≤
        A * Real.sqrt S * (S ^ ε / ε) := hterm
    _ = (A / ε) * (S ^ (1 / 2 : ℝ) * S ^ ε) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ = (A / ε) * S ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.rpow_add hSpos]
    _ ≤ S ^ ε * S ^ ((1 / 2 : ℝ) + ε) := by
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = S ^ ((1 / 2 : ℝ) + ε + ε) := by
      calc
        S ^ ε * S ^ ((1 / 2 : ℝ) + ε) =
            S ^ ((1 / 2 : ℝ) + ε) * S ^ ε := by ring
        _ = S ^ (((1 / 2 : ℝ) + ε) + ε) :=
          (Real.rpow_add hSpos _ _).symm
    _ = S ^ c := by
      congr 1
      dsimp [ε]
      ring

theorem theorem22_part1_logK_tendsto :
    Filter.Tendsto (fun m : ℕ => Real.log (messageLength m (m ^ m)))
      Filter.atTop Filter.atTop := by
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [hlogtend.eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 : ℝ),
    Filter.eventually_ge_atTop 2] with m hlog hm hmn
  have hlow := logK_lower hmn
  have hcoef : 0 ≤ (m : ℝ) * (m : ℝ) - 2 * (m : ℝ) - 1 := by
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hlog hcoef
  nlinarith [hprod]

theorem theorem22_part1_alphabet_core (c : ℝ) (hc : 1 / 2 < c) :
    ∀ᶠ m : ℕ in Filter.atTop,
      2 * (m : ℝ) * Real.log m + 15 ≤
        (Real.log (messageLength m (m ^ m))) ^ c := by
  let δ : ℝ := (2 * c - 1) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hpow : ∀ᶠ m : ℕ in Filter.atTop,
      2 / δ + 15 ≤ (m : ℝ) ^ δ := by
    exact ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow, hlogtend.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 8] with m hpow hlogm hm
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlogmBound : Real.log (m : ℝ) ≤ (m : ℝ) ^ δ / δ :=
    Real.log_natCast_le_rpow_div m hδ
  have hbasePow : 1 ≤ (m : ℝ) ^ (1 + δ) := by
    simpa using Real.one_le_rpow hmR (by positivity : 0 ≤ (1 + δ))
  have hmain : 2 * (m : ℝ) * Real.log m + 15 ≤
      (2 / δ + 15) * (m : ℝ) ^ (1 + δ) := by
    have hpowNonneg : 0 ≤ (m : ℝ) ^ δ := by positivity
    have hmul : 2 * (m : ℝ) * Real.log m ≤
        (2 / δ) * (m : ℝ) ^ (1 + δ) := by
      have hmul' := mul_le_mul_of_nonneg_left hlogmBound
        (by positivity : 0 ≤ 2 * (m : ℝ))
      have hrpow : (m : ℝ) * (m : ℝ) ^ δ = (m : ℝ) ^ (1 + δ) := by
        calc
          (m : ℝ) * (m : ℝ) ^ δ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ δ := by
            rw [Real.rpow_one]
          _ = (m : ℝ) ^ (1 + δ) := (Real.rpow_add (by positivity) _ _).symm
      calc
        2 * (m : ℝ) * Real.log m ≤
            (2 * (m : ℝ)) * ((m : ℝ) ^ δ / δ) := by simpa [mul_assoc] using hmul'
        _ = (2 / δ) * ((m : ℝ) * (m : ℝ) ^ δ) := by ring
        _ = (2 / δ) * (m : ℝ) ^ (1 + δ) := by rw [hrpow]
    nlinarith [hmul, hbasePow]
  have hpowProduct : (2 / δ + 15) * (m : ℝ) ^ (1 + δ) ≤
      (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ := by
    calc
      (2 / δ + 15) * (m : ℝ) ^ (1 + δ) ≤
          (m : ℝ) ^ δ * (m : ℝ) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ := by ring
  have hpowSum : (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ =
      (m : ℝ) ^ (1 + 2 * δ) := by
    rw [← Real.rpow_add (by positivity : 0 < (m : ℝ))]
    congr 1
    ring
  have hlow := logK_lower (show 2 ≤ m by omega)
  have hlogm4 : (4 : ℝ) ≤ Real.log m := hlogm
  have hcoef : 0 ≤ (m : ℝ) * (m : ℝ) - 2 * (m : ℝ) - 1 := by
    have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hlogm4 hcoef
  have hxm : 8 * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    exact mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)
      (by positivity)
  have hquad : (m : ℝ) ^ 2 ≤
      4 * ((m : ℝ) * (m : ℝ) - 2 * (m : ℝ) - 1) - 2 := by
    nlinarith [hxm]
  have hSsquareNat : (m : ℝ) ^ 2 ≤ Real.log (messageLength m (m ^ m)) := by
    nlinarith [hprod, hlow, hquad]
  have hSsquare : (m : ℝ) ^ (2 : ℝ) ≤ Real.log (messageLength m (m ^ m)) := by
    convert hSsquareNat using 1 <;> norm_num [Real.rpow_natCast]
  have hSc : (m : ℝ) ^ (2 * c) ≤
      (Real.log (messageLength m (m ^ m))) ^ c := by
    calc
      (m : ℝ) ^ (2 * c) = ((m : ℝ) ^ (2 : ℝ)) ^ c :=
        Real.rpow_mul (by positivity : 0 ≤ (m : ℝ)) _ _
      _ ≤ (Real.log (messageLength m (m ^ m))) ^ c :=
        Real.rpow_le_rpow (by positivity) hSsquare (by linarith)
  have hExponent : 1 + 2 * δ = 2 * c := by
    dsimp [δ]
    ring
  calc
    2 * (m : ℝ) * Real.log m + 15 ≤
        (2 / δ + 15) * (m : ℝ) ^ (1 + δ) := hmain
    _ ≤ (m : ℝ) ^ (1 + δ) * (m : ℝ) ^ δ := hpowProduct
    _ = (m : ℝ) ^ (1 + 2 * δ) := hpowSum
    _ = (m : ℝ) ^ (2 * c) := by rw [hExponent]
    _ ≤ (Real.log (messageLength m (m ^ m))) ^ c := hSc

theorem theorem22_part1_alphabet_bound (c : ℝ) (hc : 1 / 2 < c) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q : ℕ, 2 ≤ m →
      8192 * m ^ m ≤ q → q ≤ 16384 * m ^ m →
      (((m ^ m : ℕ) : ℝ) + 1) * Real.log q ≤
        Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) := by
  have hcore := theorem22_part1_alphabet_core c hc
  have hlogtend : Filter.Tendsto (fun m : ℕ => Real.log m) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcore, hlogtend.eventually_ge_atTop 4,
    Filter.eventually_ge_atTop 2] with m hcore hlogm hm
  intro q hm2 hqLower hqUpper
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hqLowerR : (8192 : ℝ) * (m : ℝ) ^ m ≤ (q : ℝ) := by
    exact_mod_cast hqLower
  have hqUpperR : (q : ℝ) ≤ (16384 : ℝ) * (m : ℝ) ^ m := by
    exact_mod_cast hqUpper
  have hmPow : (1 : ℝ) ≤ (m : ℝ) ^ m := one_le_pow₀ hmR
  have hqOne : (1 : ℝ) < (q : ℝ) := by
    have hbase : (1 : ℝ) < 8192 * (m : ℝ) ^ m := by nlinarith
    exact lt_of_lt_of_le hbase hqLowerR
  have hqpos : 0 < (q : ℝ) := lt_trans (by norm_num) hqOne
  have hlog16384 : Real.log (16384 : ℝ) ≤ 14 := by
    calc
      Real.log (16384 : ℝ) = (14 : ℝ) * Real.log 2 := by
        rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
        norm_num
      _ ≤ (14 : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith) (by norm_num)
      _ = 14 := by norm_num
  have hlogq : Real.log (q : ℝ) ≤ 14 + (m : ℝ) * Real.log m := by
    have h := Real.log_le_log hqpos hqUpperR
    have hprod : Real.log ((16384 : ℝ) * (m : ℝ) ^ m) =
        Real.log 16384 + (m : ℝ) * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [hprod] at h
    nlinarith [hlog16384]
  have hcast : ((m ^ m : ℕ) : ℝ) = (m : ℝ) ^ m := by
    push_cast
    ring
  have hsmall : ((m ^ m : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) ^ m := by
    rw [hcast]
    nlinarith
  have hlogFirst : Real.log (((m ^ m : ℕ) : ℝ) + 1) ≤
      1 + (m : ℝ) * Real.log m := by
    have h := Real.log_le_log (by positivity) hsmall
    have hprod : Real.log (2 * (m : ℝ) ^ m) =
        Real.log 2 + (m : ℝ) * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [hprod] at h
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    nlinarith
  have hlogqpos : 0 < Real.log (q : ℝ) := Real.log_pos hqOne
  have hloglogq : Real.log (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hlogqpos
    linarith
  have hLpos : 0 < (((m ^ m : ℕ) : ℝ) + 1) * Real.log q := by positivity
  have hlogL : Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) =
      Real.log (((m ^ m : ℕ) : ℝ) + 1) + Real.log (Real.log q) := by
    rw [Real.log_mul (by positivity) hlogqpos.ne']
  have hlogLbound : Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) ≤
      15 + 2 * (m : ℝ) * Real.log m := by
    rw [hlogL]
    nlinarith [hlogFirst, hlogq, hloglogq]
  have hlogLfinal : Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) ≤
      (Real.log (messageLength m (m ^ m))) ^ c := by
    calc
      Real.log ((((m ^ m : ℕ) : ℝ) + 1) * Real.log q) ≤
          2 * (m : ℝ) * Real.log m + 15 := by linarith
      _ ≤ (Real.log (messageLength m (m ^ m))) ^ c := hcore
  exact Real.le_exp_of_log_le hlogLfinal

/-- The prime-field Part-1 construction.

For each fixed additive slack `γ`, the construction eventually supplies a prime field, a
two-query block code `P_{m,m^m} → (F^(m^m+1))^n`, the paper's real block-normalized message
parameter `messageLength`, the almost-linear length bound, the subpolynomial block alphabet, and
the additive `RejectsFar` tester conclusion.  This is not an exact finite
`LocallyTestable` statement: the paper proves `Ω(ε)-o(1)` soundness, represented here by
`RejectsFar ... (1/4096) γ`. This version bounds the nominal sampling length
and does not include distance. The distance-carrying fixed-slack version is
`theorem22_part1_fixedSlack` below; `theorem22_part1` has vanishing slack. -/
theorem theorem22_part1_primeField (c γ : ℝ)
    (hc : 1 / 2 < c) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ q : ℕ, ∃ hqprime : Nat.Prime q,
        letI : Fact (Nat.Prime q) := ⟨hqprime⟩
        8192 * m ^ m ≤ q ∧ q ≤ 16384 * m ^ m ∧
          (q : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ n : ℕ, 0 < n ∧
            truncLength (320 / γ) q m ≤ (n : ℝ) ∧
            (n : ℝ) ≤ truncLength (320 / γ) q m + 1 ∧
            truncLength (320 / γ) q m ≤
              Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
                messageLength m (m ^ m) ∧
            (((m ^ m : ℕ) : ℝ) + 1) * Real.log q ≤
              Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) ∧
            ∃ R : Fin n → Line (ZMod q) m,
              BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
              BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                truncCodewords (d := m ^ m) R ∧
              (truncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  obtain ⟨A, hA, hfamily⟩ :=
    eventually_primeField_parameter_one_paperScale_blockFamily γ hγ hγ1
  have hgrowthBase := theorem22_part1_subcritical_growth A c hA hc
  have hgrowth := theorem22_part1_logK_tendsto.eventually hgrowthBase
  have halphabet := theorem22_part1_alphabet_bound c hc
  filter_upwards [hfamily, hgrowth, halphabet, Filter.eventually_ge_atTop 2] with
      m hfamily hgrowth halphabet hm2
  obtain ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper, hrate,
    R, hRlin, hRwords, hRfar⟩ := hfamily
  letI : Fact (Nat.Prime q) := ⟨hqprime⟩
  have hKpos : 0 < messageLength m (m ^ m) := messageLength_pos _ _
  have hrateExp :
      Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
          Real.log (Real.log (messageLength m (m ^ m)))) *
          messageLength m (m ^ m) ≤
        Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
          messageLength m (m ^ m) := by
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hgrowth) hKpos.le
  have hrate' := hrate.trans hrateExp
  have halphabet' := halphabet q hm2 hqLower hqUpper
  refine ⟨q, hqprime, hqLower, hqUpper, hqSize, n, hnpos, hnLower, hnUpper,
    hrate', halphabet', R, hRlin, hRwords, hRfar⟩

/-- With `K = messageLength m (m^m)`, eventually in `m`,
`exp(A·√(log K)·log log K)·K + 1 ≤ exp((log K)^c)·K`; the `+ 1` absorbs the ceiling rounding of
the block length. -/
theorem theorem22_part1_rounded_growth (A c : ℝ) (hA : 0 < A) (hc : 1 / 2 < c) :
    ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (A * Real.sqrt (Real.log (messageLength m (m ^ m))) *
        Real.log (Real.log (messageLength m (m ^ m)))) * messageLength m (m ^ m) + 1 ≤
      Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) * messageLength m (m ^ m) := by
  have hgrowth := theorem22_part1_logK_tendsto.eventually
    (theorem22_part1_subcritical_growth (A + 1) c (by linarith) hc)
  filter_upwards [hgrowth, theorem22_part1_logK_tendsto.eventually_ge_atTop (Real.exp 1)]
    with m hgrowth hS
  let K := messageLength m (m ^ m)
  let S := Real.log K
  have hKpos : 0 < K := messageLength_pos _ _
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hSone : 1 ≤ S := by
    change 1 ≤ Real.log (messageLength m (m ^ m))
    linarith
  have hKone : 1 ≤ K := by
    have h := Real.log_le_sub_one_of_pos hKpos
    change 1 ≤ Real.log K at hSone
    linarith
  have hlogS : 1 ≤ Real.log S := by
    have h := Real.log_le_log (Real.exp_pos 1) hS
    rw [Real.log_exp] at h
    exact h
  have hsqrt : 1 ≤ Real.sqrt S := by
    have h := Real.sqrt_le_sqrt hSone
    simp only [Real.sqrt_one] at h
    exact h
  have hX : 1 ≤ Real.sqrt S * Real.log S := by
    nlinarith
  have hE : 1 ≤ Real.exp (A * Real.sqrt S * Real.log S) := by
    apply Real.one_le_exp_iff.mpr
    positivity
  have hmass : 1 ≤ Real.exp (A * Real.sqrt S * Real.log S) * K := by
    nlinarith
  change Real.exp (A * Real.sqrt S * Real.log S) * K + 1 ≤ _
  calc
    _ ≤ 2 * (Real.exp (A * Real.sqrt S * Real.log S) * K) := by linarith
    _ ≤ Real.exp (A * Real.sqrt S * Real.log S + 1) * K := by
      rw [Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_right hexp1 (by positivity :
        0 ≤ Real.exp (A * Real.sqrt S * Real.log S) * K)]
    _ ≤ Real.exp ((A + 1) * Real.sqrt S * Real.log S) * K := by
      apply mul_le_mul_of_nonneg_right _ hKpos.le
      apply Real.exp_le_exp.mpr
      nlinarith
    _ ≤ Real.exp (S ^ c) * K :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hgrowth) hKpos.le

/-- Goldreich--Sudan Theorem 2.2(1) at each fixed additive slack, with integer block length,
constant relative distance, and the concrete two-query tester. The field is
chosen from the characteristic-two family, which the paper permits. -/
theorem theorem22_part1_fixedSlack (c γ : ℝ)
    (hc : 1 / 2 < c) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ kPP : ℕ, ∃ _hkPP : kPP ≠ 0,
        letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
        letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
        8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
          Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
          (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
          ∃ n : ℕ, 0 < n ∧
            truncLength (640 / γ) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
            (n : ℝ) ≤ truncLength (640 / γ) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
            (n : ℝ) ≤ Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
              messageLength m (m ^ m) ∧
            (((m ^ m : ℕ) : ℝ) + 1) * Real.log (Fintype.card (GaloisField 2 kPP)) ≤
              Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) ∧
            ∃ R : Fin n → Line (GaloisField 2 kPP) m,
              BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
              BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                truncCodewords (d := m ^ m) R ∧
              (∀ x y : Fin (Fintype.card (ExpLE m (m ^ m))) → GaloisField 2 kPP,
                x ≠ y → (9 / 10 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                  ((truncBlockCode (m ^ m) R).encode x)
                  ((truncBlockCode (m ^ m) R).encode y)) ∧
              (paperRegularizedTruncTester (d := m ^ m) R).PerfectCompleteness
                (truncCodewords (d := m ^ m) R) ∧
              (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
                (truncCodewords (d := m ^ m) R) (1 / 4096) γ := by
  have hη : 0 < γ / 2 := by positivity
  have hη34 : γ / 2 < 3 / 4 := by linarith
  have hC : 320 / (γ / 2) = 640 / γ := by field_simp; ring
  obtain ⟨A, hA, hrate⟩ := parameterSetting_one_window (640 / γ) (by positivity)
  have hfamily := eventually_galoisField_parameter_one_paperScale_good_truncTester
    (γ / 2) hη hη34
  have hgrowth := theorem22_part1_rounded_growth A c hA hc
  have halphabet := theorem22_part1_alphabet_bound c hc
  filter_upwards [hfamily, hrate, hgrowth, halphabet, Filter.eventually_ge_atTop 2]
    with m hfamily hrate hgrowth halphabet hm2
  obtain ⟨kPP, hkPP, hqLower, hqUpper, hqSize, n, hn, hnLower, hnUpper,
    R, hR, _, hdistance⟩ := hfamily
  let : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
  rw [hC] at hnLower hnUpper
  have hnominal := hrate (Fintype.card (GaloisField 2 kPP)) hm2 hqLower hqUpper.le
  have hactual := (hnUpper.trans (add_le_add hnominal (le_refl 1))).trans hgrowth
  have halphabet' := halphabet (Fintype.card (GaloisField 2 kPP)) hm2 hqLower hqUpper.le
  refine ⟨kPP, hkPP, hqLower, hqUpper, hqSize, n, hn, hnLower, hnUpper,
    hactual, halphabet', R, truncBlockCode_isBlockLinearCode (m ^ m) R,
    truncBlockCode_codewords_eq (m ^ m) R, hdistance,
    paperRegularizedTruncTester_perfectCompleteness (m ^ m) R, ?_⟩
  intro w
  have h := hR w
  linarith

/-- Diagonal selection on all sufficiently large dimensions: fixed positive
slack bounds yield one slack function tending to zero. -/
theorem exists_vanishingSlack_of_eventually (P : ℕ → ℝ → Prop)
    (hP : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ᶠ m : ℕ in Filter.atTop, P m γ) :
    ∃ γ : ℕ → ℝ, (∀ m, 0 < γ m ∧ γ m < 1) ∧
      Filter.Tendsto γ Filter.atTop (nhds 0) ∧
      ∀ᶠ m : ℕ in Filter.atTop, P m (γ m) := by
  classical
  let δ : ℕ → ℝ := fun j => (1 / 2) * (1 / ((j : ℝ) + 1))
  have hδ : ∀ j, 0 < δ j ∧ δ j < 1 := by
    intro j
    have hunit : 1 / ((j : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith [Nat.cast_nonneg (α := ℝ) j]
    dsimp only [δ]
    constructor
    · positivity
    · linarith
  have hthreshold : ∀ j, ∃ N : ℕ, ∀ m, N ≤ m → P m (δ j) := by
    intro j
    exact Filter.eventually_atTop.mp (hP (δ j) (hδ j).1 (hδ j).2)
  choose N hN using hthreshold
  let stage : ℕ → ℕ := fun m => Nat.findGreatest (fun j => N j ≤ m) m
  have hstage : Filter.Tendsto stage Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro j
    filter_upwards [Filter.eventually_ge_atTop (max j (N j))] with m hm
    exact Nat.le_findGreatest ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)
  have hδzero : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at h
    exact h
  refine ⟨fun m => δ (stage m), fun m => hδ (stage m), hδzero.comp hstage, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (N 0)] with m hm
  exact hN (stage m) m (Nat.findGreatest_spec (P := fun j => N j ≤ m) (Nat.zero_le m) hm)

/-- A single Part-1 family with additive rejection slack tending to zero. -/
theorem theorem22_part1 (c : ℝ) (hc : 1 / 2 < c) :
    ∃ γ : ℕ → ℝ, (∀ m, 0 < γ m ∧ γ m < 1) ∧
      Filter.Tendsto γ Filter.atTop (nhds 0) ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        ∃ kPP : ℕ, ∃ _hkPP : kPP ≠ 0,
          letI : Fintype (GaloisField 2 kPP) := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 kPP) := Classical.decEq _
          8192 * m ^ m ≤ Fintype.card (GaloisField 2 kPP) ∧
            Fintype.card (GaloisField 2 kPP) < 16384 * m ^ m ∧
            (Fintype.card (GaloisField 2 kPP) : ℝ) < Real.exp ((m : ℝ) ^ m) ∧
            ∃ n : ℕ, 0 < n ∧
              truncLength (640 / γ m) (Fintype.card (GaloisField 2 kPP)) m ≤ (n : ℝ) ∧
              (n : ℝ) ≤ truncLength (640 / γ m) (Fintype.card (GaloisField 2 kPP)) m + 1 ∧
              (n : ℝ) ≤ Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) *
                messageLength m (m ^ m) ∧
              (((m ^ m : ℕ) : ℝ) + 1) * Real.log (Fintype.card (GaloisField 2 kPP)) ≤
                Real.exp ((Real.log (messageLength m (m ^ m))) ^ c) ∧
              ∃ R : Fin n → Line (GaloisField 2 kPP) m,
                BlockCode.IsBlockLinearCode (truncBlockCode (d := m ^ m) R) ∧
                BlockCode.codewords (truncBlockCode (d := m ^ m) R) =
                  truncCodewords (d := m ^ m) R ∧
                (∀ x y : Fin (Fintype.card (ExpLE m (m ^ m))) → GaloisField 2 kPP,
                  x ≠ y → (9 / 10 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                    ((truncBlockCode (m ^ m) R).encode x)
                    ((truncBlockCode (m ^ m) R).encode y)) ∧
                (paperRegularizedTruncTester (d := m ^ m) R).PerfectCompleteness
                  (truncCodewords (d := m ^ m) R) ∧
                (paperRegularizedTruncTester (d := m ^ m) R).RejectsFar
                  (truncCodewords (d := m ^ m) R) (1 / 4096) (γ m) := by
  have h := exists_vanishingSlack_of_eventually _
    (fun γ hγ hγ1 => theorem22_part1_fixedSlack c γ hc hγ hγ1)
  exact h

/-- Goldreich--Sudan Theorem 2.2, Part 2, in binary additive form.

The degree parameter is fixed before the additive slack `γ`. For each such slack,
the construction eventually supplies the concrete
characteristic-two field, sampled line family, exact binary output-rate inequality, and the
finite §3.4 binary tester.  Its rejection function retains the paper's additive `γ` term and does
not claim a stronger exact finite `LocallyTestable` statement. -/
theorem theorem22_part2_uniformBlockSampler (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ, 1 < e ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∀ᶠ h : ℕ in Filter.atTop,
        ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
          letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
          ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Line (GaloisField 2 k'') (h ^ 2),
            100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
              ∃ hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e),
                (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                    (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ ∧
                  Probability.avg (fun r : Fin (h ^ 2) → GaloisField 2 k'' =>
                    if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
                  (Fintype.card
                      ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                        (Fin k'' → ZMod 2)) : ℝ) <
                    ((Nat.choose (h ^ 2 + ((h ^ 2) ^ e - 1)) (h ^ 2) * k'' : ℕ) : ℝ) ^ c ∧
                  ∃ s : Finset (GaloisField 2 k''),
                    s.card = 2 * e + 1 ∧ 0 ∉ s ∧
                    ∃ (InnerRand : Type) (_ : Fintype InnerRand) (cConcat : ℝ),
                      0 < cConcat ∧
                      0 < min 1 (cConcat * (1 / 4096 : ℝ) / 2) /
                        ((2 * s.card + innerQueryCount (2 * e)) + 2 : ℕ) ∧
                      Nonempty (CodewordTester (ZMod 2)
                        (binaryCodewordsFin (gfBasis k'' hk'') hdegree R)
                        ((2 * s.card + innerQueryCount (2 * e)) + 3)
                        (BinaryMixedRand (GaloisField 2 k'') n h (2 * e) k''
                          (2 * s.card + innerQueryCount (2 * e))
                          (ConcatTesterRand R h (2 * e) InnerRand))
                        (fun ε =>
                          (min 1 (cConcat * (1 / 4096 : ℝ) / 2) * ε -
                              cConcat * γ / 2) /
                            ((2 * s.card + innerQueryCount (2 * e)) + 2 : ℕ))) := by
  obtain ⟨e, he, hfamily⟩ :=
    exists_parameter_two_paperScale_good_binary_rate c hc
  refine ⟨e, he, ?_⟩
  intro γ hγ hγ1
  filter_upwards [hfamily γ hγ hγ1] with h hdata
  obtain ⟨k'', hk'', _, _, hinner, hdegree, hdimensions⟩ := hdata
  obtain ⟨n, hn, R, hR, huncovered, _, hrate⟩ := hdimensions (h ^ 2) le_rfl (by omega)
  letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd' : 0 < 2 * e := Nat.mul_pos (by norm_num) (by omega)
  have hρ : γ / 10 < 1 := by linarith
  obtain ⟨s, hsCard, hsZero, InnerRand, instInnerRand, cConcat, hcConcat,
      hcoefficient, htester⟩ :=
    exists_binaryCodewordTester_additive
      (GaloisField 2 k'') k'' h (2 * e) (gfBasis k'' hk'')
      hd' hinner hdegree R hρ huncovered (by norm_num) hR
  exact ⟨k'', hk'', n, hn, R, hinner, hdegree, hR, huncovered, hrate,
    s, hsCard, hsZero, InnerRand, instInnerRand, cConcat, hcConcat,
    hcoefficient, htester⟩

/-- The binary input-bit count dominates the family index throughout the window. -/
theorem partTwo_messageLength_ge_index {e h k m : ℕ}
    (he : 0 < e) (hk : 0 < k) (hmLower : h ^ 2 ≤ m) :
    h ≤ Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k := by
  by_cases hh : h = 0
  · subst h
    exact Nat.zero_le _
  have hhOne : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh
  have hm : 1 ≤ h ^ 2 := one_le_pow₀ hhOne
  have hdim : 1 ≤ m := hm.trans hmLower
  have hp : 1 ≤ (h ^ 2) ^ e := one_le_pow₀ hm
  have hpower : h ≤ (h ^ 2) ^ e :=
    (le_self_pow hhOne (by decide : (2 : ℕ) ≠ 0)).trans (le_self_pow hm he.ne')
  have hchoose := Nat.choose_le_choose ((h ^ 2) ^ e - 1)
    (show ((h ^ 2) ^ e - 1) + 1 ≤ m + ((h ^ 2) ^ e - 1) by omega)
  rw [Nat.choose_succ_self_right, Nat.sub_add_cancel hp] at hchoose
  rw [card_expLE]
  have hmult := Nat.mul_le_mul_left
    (Nat.choose (m + ((h ^ 2) ^ e - 1)) ((h ^ 2) ^ e - 1)) (show 1 ≤ k from hk)
  simp only [mul_one] at hmult
  exact (hpower.trans hchoose).trans hmult

/-- Goldreich--Sudan Theorem 2.2(2) at each fixed slack: the selected-inner binary tester has a
uniform positive slope, with degree fixed before slack, exact binary length and
1/4 pairwise message distance on the same family. The binary encoder is
injective and linear, and its range is exactly the tester's codeword set.
One field supplies the full family for every outer dimension in [h^2,2*h^2].
The vanishing-slack version is `theorem22_part2` below. -/
theorem theorem22_part2_fixedSlack (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ, 1 < e ∧
      0 < PartTwoSampledInner.binaryUniformCoefficient (2 * e) (1 / 4096) ∧
      ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∀ᶠ h : ℕ in Filter.atTop,
        ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
          letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
          letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
          8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
            Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
            100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
            ∃ hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e),
              ∀ m : ℕ, h ^ 2 ≤ m → m ≤ 2 * h ^ 2 →
                ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Line (GaloisField 2 k'') m,
                  (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                      (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) γ ∧
                    Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                      if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ / 10 ∧
                    IsLinearCode (binaryMessageCode (gfBasis k'' hk'') hdegree R) ∧
                    h ≤ Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' ∧
                    (binaryMessageCode (gfBasis k'' hk'') hdegree R).codewords =
                      binaryCodewordsFin (gfBasis k'' hk'') hdegree R ∧
                    Function.Injective (binaryMessageCode (gfBasis k'' hk'') hdegree R).encode ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'') → ZMod 2,
                      x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                        ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode x)
                        ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode y)) ∧
                    (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1))) → GaloisField 2 k'',
                      x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                        (binaryEncode (gfBasis k'' hk'') hdegree R
                          (msgPoly ((h ^ 2) ^ e - 1)
                            (fun a => x (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))
                        (binaryEncode (gfBasis k'' hk'') hdegree R
                          (msgPoly ((h ^ 2) ^ e - 1)
                            (fun a => y (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))) ∧
                    (Fintype.card
                        ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                          (Fin k'' → ZMod 2)) : ℝ) <
                      ((Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' : ℕ) : ℝ) ^ c ∧
                    ∃ s : Finset (GaloisField 2 k''),
                      s.card = 2 * e + 1 ∧ 0 ∉ s ∧
                      ∃ (InnerRand : Type) (_ : Fintype InnerRand),
                        Nonempty (CodewordTester (ZMod 2)
                          (binaryCodewordsFin (gfBasis k'' hk'') hdegree R)
                          (2 * s.card + innerQueryCount (2 * e) + 3)
                          (BinaryMixedRand (GaloisField 2 k'') n h (2 * e) k''
                            (2 * s.card + innerQueryCount (2 * e))
                            (PartTwoSampledInner.SampledConcatRand R h (2 * e) InnerRand))
                          (fun ε => PartTwoSampledInner.binaryUniformCoefficient
                            (2 * e) (1 / 4096) * ε - γ)) := by
  obtain ⟨e, he, hfamily⟩ := exists_parameter_two_paperScale_good_binary_rate c hc
  have hd' : 0 < 2 * e := Nat.mul_pos (by norm_num) (by omega)
  refine ⟨e, he, ?_, ?_⟩
  · unfold PartTwoSampledInner.binaryUniformCoefficient innerUniformCoefficient
    positivity
  intro γ hγ hγ1
  filter_upwards [hfamily γ hγ hγ1] with h hdata
  obtain ⟨k'', hk'', hqLower, hqUpper, hinner, hdegree, hdimensions⟩ := hdata
  let : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
  let : DecidableEq (GaloisField 2 k'') := Classical.decEq _
  refine ⟨k'', hk'', hqLower, hqUpper, hinner, hdegree, ?_⟩
  intro m hmLower hmUpper
  obtain ⟨n, hn, R, hR, huncovered, hdistance, hrate⟩ := hdimensions m hmLower hmUpper
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hρ : γ / 10 < 1 := by linarith
  obtain ⟨s, hsCard, hsZero, InnerRand, instInnerRand, htester⟩ :=
    PartTwoSampledInner.exists_sampledBinaryTester (gfBasis k'' hk'')
      hd' hinner hdegree R hρ huncovered (by norm_num) hγ.le hR
  have hbinaryDistance :
      ∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'') → ZMod 2,
        x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
          ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode x)
          ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode y) := by
    intro x y hxy
    have hdiff : basisDecodeVector (gfBasis k'' hk'') x ≠
        basisDecodeVector (gfBasis k'' hk'') y :=
      fun heq => hxy (basisDecodeVector_injective (gfBasis k'' hk'') heq)
    have hdist := hdistance _ _ hdiff
    dsimp only [binaryMessageCode]
    rw [PCP.RobustLTC.Proximity.relativeDistance_comp_equiv]
    exact hdist
  have hinjective : Function.Injective
      (binaryMessageCode (gfBasis k'' hk'') hdegree R).encode := by
    intro x y heq
    by_contra hxy
    have hdist := hbinaryDistance x y hxy
    rw [heq] at hdist
    norm_num [PCP.RobustLTC.relativeDistance] at hdist
  have hmessageSize : Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) =
      Nat.choose (m + ((h ^ 2) ^ e - 1)) m := by
    rw [card_expLE]
    exact Nat.choose_symm_add.symm
  rw [← hmessageSize] at hrate
  exact ⟨n, hn, R, hR, huncovered,
    binaryMessageCode_isLinearCode (gfBasis k'' hk'') hdegree R,
    partTwo_messageLength_ge_index (by omega) (Nat.pos_of_ne_zero hk'') hmLower,
    binaryMessageCode_codewords_eq (gfBasis k'' hk'') hdegree R,
    hinjective, hbinaryDistance, hdistance, hrate,
    s, hsCard, hsZero, InnerRand, instInnerRand, htester⟩

/-- A single Part-2 binary family throughout the dimension windows, with constant
distance, fixed query count, uniform positive soundness and vanishing additive slack. -/
theorem theorem22_part2 (c : ℝ) (hc : 1 < c) :
    ∃ e : ℕ, 1 < e ∧
      0 < PartTwoSampledInner.binaryUniformCoefficient (2 * e) (1 / 4096) ∧
      ∃ γ : ℕ → ℝ, (∀ h, 0 < γ h ∧ γ h < 1) ∧
        Filter.Tendsto γ Filter.atTop (nhds 0) ∧
        ∀ᶠ h : ℕ in Filter.atTop,
          ∃ k'' : ℕ, ∃ hk'' : k'' ≠ 0,
            letI : Fintype (GaloisField 2 k'') := Fintype.ofFinite _
            letI : DecidableEq (GaloisField 2 k'') := Classical.decEq _
            8192 * (h ^ 2) ^ e ≤ Fintype.card (GaloisField 2 k'') ∧
              Fintype.card (GaloisField 2 k'') < 16384 * (h ^ 2) ^ e ∧
              100000 * (2 * e + 1) ^ 3 ≤ Fintype.card (GaloisField 2 k'') ∧
              ∃ hdegree : ((h ^ 2) ^ e - 1) + 1 = h ^ (2 * e),
                ∀ m : ℕ, h ^ 2 ≤ m → m ≤ 2 * h ^ 2 →
                  ∃ n : ℕ, 0 < n ∧ ∃ R : Fin n → Line (GaloisField 2 k'') m,
                    (truncTester (d := (h ^ 2) ^ e - 1) R).RejectsFar
                        (truncCodewords (d := (h ^ 2) ^ e - 1) R) (1 / 4096) (γ h) ∧
                      Probability.avg (fun r : Fin m → GaloisField 2 k'' =>
                        if (markedAt R r).Nonempty then (0 : ℝ) else 1) ≤ γ h / 10 ∧
                      IsLinearCode (binaryMessageCode (gfBasis k'' hk'') hdegree R) ∧
                      h ≤ Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' ∧
                      (binaryMessageCode (gfBasis k'' hk'') hdegree R).codewords =
                        binaryCodewordsFin (gfBasis k'' hk'') hdegree R ∧
                      Function.Injective (binaryMessageCode (gfBasis k'' hk'') hdegree R).encode ∧
                      (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'') → ZMod 2,
                        x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                          ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode x)
                          ((binaryMessageCode (gfBasis k'' hk'') hdegree R).encode y)) ∧
                      (∀ x y : Fin (Fintype.card (ExpLE m ((h ^ 2) ^ e - 1))) → GaloisField 2 k'',
                        x ≠ y → (1 / 4 : ℝ) ≤ PCP.RobustLTC.relativeDistance
                          (binaryEncode (gfBasis k'' hk'') hdegree R
                            (msgPoly ((h ^ 2) ^ e - 1)
                              (fun a => x (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))
                          (binaryEncode (gfBasis k'' hk'') hdegree R
                            (msgPoly ((h ^ 2) ^ e - 1)
                              (fun a => y (Fintype.equivFin (ExpLE m ((h ^ 2) ^ e - 1)) a))))) ∧
                      (Fintype.card
                          ((Fin n × MlAssign (GaloisField 2 k'') h (2 * e)) ×
                            (Fin k'' → ZMod 2)) : ℝ) <
                        ((Fintype.card (ExpLE m ((h ^ 2) ^ e - 1)) * k'' : ℕ) : ℝ) ^ c ∧
                      ∃ s : Finset (GaloisField 2 k''),
                        s.card = 2 * e + 1 ∧ 0 ∉ s ∧
                        ∃ (InnerRand : Type) (_ : Fintype InnerRand),
                          Nonempty (CodewordTester (ZMod 2)
                            (binaryCodewordsFin (gfBasis k'' hk'') hdegree R)
                            (2 * s.card + innerQueryCount (2 * e) + 3)
                            (BinaryMixedRand (GaloisField 2 k'') n h (2 * e) k''
                              (2 * s.card + innerQueryCount (2 * e))
                              (PartTwoSampledInner.SampledConcatRand R h (2 * e) InnerRand))
                            (fun ε => PartTwoSampledInner.binaryUniformCoefficient
                              (2 * e) (1 / 4096) * ε - γ h)) := by
  obtain ⟨e, he, hbeta, hfamily⟩ := theorem22_part2_fixedSlack c hc
  obtain ⟨γ, hγ, hzero, hselected⟩ := exists_vanishingSlack_of_eventually _ hfamily
  exact ⟨e, he, hbeta, γ, hγ, hzero, hselected⟩

/-! ## Corrected Theorem 2.3 -/

/-- **Corrected Theorem 2.3**:

> For every fixed `δ, ε > 0`, sized 3SAT has a 19-query PCP system with randomness at most
> `(6+δ)·log₂ n` eventually and proof carrier at most `2^(rand n+19)`.

This is the consequence of `PCP.HarshaSudan.theorem2`: the corrected
Lemma 4 and circuit-size-aware Lemma 5 of Harsha–Sudan, padded from 16 to 19 queries and
transported to the `PCPSys` interface of `PCP.GoldreichSudan.PCPComposition`. The exact identity
reduction is included. The paper's Stage-III argument is stated separately as
`theorem23_stageThree_paper`; it does not give this result without the decision-circuit-size
data that the information-theoretic `MIP` model omits (`PCP/GoldreichSudan/ERRATA.md` E49).

The randomness bound is eventual because the corrected Small-PCP theorem has a threshold
depending on the fixed slack. The proof-size bound and identity reduction are exact for every
index. -/
theorem theorem23' (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (rand : ℕ → ℕ)
      (V : PCPSys 1 (1 / 2 + ε) rand (fun _ => 19)
        PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
        (fun _ φ => ¬ PCP.sizedThreeSATSatisfiable φ)),
      (∀ᶠ n : ℕ in Filter.atTop,
        (rand n : ℝ) ≤ (6 + δ) * PCP.logInputSize n) ∧
      (∀ n, V.proofSize n ≤ 2 ^ (rand n + 19)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
        PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
        (fun _ φ => ¬ PCP.sizedThreeSATSatisfiable φ)
        (fun n _ => n) (fun n => n)) :=
  theorem23 δ ε hδ hε

end

end
end PCP.GoldreichSudan
