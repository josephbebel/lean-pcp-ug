import PCP.RobustLTC.Recursive
import PCP.RobustLTC.Amplify

/-!
# Theorem 2.7: the tensor-power codes

Theorem 2.7 of Ben-Sasson–Sudan, *Robust Locally Testable Codes and Products of Codes*: the
tensor powers `C^m`, `m = 2^t`, of a base code with large relative distance have
inverse-polynomial rate, constant relative distance, and a tester with polylogarithmically many
queries. This file specializes the recursive tester of Lemma 4.3 (`PCP.RobustLTC.Recursive`) to
the paper's parameters, and combines it with amplification (Proposition 2.3,
`PCP.RobustLTC.Amplify`).

The paper writes the tensor exponent as `m = 2^t`, whereas `recursiveGraph n s` tests
`C^m` with `m = 2^(s+2)`; the results here take `s = t - 2` and assume `2 ≤ t`. The tested code
lives on `Fin ((recursiveLength n (s + 1))^2)`, a set of size `n^(2^t)`, and the local code at each
right vertex is `C^2`.

As printed, Theorem 2.7 does not follow from its hypotheses: the proof needs the distance bound
of Lemma 4.3 and a polylogarithmic bound on `n` in terms of `N = n^m` (`ERRATA.md` E4).
`recursiveGraph_corrected_final_family` proves the family statement with these two hypotheses
added, and `recursiveGraph_relativeDistance_ge_half_of_printed_bound` proves the
constant-distance claim from the printed hypothesis.
-/

namespace PCP.RobustLTC
section
namespace Final

open MProduct
open Recursive
open TensorGenerator

/--
Lemma 4.3 at `m = 2^t`: under the distance hypotheses on the base code and
`7/8 ≤ ((d-1)/n)^(2^t)`, the tester `(recursiveGraph n (t - 2), C^2)` is
`(2^{-32})^(t-1)`-robust, and distinct words of its Tanner code have relative distance at least
`(d/n)^(2^t)`.
-/
theorem recursiveGraph_finite_parameters_at_power
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (t : ℕ) (ht : 2 ≤ t) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hq : (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ t)) :
    letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
    letI := recursiveRightFintype n (t - 2)
    letI := recursiveRight_nonempty
      (Nat.zero_lt_two.trans_le hn) (t - 2)
    IsRobust (recursiveGraph n (t - 2))
      (axisLocalTensorCode (n := n) (k := 2) M)
      (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) ∧
      ∀ {x y :
          Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F},
        x ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
        y ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
        x ≠ y →
        ((d : ℝ) / (n : ℝ)) ^ (2 ^ t) ≤ relativeDistance x y := by
  have hstage : (t - 2) + 1 = t - 1 := by omega
  have hexp : (t - 1) + 1 = t := by omega
  have hq' :
      (7 : ℝ) / 8 ≤
        (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 ^ ((t - 2) + 2)) := by
    simpa [Nat.sub_add_cancel ht] using hq
  simpa [hstage, hexp, Nat.sub_add_cancel ht, Nat.succ_eq_add_one] using
    (recursiveGraph_finite_parameters (t - 2) M hM hd hn hd1 hdn hq')

/-- The tested code has length `n^(2^t)`. -/
theorem recursiveGraph_leftCard_eq_power
    {n t : ℕ} (ht : 2 ≤ t) :
    Fintype.card (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) =
      n ^ (2 ^ t) := by
  simp only [Fintype.card_fin]
  rw [recursiveLength_eq_pow]
  calc
    (n ^ (2 ^ (Nat.succ (t - 2)))) ^ 2 =
        n ^ ((2 ^ (Nat.succ (t - 2))) * 2) := by
      rw [pow_mul]
    _ = n ^ (2 ^ ((t - 2) + 2)) := by
      rw [pow_succ, pow_succ]
      ring
    _ = n ^ (2 ^ t) := by
      rw [Nat.sub_add_cancel ht]

/--
The rate inequality in the proof of Theorem 2.7: if `n ≤ |K|^r`, the length `n^(2^t)` of the
tested code is at most `(|K|^(2^t))^r`, a polynomial in its dimension `|K|^(2^t)`.
-/
theorem recursiveGraph_leftCard_le_dimension_pow
    {K : Type*} [Fintype K]
    {n t r : ℕ} (ht : 2 ≤ t)
    (hn : n ≤ (Nat.card K) ^ r) :
    Fintype.card (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) ≤
      ((Nat.card K) ^ (2 ^ t)) ^ r := by
  rw [recursiveGraph_leftCard_eq_power ht]
  calc
    n ^ (2 ^ t) ≤ ((Nat.card K) ^ r) ^ (2 ^ t) :=
      Nat.pow_le_pow_left hn _
    _ = (Nat.card K) ^ (r * (2 ^ t)) := by
      rw [pow_mul]
    _ = (Nat.card K) ^ ((2 ^ t) * r) := by
      rw [Nat.mul_comm]
    _ = ((Nat.card K) ^ (2 ^ t)) ^ r := by
      symm
      rw [pow_mul]

/--
Distinct words of the Tanner code of `(recursiveGraph n (t - 2), C^2)` are at Hamming distance at
least `d^(2^t)`. The proof identifies the code with the two-fold tensor code of the recursive
generator and applies the product distance bound.
-/
theorem recursiveGraph_code_minDistance_ge_power
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n d : ℕ} (t : ℕ) (ht : 2 ≤ t) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y) :
    letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
    letI := recursiveRightFintype n (t - 2)
    ∀ {x y :
        Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F},
      x ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
      y ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
      x ≠ y →
      d ^ (2 ^ t) ≤ hammingDistance x y := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
  let : Fintype (recursiveRows K (Nat.succ (t - 2))) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
  let : DecidableEq (recursiveRows K (Nat.succ (t - 2))) := hdec
  let hright := recursiveRightFintype n (t - 2)
  let : Fintype (recursiveRight n (t - 2)) := hright
  have hbase :
      ∀ {u v : Fin (recursiveLength n (Nat.succ (t - 2))) → F},
        u ∈ Tensor.generatorCode
            (recursiveGenerator M (Nat.succ (t - 2))) →
        v ∈ Tensor.generatorCode
            (recursiveGenerator M (Nat.succ (t - 2))) →
        u ≠ v →
        d ^ (2 ^ (Nat.succ (t - 2))) ≤ hammingDistance u v :=
    recursiveGenerator_minDistance (Nat.succ (t - 2)) M hM hd
  have hcode := recursiveGraph_code_eq (t - 2) M hM
  intro x y hx hy hxy
  rw [hcode] at hx hy
  have hdist := axisLocalTensorCode_minDistance
    (recursiveGenerator M (Nat.succ (t - 2)))
    (recursiveGenerator_injective M hM (Nat.succ (t - 2)))
    hbase hx hy hxy
  calc
    d ^ (2 ^ t) =
        (d ^ (2 ^ (Nat.succ (t - 2)))) ^ 2 := by
      have hexp : 2 ^ t = 2 ^ (Nat.succ (t - 2)) * 2 := by
        calc
          2 ^ t = 2 ^ (Nat.succ (t - 2) + 1) := by
            congr 1
            omega
          _ = 2 ^ (Nat.succ (t - 2)) * 2 := by
            rw [pow_succ]
      rw [hexp, pow_mul]
    _ ≤ hammingDistance x y := hdist

/-- The coefficient type `recursiveRows K s` has `|K|^(2^s)` elements. -/
theorem recursiveRows_natCard_eq_pow
    {K : Type*} [Fintype K] (s : ℕ) :
    Nat.card (recursiveRows K s) = (Nat.card K) ^ (2 ^ s) := by
  induction s with
  | zero =>
      simp [recursiveRows]
  | succ s ih =>
      rw [recursiveRows, Nat.card_fun, ih]
      simp only [Nat.card_fin]
      have hexp : 2 ^ (Nat.succ s) = 2 ^ s * 2 := by
        rw [pow_succ]
      rw [hexp, pow_mul]

/-- If `M` has full row rank, the `k`-wise tensor code `axisLocalTensorCode M` has
`|F|^(|K|^k)` words. -/
theorem axisLocalTensorCode_natCard_eq_pow
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n k : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    Nat.card
        {x : Word (Fin (n ^ k)) F //
          x ∈ axisLocalTensorCode (n := n) (k := k) M} =
      (Nat.card F) ^ ((Nat.card K) ^ k) := by
  rw [← generatorCode_axisTensorGeneratorMatrix_eq]
  have hgen :=
    axisTensorGeneratorMatrix_injective (k := k) M hM
  change Nat.card
      (Set.range
        (axisTensorGeneratorMatrix (n := n) (k := k) M).vecMulLinear) =
    (Nat.card F) ^ ((Nat.card K) ^ k)
  rw [Nat.card_range_of_injective hgen]
  simp

/-- The Tanner code of `(recursiveGraph n (t - 2), C^2)` has `|F|^(|K|^(2^t))` words, so its
dimension is `|K|^(2^t)`. -/
theorem recursiveGraph_code_natCard_eq_power
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} [Fintype K] [DecidableEq K]
    (t : ℕ) (ht : 2 ≤ t) (hn : 2 ≤ n) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
    letI := recursiveRightFintype n (t - 2)
    letI := recursiveRight_nonempty
      (Nat.zero_lt_two.trans_le hn) (t - 2)
    Nat.card
        {x : Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F //
          x ∈ tannerProduct (recursiveGraph n (t - 2))
            (axisLocalTensorCode (n := n) (k := 2) M)} =
      (Nat.card F) ^ ((Nat.card K) ^ (2 ^ t)) := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
  let : Fintype (recursiveRows K (Nat.succ (t - 2))) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
  let : DecidableEq (recursiveRows K (Nat.succ (t - 2))) := hdec
  let hright := recursiveRightFintype n (t - 2)
  let : Fintype (recursiveRight n (t - 2)) := hright
  let hnonempty := recursiveRight_nonempty
    (Nat.zero_lt_two.trans_le hn) (t - 2)
  let : Nonempty (recursiveRight n (t - 2)) := hnonempty
  have hcode := recursiveGraph_code_eq (t - 2) M hM
  rw [hcode]
  have hMrec :=
    recursiveGenerator_injective M hM (Nat.succ (t - 2))
  rw [← generatorCode_axisTensorGeneratorMatrix_eq]
  have hgen :=
    axisTensorGeneratorMatrix_injective (k := 2)
      (recursiveGenerator M (Nat.succ (t - 2))) hMrec
  change Nat.card
      (Set.range
        (axisTensorGeneratorMatrix
          (n := recursiveLength n (Nat.succ (t - 2))) (k := 2)
          (recursiveGenerator M (Nat.succ (t - 2)))).vecMulLinear) =
    (Nat.card F) ^ ((Nat.card K) ^ (2 ^ t))
  rw [Nat.card_range_of_injective hgen, Nat.card_fun, Nat.card_fun]
  have hrows_card :=
    recursiveRows_natCard_eq_pow (K := K) (Nat.succ (t - 2))
  rw [hrows_card]
  simp only [Nat.card_fin]
  have hexp : 2 ^ (Nat.succ (t - 2)) * 2 = 2 ^ t := by
    calc
      2 ^ (Nat.succ (t - 2)) * 2 =
          2 ^ (Nat.succ (t - 2)) * 2 ^ 1 := by simp
      _ = 2 ^ (Nat.succ (t - 2) + 1) := by rw [← pow_add]
      _ = 2 ^ t := by congr 1; omega
  rw [← pow_mul, hexp]

/-- Bernoulli's inequality: `1 - m x ≤ (1 - x)^m` for `x ≤ 1`. -/
theorem bernoulli_one_sub_mul_le_pow (x : ℝ) (hx : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  intro m
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hnonneg : 0 ≤ 1 - x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih hnonneg
      rw [pow_succ]
      norm_num [Nat.cast_add, Nat.cast_one]
      nlinarith [hmul,
        mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sq_nonneg x)]

/-- Constant relative distance from the printed hypothesis of Theorem 2.7: if
`1 - 1/(7 · 2^t) ≤ d/n`, distinct words of the tested code have relative distance at least `1/2`.
No robustness hypothesis is needed. -/
theorem recursiveGraph_relativeDistance_ge_half_of_printed_bound
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (t : ℕ) (ht : 2 ≤ t) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (_hd1 : 1 < d) (_hdn : d ≤ n)
    (hprint :
      1 - (1 : ℝ) / (7 * ((2 ^ t : ℕ) : ℝ)) ≤
        (d : ℝ) / (n : ℝ)) :
    letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
    letI := recursiveRightFintype n (t - 2)
    letI := recursiveRight_nonempty
      (Nat.zero_lt_two.trans_le hn) (t - 2)
    ∀ {x y :
        Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F},
      x ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
      y ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
      x ≠ y →
      (1 : ℝ) / 2 ≤ relativeDistance x y := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
  let : Fintype (recursiveRows K (Nat.succ (t - 2))) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
  let : DecidableEq (recursiveRows K (Nat.succ (t - 2))) := hdec
  let hright := recursiveRightFintype n (t - 2)
  let : Fintype (recursiveRight n (t - 2)) := hright
  let hnonempty := recursiveRight_nonempty
    (Nat.zero_lt_two.trans_le hn) (t - 2)
  let : Nonempty (recursiveRight n (t - 2)) := hnonempty
  have hm : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hm1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
  have hmR : 0 < ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hm
  have hm1R : (1 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hm1
  have hden : 0 < 7 * ((2 ^ t : ℕ) : ℝ) := by positivity
  have hinv :
      (1 : ℝ) / (7 * ((2 ^ t : ℕ) : ℝ)) ≤ (1 : ℝ) / 7 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hbase :
      0 ≤ 1 - (1 : ℝ) / (7 * ((2 ^ t : ℕ) : ℝ)) := by
    nlinarith [hinv]
  have hbern := bernoulli_one_sub_mul_le_pow
    (1 / (7 * ((2 ^ t : ℕ) : ℝ))) (by nlinarith [hmR]) (2 ^ t)
  have hlower :
      (6 : ℝ) / 7 ≤
        (1 - (1 : ℝ) / (7 * ((2 ^ t : ℕ) : ℝ))) ^ (2 ^ t) := by
    calc
      (6 : ℝ) / 7 =
          1 - ((2 ^ t : ℕ) : ℝ) *
            (1 / (7 * ((2 ^ t : ℕ) : ℝ))) := by
              field_simp [ne_of_gt hmR]
              norm_num
      _ ≤
          (1 - (1 : ℝ) / (7 * ((2 ^ t : ℕ) : ℝ))) ^ (2 ^ t) := hbern
  have hpow :
      (1 - (1 : ℝ) / (7 * ((2 ^ t : ℕ) : ℝ))) ^ (2 ^ t) ≤
        ((d : ℝ) / (n : ℝ)) ^ (2 ^ t) :=
    pow_le_pow_left₀ hbase hprint (2 ^ t)
  have hhalf :
      (1 : ℝ) / 2 ≤ ((d : ℝ) / (n : ℝ)) ^ (2 ^ t) := by
    nlinarith [hlower, hpow]
  have hdist :
      ∀ {x y :
          Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F},
        x ∈ axisLocalTensorCode
            (recursiveGenerator M (Nat.succ (t - 2))) (k := 2) →
        y ∈ axisLocalTensorCode
            (recursiveGenerator M (Nat.succ (t - 2))) (k := 2) →
        x ≠ y →
        ((d : ℝ) / (n : ℝ)) ^
            (2 ^ (Nat.succ (Nat.succ (t - 2)))) ≤ relativeDistance x y :=
    recursiveTensorCode_relativeDistance_ge_ratio
      (t - 2) M hM hd (Nat.zero_lt_two.trans_le hn)
  have hcode := recursiveGraph_code_eq (t - 2) M hM
  intro x y hx hy hxy
  rw [hcode] at hx hy
  have hdist' := hdist hx hy hxy
  have hdist'' :
      ((d : ℝ) / (n : ℝ)) ^ (2 ^ t) ≤ relativeDistance x y := by
    simpa [Nat.sub_add_cancel ht, Nat.succ_eq_add_one] using hdist'
  exact hhalf.trans hdist''

/-- The distance hypothesis of Lemma 4.3, `(1 - 1/(10m)) n ≤ d - 1`, implies
`7/8 ≤ ((d-1)/n)^m`. -/
theorem sub_one_ratio_pow_ge_seven_eighth_of_bound
    {n d m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hstrong :
      (1 - (1 : ℝ) / (10 * (m : ℝ))) * (n : ℝ) ≤
        ((d - 1 : ℕ) : ℝ)) :
    (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hden : 0 < 10 * (m : ℝ) := by positivity
  have hinv : (1 : ℝ) / (10 * (m : ℝ)) ≤ (1 : ℝ) / 10 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hbase : 0 ≤ 1 - (1 : ℝ) / (10 * (m : ℝ)) := by
    nlinarith
  have hratio :
      1 - (1 : ℝ) / (10 * (m : ℝ)) ≤
        ((d - 1 : ℕ) : ℝ) / (n : ℝ) := by
    apply (le_div_iff₀ hnR).2
    simpa [mul_comm] using hstrong
  have hpow :
      (1 - (1 : ℝ) / (10 * (m : ℝ))) ^ m ≤
        (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ m := by
    gcongr
  have hlower :
      (9 : ℝ) / 10 ≤
        (1 - (1 : ℝ) / (10 * (m : ℝ))) ^ m := by
    calc
      (9 : ℝ) / 10 =
          1 - (m : ℝ) * (1 / (10 * (m : ℝ))) := by
            field_simp
            norm_num
      _ ≤ (1 - (1 : ℝ) / (10 * (m : ℝ))) ^ m := by
        simpa using bernoulli_one_sub_mul_le_pow
          (1 / (10 * (m : ℝ))) (by nlinarith [hinv]) m
  nlinarith

/-- `recursiveGraph_finite_parameters_at_power` under the distance hypothesis of Lemma 4.3,
`(1 - 1/(10 · 2^t)) n ≤ d - 1`, in place of `7/8 ≤ ((d-1)/n)^(2^t)`. -/
theorem recursiveGraph_finite_parameters_at_power_of_sub_one_bound
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (t : ℕ) (ht : 2 ≤ t) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hstrong :
      (1 - (1 : ℝ) / (10 * ((2 ^ t : ℕ) : ℝ))) * (n : ℝ) ≤
        ((d - 1 : ℕ) : ℝ)) :
    letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
    letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
    letI := recursiveRightFintype n (t - 2)
    letI := recursiveRight_nonempty
      (Nat.zero_lt_two.trans_le hn) (t - 2)
    IsRobust (recursiveGraph n (t - 2))
      (axisLocalTensorCode (n := n) (k := 2) M)
      (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) ∧
      ∀ {x y :
          Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F},
        x ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
        y ∈ tannerProduct
          (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M) →
        x ≠ y →
        ((d : ℝ) / (n : ℝ)) ^ (2 ^ t) ≤ relativeDistance x y := by
  have hq := sub_one_ratio_pow_ge_seven_eighth_of_bound
    (m := 2 ^ t) (n := n) (d := d)
    (pow_pos (by norm_num) t) (Nat.zero_lt_two.trans_le hn) hstrong
  exact recursiveGraph_finite_parameters_at_power
    t ht M hM hd hn hd1 hdn hq

/-- Proposition 2.3 applied to the recursive tester: with `α = (2^{-32})^(t-1)` and
`c = ⌈1/α⌉` independent uniform right vertices, the probability that some local view of `r` is
not in `C^2` is at least half the distance of `r` from the tested code. The hypotheses are those
of Lemma 4.3. -/
theorem recursiveGraph_amplified_rejection
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (t : ℕ) (ht : 2 ≤ t) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hstrong :
      (1 - (1 : ℝ) / (10 * ((2 ^ t : ℕ) : ℝ))) * (n : ℝ) ≤
        ((d - 1 : ℕ) : ℝ))
    (r : Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F) :
      letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
      letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
      letI := recursiveRightFintype n (t - 2)
      letI := recursiveRight_nonempty
        (Nat.zero_lt_two.trans_le hn) (t - 2)
      distanceToCode
          (tannerProduct (recursiveGraph n (t - 2))
            (axisLocalTensorCode (n := n) (k := 2) M)) r / 2 ≤
        Probability.eventProb
          (fun s : Fin (Nat.ceil
              (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)))) →
              recursiveRight n (t - 2) =>
            ∃ i : Fin (Nat.ceil
                (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)))),
              0 < distanceToCode
                (axisLocalTensorCode (n := n) (k := 2) M)
                (OrderedBipartiteGraph.view
                  (recursiveGraph n (t - 2)) r (s i))) := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
  let : Fintype (recursiveRows K (Nat.succ (t - 2))) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
  let : DecidableEq (recursiveRows K (Nat.succ (t - 2))) := hdec
  let hright := recursiveRightFintype n (t - 2)
  let : Fintype (recursiveRight n (t - 2)) := hright
  let hnonempty := recursiveRight_nonempty (Nat.zero_lt_two.trans_le hn) (t - 2)
  let : Nonempty (recursiveRight n (t - 2)) := hnonempty
  have hn2pos : 0 < n ^ 2 := pow_pos (Nat.zero_lt_two.trans_le hn) 2
  let : Nonempty (Fin (n ^ 2)) := ⟨⟨0, hn2pos⟩⟩
  have hleftpos :=
    recursiveLength_pos (Nat.zero_lt_two.trans_le hn) (Nat.succ (t - 2))
  let : Nonempty (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) :=
    ⟨⟨0, pow_pos hleftpos 2⟩⟩
  have hparam :=
    recursiveGraph_finite_parameters_at_power_of_sub_one_bound
      t ht M hM hd hn hd1 hdn hstrong
  have hzero :
      (0 : Word (Fin (n ^ 2)) F) ∈
        axisLocalTensorCode (n := n) (k := 2) M :=
    axisLocalTensorCode_zero (k := 2) M
  have hC :
      (axisLocalTensorCode (n := n) (k := 2) M).Nonempty :=
    ⟨0, hzero⟩
  have hGlobal :
      (tannerProduct (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M)).Nonempty :=
    ⟨0, tannerProduct_zero_mem (recursiveGraph n (t - 2)) hzero⟩
  have hα : 0 < (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) := by
    positivity
  simpa using
    (Amplify.repeatedPositiveLocalDistance_eventProb_ge_half_of_ceil
      (recursiveGraph n (t - 2))
      (axisLocalTensorCode (n := n) (k := 2) M)
      hC hGlobal hα hparam.1 r)

/-- `recursiveGraph_amplified_rejection` stated through the explicit query word on
`Fin (c * n^2)` of the repeated test, with `c = ⌈1/α⌉`. -/
theorem recursiveGraph_amplified_rejection_on_explicit_queries
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (t : ℕ) (ht : 2 ≤ t) (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hstrong :
      (1 - (1 : ℝ) / (10 * ((2 ^ t : ℕ) : ℝ))) * (n : ℝ) ≤
        ((d - 1 : ℕ) : ℝ))
    (r : Word (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) F) :
      letI := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
      letI := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
      letI := recursiveRightFintype n (t - 2)
      letI := recursiveRight_nonempty
        (Nat.zero_lt_two.trans_le hn) (t - 2)
      distanceToCode
          (tannerProduct (recursiveGraph n (t - 2))
            (axisLocalTensorCode (n := n) (k := 2) M)) r / 2 ≤
        Probability.eventProb
          (fun s : Fin (Nat.ceil
              (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)))) →
              recursiveRight n (t - 2) =>
            ∃ i : Fin (Nat.ceil
                (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)))),
              0 < distanceToCode
                (axisLocalTensorCode (n := n) (k := 2) M)
                (fun q : Fin (n ^ 2) =>
                  Amplify.repeatedTannerQueryWord
                    (recursiveGraph n (t - 2)) r s
                    (finProdFinEquiv
                      (m := Nat.ceil
                        (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))))
                      (n := n ^ 2) (i, q)))) := by
  let hrows := recursiveRowsFintype (K := K) (Nat.succ (t - 2))
  let : Fintype (recursiveRows K (Nat.succ (t - 2))) := hrows
  let hdec := recursiveRowsDecidableEq (K := K) (Nat.succ (t - 2))
  let : DecidableEq (recursiveRows K (Nat.succ (t - 2))) := hdec
  let hright := recursiveRightFintype n (t - 2)
  let : Fintype (recursiveRight n (t - 2)) := hright
  let hnonempty := recursiveRight_nonempty (Nat.zero_lt_two.trans_le hn) (t - 2)
  let : Nonempty (recursiveRight n (t - 2)) := hnonempty
  have hn2pos : 0 < n ^ 2 := pow_pos (Nat.zero_lt_two.trans_le hn) 2
  let : Nonempty (Fin (n ^ 2)) := ⟨⟨0, hn2pos⟩⟩
  have hleftpos :=
    recursiveLength_pos (Nat.zero_lt_two.trans_le hn) (Nat.succ (t - 2))
  let : Nonempty (Fin ((recursiveLength n (Nat.succ (t - 2))) ^ 2)) :=
    ⟨⟨0, pow_pos hleftpos 2⟩⟩
  have hparam :=
    recursiveGraph_finite_parameters_at_power_of_sub_one_bound
      t ht M hM hd hn hd1 hdn hstrong
  have hzero :
      (0 : Word (Fin (n ^ 2)) F) ∈
        axisLocalTensorCode (n := n) (k := 2) M :=
    axisLocalTensorCode_zero (k := 2) M
  have hC :
      (axisLocalTensorCode (n := n) (k := 2) M).Nonempty :=
    ⟨0, hzero⟩
  have hGlobal :
      (tannerProduct (recursiveGraph n (t - 2))
          (axisLocalTensorCode (n := n) (k := 2) M)).Nonempty :=
    ⟨0, tannerProduct_zero_mem (recursiveGraph n (t - 2)) hzero⟩
  have hα : 0 < (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) := by
    positivity
  have hc : 0 < Nat.ceil
      (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) :=
    Nat.ceil_pos.mpr (by positivity)
  have hceil :
      (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) : ℝ) ≤
        (Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) : ℝ) :=
    Nat.le_ceil _
  have hαc :
      (1 : ℝ) /
          (Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) : ℝ) ≤
        (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) := by
    have hpos : (0 : ℝ) <
        1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) := by
      positivity
    calc
      (1 : ℝ) /
          (Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) : ℝ) ≤
          1 / (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) : ℝ) :=
        one_div_le_one_div_of_le hpos hceil
      _ = (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) := by
        field_simp
  exact Amplify.repeatedPositiveLocalDistance_eventProb_ge_half_of_explicit_queries
    (recursiveGraph n (t - 2))
    (axisLocalTensorCode (n := n) (k := 2) M)
    hC hGlobal hα hparam.1 hc hαc r

/-- The repetition count `⌈(2^{32})^(t-1)⌉` of the amplified tester is at most `m^32` for
`m = 2^t`. -/
theorem recursiveGraph_amplification_repetition_count_le_power {t : ℕ} :
    Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) ≤
      (2 ^ t) ^ 32 := by
  apply Nat.ceil_le.mpr
  rw [show 1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1)) =
      (2 : ℝ) ^ (32 * (t - 1)) by
    simp [div_eq_mul_inv, inv_pow, ← pow_mul]]
  calc
    (2 : ℝ) ^ (32 * (t - 1)) ≤ (2 : ℝ) ^ (32 * t) :=
      pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_left 32 (Nat.sub_le t 1))
    _ = (2 : ℝ) ^ (t * 32) := by rw [Nat.mul_comm]
    _ = (((2 ^ t) ^ 32 : ℕ) : ℝ) := by
      norm_num [Nat.cast_pow]
      rw [pow_mul]

/-- The query bound of Theorem 2.7: if `n ≤ (log₂ N)^r` with `N = n^(2^t)` (the paper's
`n = poly(log N)`, with `log₂` the floor `Nat.log 2`), the amplified tester makes
`⌈1/α⌉ · n^2 ≤ (log₂ N)^(32 + 2r)` queries. -/
theorem recursiveGraph_query_count_le_log_power
    {n t r : ℕ} (hn : 2 ≤ n)
    (hbase : n ≤ (Nat.log 2 (n ^ (2 ^ t))) ^ r) :
    Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) * n ^ 2 ≤
      (Nat.log 2 (n ^ (2 ^ t))) ^ (32 + 2 * r) := by
  let m : ℕ := 2 ^ t
  let L : ℕ := Nat.log 2 (n ^ m)
  have hlog : m ≤ L := by
    have hpow : 2 ^ m ≤ n ^ m :=
      Nat.pow_le_pow_left hn m
    have hlog' := Nat.log_monotone (b := 2) hpow
    simpa [L, m, Nat.log_pow (by norm_num : 1 < 2)] using hlog'
  have hnL : n ≤ L ^ r := by
    simpa [L, m] using hbase
  have hnpow : n ^ 2 ≤ L ^ (2 * r) := by
    calc
      n ^ 2 ≤ (L ^ r) ^ 2 := Nat.pow_le_pow_left hnL _
      _ = L ^ (r * 2) := by rw [pow_mul]
      _ = L ^ (2 * r) := by rw [Nat.mul_comm]
  have hmPow : m ^ 32 ≤ L ^ 32 :=
    Nat.pow_le_pow_left hlog _
  have hc :
      Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) ≤
        (2 ^ t) ^ 32 :=
    recursiveGraph_amplification_repetition_count_le_power
  calc
    Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t - 1))) * n ^ 2 ≤
        m ^ 32 * n ^ 2 := by
      simpa [m] using Nat.mul_le_mul_right _ hc
    _ ≤ m ^ 32 * L ^ (2 * r) :=
      Nat.mul_le_mul_left _ hnpow
    _ ≤ L ^ 32 * L ^ (2 * r) :=
      Nat.mul_le_mul_right _ hmPow
    _ = L ^ (32 + 2 * r) := by
      rw [← pow_add]

/-! Theorem 2.7 is stated for a family of codes in asymptotic notation, without a numerical
form of its rate and query hypotheses. The following theorem states the paper's conclusion for
an explicit family indexed by `ι`, with the finite hypotheses used by the preceding results. -/

/-- Theorem 2.7 of Ben-Sasson–Sudan with the hypotheses added in `ERRATA.md` E4, for a family
of base codes indexed by `ι`.

Each member has a full-row-rank generator `M i` with minimum distance `d i`, `2 ≤ t i`,
`2 ≤ n i`, `1 < d i ≤ n i`, the distance bound of Lemma 4.3, a rate bound
`n i ≤ |K i|^rRate`, and a query bound `n i ≤ (log₂ N_i)^rQuery` with `N_i = (n i)^(2^(t i))`.
Then for each member the tested code `C_i^(2^(t i))` satisfies: length at most
`(dimension)^rRate`; exactly `|F i|^(|K i|^(2^(t i)))` codewords; minimum distance at least
`(d i)^(2^(t i))`; the tester is `(2^{-32})^(t i - 1)`-robust; relative distance at least
`(d i / n i)^(2^(t i))` and at least `1/2`; the repeated tester with its explicit queries rejects
with probability at least half the distance and never rejects a codeword; and it makes at most
`(log₂ N_i)^(32 + 2 rQuery)` queries.
-/
theorem recursiveGraph_corrected_final_family
    {ι : Type*}
    {F K : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (n d t : ι → ℕ) (rRate rQuery : ℕ)
    (M : ∀ i, Matrix (K i) (Fin (n i)) (F i))
    (hM : ∀ i, Function.Injective (M i).vecMulLinear)
    (hd : ∀ i, ∀ {x y : Fin (n i) → F i},
      x ∈ Tensor.generatorCode (M i) →
      y ∈ Tensor.generatorCode (M i) →
      x ≠ y → d i ≤ hammingDistance x y)
    (ht : ∀ i, 2 ≤ t i)
    (hn : ∀ i, 2 ≤ n i)
    (hd1 : ∀ i, 1 < d i)
    (hdn : ∀ i, d i ≤ n i)
    (hstrong : ∀ i,
      (1 - (1 : ℝ) / (10 * ((2 ^ t i : ℕ) : ℝ))) * (n i : ℝ) ≤
        ((d i - 1 : ℕ) : ℝ))
    (hrate : ∀ i, n i ≤ (Nat.card (K i)) ^ rRate)
    (hlog : ∀ i, n i ≤
      (Nat.log 2 (n i ^ (2 ^ t i))) ^ rQuery) :
    ∀ i,
      letI := recursiveRowsFintype (K := K i) (Nat.succ (t i - 2))
      letI := recursiveRowsDecidableEq (K := K i) (Nat.succ (t i - 2))
      letI := recursiveRightFintype (n := n i) (t i - 2)
      letI := recursiveRight_nonempty
        (Nat.zero_lt_two.trans_le (hn i)) (t i - 2)
      (Fintype.card
          (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) ≤
        ((Nat.card (K i)) ^ (2 ^ t i)) ^ rRate)
      ∧ Nat.card
          {x : Word (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2))
              (F i) //
            x ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i))} =
        (Nat.card (F i)) ^ ((Nat.card (K i)) ^ (2 ^ t i))
      ∧ (∀ {x y :
          Word (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i)},
          x ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          y ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          x ≠ y →
          (d i) ^ (2 ^ t i) ≤ hammingDistance x y)
      ∧ IsRobust (recursiveGraph (n i) (t i - 2))
          (axisLocalTensorCode (n := n i) (k := 2) (M i))
          (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1))
      ∧ (∀ {x y :
          Word (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i)},
          x ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          y ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          x ≠ y →
          ((d i : ℝ) / (n i : ℝ)) ^ (2 ^ t i) ≤ relativeDistance x y)
      ∧ (∀ {x y :
          Word (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i)},
          x ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          y ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          x ≠ y →
          (1 : ℝ) / 2 ≤ relativeDistance x y)
      ∧ (∀ r : Word
          (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i),
          distanceToCode
              (tannerProduct (recursiveGraph (n i) (t i - 2))
                (axisLocalTensorCode (n := n i) (k := 2) (M i))) r / 2 ≤
            Probability.eventProb
              (fun s : Fin (Nat.ceil
                  (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))) →
                  recursiveRight (n i) (t i - 2) =>
                ∃ j : Fin (Nat.ceil
                    (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))),
                  0 < distanceToCode
                    (axisLocalTensorCode (n := n i) (k := 2) (M i))
                    (fun q : Fin ((n i) ^ 2) =>
                      Amplify.repeatedTannerQueryWord
                        (recursiveGraph (n i) (t i - 2)) r s
                        (finProdFinEquiv
                          (m := Nat.ceil
                            (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1))))
                          (n := (n i) ^ 2) (j, q)))))
      ∧ (∀ r : Word
          (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i),
          r ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
              (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
          Probability.eventProb
              (fun s : Fin (Nat.ceil
                  (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))) →
                  recursiveRight (n i) (t i - 2) =>
                ∃ j : Fin (Nat.ceil
                    (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))),
                  0 < distanceToCode
                    (axisLocalTensorCode (n := n i) (k := 2) (M i))
                    (fun q : Fin ((n i) ^ 2) =>
                      Amplify.repeatedTannerQueryWord
                        (recursiveGraph (n i) (t i - 2)) r s
                        (finProdFinEquiv
                          (m := Nat.ceil
                            (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1))))
                          (n := (n i) ^ 2) (j, q)))) = 0)
      ∧ Nat.ceil (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1))) * (n i) ^ 2 ≤
          (Nat.log 2 ((n i) ^ (2 ^ t i))) ^ (32 + 2 * rQuery) := by
  intro i
  let hrows := recursiveRowsFintype (K := K i) (Nat.succ (t i - 2))
  let : Fintype (recursiveRows (K i) (Nat.succ (t i - 2))) := hrows
  let hdec := recursiveRowsDecidableEq (K := K i) (Nat.succ (t i - 2))
  let : DecidableEq (recursiveRows (K i) (Nat.succ (t i - 2))) := hdec
  let hright := recursiveRightFintype (n := n i) (t i - 2)
  let : Fintype (recursiveRight (n i) (t i - 2)) := hright
  let hnonempty := recursiveRight_nonempty
    (Nat.zero_lt_two.trans_le (hn i)) (t i - 2)
  let : Nonempty (recursiveRight (n i) (t i - 2)) := hnonempty
  have hleft := recursiveGraph_leftCard_le_dimension_pow
    (K := K i) (n := n i) (t := t i) (r := rRate) (ht i) (hrate i)
  have hcard := recursiveGraph_code_natCard_eq_power
    (F := F i) (K := K i) (n := n i) (t := t i)
    (ht i) (hn i) (M i) (hM i)
  have hdist :
      ∀ {x y :
          Word (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i)},
        x ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
            (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
        y ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
            (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
        x ≠ y →
        (d i) ^ (2 ^ t i) ≤ hammingDistance x y :=
    recursiveGraph_code_minDistance_ge_power
      (F := F i) (K := K i) (n := n i) (d := d i)
      (t i) (ht i) (M i) (hM i) (hd i)
  have hparam :=
    recursiveGraph_finite_parameters_at_power_of_sub_one_bound
      (F := F i) (K := K i) (n := n i) (d := d i)
      (t i) (ht i) (M i) (hM i) (hd i) (hn i) (hd1 i) (hdn i)
      (hstrong i)
  have hprint :
      1 - (1 : ℝ) / (7 * ((2 ^ t i : ℕ) : ℝ)) ≤
        (d i : ℝ) / (n i : ℝ) := by
    have hnR : 0 < (n i : ℝ) := by
      exact_mod_cast (Nat.zero_lt_two.trans_le (hn i))
    have hrecip :
        (1 : ℝ) / (10 * ((2 ^ t i : ℕ) : ℝ)) ≤
          (1 : ℝ) / (7 * ((2 ^ t i : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hratio :
        1 - (1 : ℝ) / (10 * ((2 ^ t i : ℕ) : ℝ)) ≤
          ((d i - 1 : ℕ) : ℝ) / (n i : ℝ) := by
      apply (le_div_iff₀ hnR).2
      simpa [mul_comm] using hstrong i
    have hsub :
        ((d i - 1 : ℕ) : ℝ) / (n i : ℝ) ≤
          (d i : ℝ) / (n i : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hnR)
      exact_mod_cast Nat.sub_le (d i) 1
    linarith
  have hhalf :
      ∀ {x y :
          Word (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i)},
        x ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
            (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
        y ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
            (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
        x ≠ y →
        (1 : ℝ) / 2 ≤ relativeDistance x y := by
    intro x y hx hy hxy
    exact
      (recursiveGraph_relativeDistance_ge_half_of_printed_bound
        (F := F i) (K := K i) (n := n i) (d := d i)
        (t i) (ht i) (M i) (hM i) (hd i)
        (hn i) (hd1 i) (hdn i) hprint (x := x) (y := y)) hx hy hxy
  have hreject :
      ∀ r : Word
          (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i),
        distanceToCode
              (tannerProduct (recursiveGraph (n i) (t i - 2))
                (axisLocalTensorCode (n := n i) (k := 2) (M i))) r / 2 ≤
            Probability.eventProb
              (fun s : Fin (Nat.ceil
                  (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))) →
                  recursiveRight (n i) (t i - 2) =>
                ∃ j : Fin (Nat.ceil
                    (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))),
                  0 < distanceToCode
                    (axisLocalTensorCode (n := n i) (k := 2) (M i))
                    (fun q : Fin ((n i) ^ 2) =>
                      Amplify.repeatedTannerQueryWord
                        (recursiveGraph (n i) (t i - 2)) r s
                        (finProdFinEquiv
                          (m := Nat.ceil
                            (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1))))
                          (n := (n i) ^ 2) (j, q)))) := by
    intro r
    exact
      recursiveGraph_amplified_rejection_on_explicit_queries
        (F := F i) (K := K i) (n := n i) (d := d i)
        (t i) (ht i) (M i) (hM i) (hd i)
        (hn i) (hd1 i) (hdn i) (hstrong i) r
  have hcomplete :
      ∀ r : Word
          (Fin ((recursiveLength (n i) (Nat.succ (t i - 2))) ^ 2)) (F i),
        r ∈ tannerProduct (recursiveGraph (n i) (t i - 2))
            (axisLocalTensorCode (n := n i) (k := 2) (M i)) →
        Probability.eventProb
              (fun s : Fin (Nat.ceil
                  (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))) →
                  recursiveRight (n i) (t i - 2) =>
                ∃ j : Fin (Nat.ceil
                    (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1)))),
                  0 < distanceToCode
                    (axisLocalTensorCode (n := n i) (k := 2) (M i))
                    (fun q : Fin ((n i) ^ 2) =>
                      Amplify.repeatedTannerQueryWord
                        (recursiveGraph (n i) (t i - 2)) r s
                        (finProdFinEquiv
                          (m := Nat.ceil
                            (1 / (((2 : ℝ)⁻¹ ^ 32) ^ (t i - 1))))
                          (n := (n i) ^ 2) (j, q)))) = 0 := by
    intro r hr
    exact
      Amplify.repeatedPositiveLocalDistance_eventProb_eq_zero_of_mem_tannerProduct
        (recursiveGraph (n i) (t i - 2))
        (axisLocalTensorCode (n := n i) (k := 2) (M i)) r hr
  have hquery :=
    recursiveGraph_query_count_le_log_power
      (n := n i) (t := t i) (r := rQuery) (hn i) (hlog i)
  exact
    ⟨hleft, hcard, hdist, hparam.1, hparam.2, hhalf, hreject, hcomplete, hquery⟩

end Final
end
end PCP.RobustLTC
