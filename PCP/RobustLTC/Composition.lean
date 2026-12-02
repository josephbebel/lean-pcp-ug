import PCP.RobustLTC.MProduct

/-!
# Lemma 4.2: robustness of the composed four-wise tester

This file proves Lemma 4.2 of Ben-Sasson–Sudan, *Robust Locally Testable Codes and Products of
Codes* (`fourTwo_soundness`): the tester for the four-wise tensor code that first picks an
axis-parallel three-dimensional slice and then tests that slice with the three-axis product
tester is `2^{-32}`-robust. The three-axis product graph is first reindexed so that its left
vertices are `Fin (n^3)`, the index set of the local views of the four-axis graph
(`axisProductGraphFin`); its Tanner code is then the three-wise tensor code
`axisLocalTensorCode M`, and the result follows from Theorem 2.6 for `m = 3, 4`
(`MProduct.mProduct_soundness`) and Lemma 4.1 (`isRobust_comp`).
-/

namespace PCP.RobustLTC
section
namespace Composition

open Product
open Proximity
open NTensor
open MProduct

noncomputable section

/-- The `(k+1)`-axis product graph with its left vertices reindexed from tuples
`Fin (k + 1) → Fin n` to `Fin (n ^ (k + 1))` along `tupleIndexEquiv`. -/
def axisProductGraphFin (n k : ℕ) :
    OrderedBipartiteGraph (Fin (n ^ (k + 1)))
      (Fin (k + 1) × Fin n) (n ^ k) :=
  { neighborhood := fun bi q =>
      (tupleIndexEquiv n (k + 1)).symm
        ((axisProductGraph n k).neighborhood bi q) }

/-- The local views of `axisProductGraphFin` are the axis slices of the word read back as a
function on tuples. -/
theorem axisProductGraphFin_view
    {F : Type*} {n k : ℕ}
    (x : Word (Fin (n ^ (k + 1))) F)
    (b : Fin (k + 1)) (i : Fin n) :
    OrderedBipartiteGraph.view (axisProductGraphFin n k) x (b, i) =
      axisProductSlice n k (axisLocalWord x) b i := by
  rfl

/-- If `M` has full row rank, the Tanner code of the reindexed three-axis product graph with
local code the two-wise tensor code is the three-wise tensor code: both sides are
`axisLocalTensorCode M`, at `k = 2` on the local views and `k = 3` on `Fin (n^3)`. -/
theorem axisProductGraphFin_code_eq
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n : ℕ} (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear) :
    tannerProduct (axisProductGraphFin n 2)
        (axisLocalTensorCode M) = axisLocalTensorCode M := by
  ext x
  constructor
  · intro hx
    apply (mem_axisProductTesterCode_iff_tensorCode (n := n) (k := 2)
      (by omega) M hM (axisLocalWord x)).1
    rw [mem_axisProductTesterCode_iff]
    intro b i
    have h := hx (b, i)
    simpa [axisProductGraphFin_view] using h
  · intro hx
    rw [tannerProduct]
    intro bi
    rcases bi with ⟨b, i⟩
    have hlocal :
        axisLocalWord x ∈ axisProductTesterCode n 2 (axisLocalTensorCode M) :=
      (mem_axisProductTesterCode_iff_tensorCode (n := n) (k := 2)
        (by omega) M hM (axisLocalWord x)).2 hx
    have hslice := (mem_axisProductTesterCode_iff
      n 2 (axisLocalTensorCode M) (axisLocalWord x)).1 hlocal b i
    simpa [axisProductGraphFin_view] using hslice

theorem distanceToCode_axisProductGraphFin_eq
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n : ℕ} (M : Matrix K (Fin n) F)
    (x : Word (Fin (n ^ 3)) F) :
    distanceToCode (tannerProduct (axisProductGraphFin n 2)
        (axisLocalTensorCode M)) x =
      distanceToCode (axisProductTesterCode n 2
        (axisLocalTensorCode M)) (axisLocalWord x) := by
  have hzero : (0 : Word (Fin (n ^ 2)) F) ∈ axisLocalTensorCode M := by
    change axisLocalWord (0 : Word (Fin (n ^ 2)) F) ∈
      NTensor.tensorCode (fun _ : Fin 2 => M)
    refine ⟨0, ?_⟩
    funext q
    simp [NTensor.tensorEval, axisLocalWord]
  have hzeroTester :
      (0 : Word (Fin 3 → Fin n) F) ∈
        axisProductTesterCode n 2 (axisLocalTensorCode M) := by
    rw [mem_axisProductTesterCode_iff]
    intro b i
    have hzslice :
        axisProductSlice n 2 (0 : Word (Fin 3 → Fin n) F) b i =
          (0 : Word (Fin (n ^ 2)) F) := by
      funext q
      simp [axisProductSlice]
    rw [hzslice]
    exact hzero
  let e := tupleIndexEquiv n 3
  have hcode :
      {y : Word (Fin (n ^ 3)) F |
          reindexWord e y ∈ axisProductTesterCode n 2
            (axisLocalTensorCode M)} =
        tannerProduct (axisProductGraphFin n 2)
          (axisLocalTensorCode M) := by
    ext y
    rfl
  have hdist := distanceToCode_reindex_eq e
    (axisProductTesterCode n 2 (axisLocalTensorCode M))
    ⟨0, hzeroTester⟩ x
  calc
    distanceToCode (tannerProduct (axisProductGraphFin n 2)
        (axisLocalTensorCode M)) x =
        distanceToCode {y : Word (Fin (n ^ 3)) F |
          reindexWord e y ∈ axisProductTesterCode n 2
            (axisLocalTensorCode M)} x := by rw [hcode]
    _ = distanceToCode (axisProductTesterCode n 2
        (axisLocalTensorCode M)) (reindexWord e x) := hdist
    _ = distanceToCode (axisProductTesterCode n 2
        (axisLocalTensorCode M)) (axisLocalWord x) := by rfl

theorem expectedRobustness_axisProductGraphFin_eq
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n : ℕ} (M : Matrix K (Fin n) F)
    (x : Word (Fin (n ^ 3)) F) :
    expectedRobustness (axisProductGraphFin n 2)
        (axisLocalTensorCode M) x =
      expectedRobustness (axisProductGraph n 2)
        (axisLocalTensorCode M) (axisLocalWord x) := by
  rfl

/-- Theorem 2.6 for `m = 3`, on the reindexed graph: under the distance hypotheses, the
three-axis product tester is `2^{-14} ((d-1)/n)^6`-robust for `axisLocalTensorCode M`. -/
theorem axisProductGraphFin_isRobust
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype K] [DecidableEq K]
    {n d : ℕ} [Nonempty (AxisRight n 2)]
    (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hdegree : (7 : ℝ) / 8 ≤
      ((d ^ 2 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)) :
    IsRobust (axisProductGraphFin n 2) (axisLocalTensorCode M)
      ((2 : ℝ)⁻¹ ^ 14 *
        (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 6) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hrob := mProduct_soundness M hM hd (by omega) hn hd1 hdn hdegree
  refine ⟨hrob.1, ?_⟩
  intro x
  rw [distanceToCode_axisProductGraphFin_eq,
    expectedRobustness_axisProductGraphFin_eq]
  exact hrob.2 (axisLocalWord x)

/-- Lemma 4.2 of Ben-Sasson–Sudan: the composition of the four-axis product graph with the
three-axis product graph is a `2^{-32}`-robust tester for the four-wise tensor code of `M`,
when `M` has full row rank, distinct codewords of its code are at distance at least `d`,
`2 ≤ n`, `1 < d ≤ n`, and `7/8 ≤ ((d-1)/n)^4`.

The paper's displayed hypothesis `(d-1/n)^4 ≤ 7/8` has the inequality reversed; this uses the
lower bound `7/8 ≤ ((d-1)/n)^4` that its proof uses (`ERRATA.md` E3). -/
theorem fourTwo_soundness
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} [Fintype K] [DecidableEq K]
    (M : Matrix K (Fin n) F)
    (hM : Function.Injective M.vecMulLinear)
    (hd : ∀ {x y : Fin n → F},
      x ∈ Tensor.generatorCode M → y ∈ Tensor.generatorCode M →
      x ≠ y → d ≤ hammingDistance x y)
    (hn : 2 ≤ n) (hd1 : 1 < d) (hdn : d ≤ n)
    (hq4 : (7 : ℝ) / 8 ≤
      (((d - 1 : ℕ) : ℝ) / (n : ℝ)) ^ 4) :
    0 ≤ (2 : ℝ)⁻¹ ^ 32 ∧
      ∀ r : Word (AxisLeft n 3) F,
        (2 : ℝ)⁻¹ ^ 32 *
            distanceToCode
              (tannerProduct
                ((axisProductGraph n 3).compose
                  (axisProductGraphFin n 2))
                (axisLocalTensorCode M)) r ≤
          expectedRobustness
            ((axisProductGraph n 3).compose
              (axisProductGraphFin n 2))
            (axisLocalTensorCode M) r := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  let q : ℝ := ((d - 1 : ℕ) : ℝ) / (n : ℝ)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ hnR).2
    norm_num
    exact_mod_cast (show d ≤ n + 1 by omega)
  have hq4 : (7 : ℝ) / 8 ≤ q ^ 4 := by simpa [q] using hq4
  have hq4_le_q3 : q ^ 4 ≤ q ^ 3 := by
    calc
      q ^ 4 = q ^ 3 * q := by rw [pow_succ]
      _ ≤ q ^ 3 * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = q ^ 3 := by ring
  have hq4_le_q2 : q ^ 4 ≤ q ^ 2 := by
    have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
    calc
      q ^ 4 = q ^ 2 * q ^ 2 := by rw [← pow_add]
      _ ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = q ^ 2 := by ring
  have hratio : q ≤ (d : ℝ) / (n : ℝ) := by
    dsimp [q]
    apply div_le_div_of_nonneg_right
    · exact_mod_cast (Nat.sub_le d 1)
    · positivity
  have hratio2 : q ^ 2 ≤ ((d : ℝ) / (n : ℝ)) ^ 2 := by gcongr
  have hratio3 : q ^ 3 ≤ ((d : ℝ) / (n : ℝ)) ^ 3 := by gcongr
  have hdegree2 :
      (7 : ℝ) / 8 ≤ ((d ^ 2 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) := by
    simpa [Nat.cast_pow, div_pow] using hq4.trans (hq4_le_q2.trans hratio2)
  have hdegree3 :
      (7 : ℝ) / 8 ≤ ((d ^ 3 : ℕ) : ℝ) / ((n ^ 3 : ℕ) : ℝ) := by
    simpa [Nat.cast_pow, div_pow] using hq4.trans (hq4_le_q3.trans hratio3)
  let : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let : Nonempty (AxisRight n 2) :=
    ⟨(⟨0, Nat.zero_lt_succ 2⟩, ⟨0, hn0⟩)⟩
  let : Nonempty (AxisRight n 3) :=
    ⟨(⟨0, Nat.zero_lt_succ 3⟩, ⟨0, hn0⟩)⟩
  let : Nonempty (AxisRight n 3 × AxisRight n 2) := inferInstance
  have h1base := mProduct_soundness M hM hd (by omega) hn hd1 hdn hdegree3
  dsimp at h1base
  have h1 :
      IsRobust (axisProductGraph n 3)
        (tannerProduct (axisProductGraphFin n 2)
          (axisLocalTensorCode M))
        ((2 : ℝ)⁻¹ ^ 14 * q ^ 8) := by
    rw [axisProductGraphFin_code_eq M hM]
    constructor
    · exact h1base.1
    · intro r
      simpa [q] using h1base.2 r
  have h2 :
      IsRobust (axisProductGraphFin n 2) (axisLocalTensorCode M)
        ((2 : ℝ)⁻¹ ^ 14 * q ^ 6) :=
    axisProductGraphFin_isRobust M hM hd hn hd1 hdn hdegree2
  have hcomp := isRobust_comp
    (axisProductGraph n 3) (axisProductGraphFin n 2)
    (axisLocalTensorCode M) h1 h2
  have hq16 : (7 / 8 : ℝ) ^ 4 ≤ q ^ 16 := by
    calc
      (7 / 8 : ℝ) ^ 4 ≤ (q ^ 4) ^ 4 := by gcongr
      _ = q ^ 16 := by rw [← pow_mul]
  have hq16_le_q14 : q ^ 16 ≤ q ^ 14 := by
    have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
    calc
      q ^ 16 = q ^ 14 * q ^ 2 := by rw [← pow_add]
      _ ≤ q ^ 14 * 1 := mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = q ^ 14 := by ring
  have hq14 : (1 / 16 : ℝ) ≤ q ^ 14 := by
    calc
      (1 / 16 : ℝ) ≤ (7 / 8 : ℝ) ^ 4 := by norm_num
      _ ≤ q ^ 16 := hq16
      _ ≤ q ^ 14 := hq16_le_q14
  have halpha :
      (2 : ℝ)⁻¹ ^ 32 ≤
        ((2 : ℝ)⁻¹ ^ 14 * q ^ 8) *
          ((2 : ℝ)⁻¹ ^ 14 * q ^ 6) := by
    calc
      (2 : ℝ)⁻¹ ^ 32 =
          ((2 : ℝ)⁻¹ ^ 28) * (1 / 16 : ℝ) := by norm_num
      _ ≤ ((2 : ℝ)⁻¹ ^ 28) * q ^ 14 :=
        mul_le_mul_of_nonneg_left hq14 (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ 14 * q ^ 8) *
          ((2 : ℝ)⁻¹ ^ 14 * q ^ 6) := by ring_nf
  refine ⟨by positivity, ?_⟩
  intro r
  have hdist_nonneg :
      0 ≤ distanceToCode
        (tannerProduct ((axisProductGraph n 3).compose
          (axisProductGraphFin n 2)) (axisLocalTensorCode M)) r :=
    distanceToCode_nonneg _ _
  calc
    (2 : ℝ)⁻¹ ^ 32 *
        distanceToCode
          (tannerProduct ((axisProductGraph n 3).compose
            (axisProductGraphFin n 2)) (axisLocalTensorCode M)) r ≤
        (((2 : ℝ)⁻¹ ^ 14 * q ^ 8) *
          ((2 : ℝ)⁻¹ ^ 14 * q ^ 6)) *
          distanceToCode
            (tannerProduct ((axisProductGraph n 3).compose
              (axisProductGraphFin n 2)) (axisLocalTensorCode M)) r :=
      mul_le_mul_of_nonneg_right halpha hdist_nonneg
    _ ≤ expectedRobustness
        ((axisProductGraph n 3).compose (axisProductGraphFin n 2))
        (axisLocalTensorCode M) r := hcomp.2 r

end
end Composition
end
end PCP.RobustLTC
