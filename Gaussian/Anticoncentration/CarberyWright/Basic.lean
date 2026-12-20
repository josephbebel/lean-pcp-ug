import Gaussian.Measure.Basic
import Gaussian.Anticoncentration.DensityBounds
import Gaussian.Anticoncentration.SmallBall.Basic
import Gaussian.Anticoncentration.CarberyWright.Const
import Gaussian.Anticoncentration.CarberyWright.Localization
import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
open Finset

/-!
# Carbery–Wright anti-concentration (Gaussian)

The Carbery–Wright proposition used by Filmus–Kindler–Mossel–Wimmer (*Invariance principle on
the slice*, CCC 2016): a degree-`d` multilinear polynomial with Gaussian variance `1` cannot
concentrate too much on intervals.  Together with the Lévy-distance corollary it gives the
CDF-distance corollaries of that paper.

This file proves the affine case `d = 1` directly; degrees `d ≥ 2` come from the localization
argument (`CarberyWright.gaussianPi_real_abs_sub_eval_le_of_degree_ge_two`).
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace CarberyWright
open Boolean

lemma three_div_sqrt_two_pi_le_hundred :
    (3 / Real.sqrt (2 * Real.pi)) ≤ 100 := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by
    have : 0 < (2 * Real.pi : ℝ) := by positivity
    simpa using Real.sqrt_pos.2 this
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h : (1 : ℝ) ≤ (2 * Real.pi : ℝ) := by
      nlinarith [Real.pi_gt_three]
    exact (Real.one_le_sqrt).2 h
  have hle_one_div : (1 / Real.sqrt (2 * Real.pi) : ℝ) ≤ 1 := by
    have h :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 : ℝ)) hsqrt_ge_one
    simpa using h
  have hle3 : (3 / Real.sqrt (2 * Real.pi)) ≤ 3 := by
    have h := mul_le_mul_of_nonneg_left hle_one_div (by positivity : (0 : ℝ) ≤ (3 : ℝ))
    simpa [div_eq_mul_inv, mul_assoc] using h
  have : (3 : ℝ) ≤ 100 := by
    norm_num
  linarith

lemma eq_affinePart_of_hasDegreeAtMost_one
    {n : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost 1) :
    q = Gaussian.SmallBall.affinePart q := by
  classical
  ext S
  by_cases hS0 : S = ∅
  · subst hS0
    simp [Gaussian.SmallBall.affinePart, MultilinearPoly.const, MultilinearPoly.coord,
      Finset.empty_ne_singleton]
  · by_cases hS1 : ∃ i : Fin n, S = ({i} : Finset (Fin n))
    · rcases hS1 with ⟨i, rfl⟩
      simp [Gaussian.SmallBall.affinePart, MultilinearPoly.const, MultilinearPoly.coord]
    · have hcard : 1 < S.card := by
        have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        have hcard_pos : 0 < S.card := Finset.card_pos.mpr hnonempty
        by_contra hle
        have hcard_le_one : S.card ≤ 1 := Nat.le_of_not_gt hle
        have hcard_eq_one : S.card = 1 := le_antisymm hcard_le_one hcard_pos
        rcases Finset.card_eq_one.mp hcard_eq_one with ⟨i, hi⟩
        exact hS1 ⟨i, hi⟩
      have hqS : q.coeff S = 0 := hq S hcard
      -- `affinePart` has no coefficients on sets of size ≥ 2.
      have hAff : (Gaussian.SmallBall.affinePart q).coeff S = 0 := by
        exact Gaussian.SmallBall.affinePart_coeff_eq_zero_of_not_empty_or_singleton
          (q := q) (S := S) hS0 hS1
      simp [hqS, hAff]

lemma higherCoeffSqSum_eq_zero_of_hasDegreeAtMost_one
    {n : ℕ} (q : MultilinearPoly n) (hq : q.hasDegreeAtMost 1) :
    Gaussian.SmallBall.higherCoeffSqSum q = 0 := by
  classical
  unfold Gaussian.SmallBall.higherCoeffSqSum
  refine Finset.sum_eq_zero ?_
  intro S hS
  by_cases hcard : 2 ≤ S.card
  · have : q.coeff S = 0 := hq S (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hcard)
    simp [hcard, this]
  · simp [hcard]

/-- The case `d = 1` of `gaussianPi_real_abs_sub_eval_le`: for an affine `q` with Gaussian
variance `1`, `γ{z | |q z - x| ≤ ε} ≤ 100 ε`. -/
lemma gaussianPi_real_abs_sub_eval_le_of_hasDegreeAtMost_one_var_one
    {n : ℕ} (q : MultilinearPoly n)
    (hqdeg : q.hasDegreeAtMost 1)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (x ε : ℝ) (hε : 0 < ε) :
    (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
      ≤ 100 * (ε ^ (1 / (1 : ℝ))) := by
  classical
  have hε_nonneg : 0 ≤ ε := le_of_lt hε
  -- Enlarge the event to `x - 2ε < q z ≤ x + ε`, a half-open interval of width `3ε`.
  have hsubset :
      {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ⊆
        {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε} := by
    intro z hz
    have hz' : |q.eval z - x| ≤ ε := by
      simpa using hz
    have hz'' := abs_le.mp hz'
    constructor <;> linarith
  have hmono :
      (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤
        (gaussianPi n).real {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε} :=
    MeasureTheory.measureReal_mono hsubset
  -- Convert `q` to an affine polynomial and use the affine interval bound.
  let a : Fin n → ℝ := fun i => q.coeff ({i} : Finset (Fin n))
  have hq_aff : q = Gaussian.SmallBall.affinePart q :=
    eq_affinePart_of_hasDegreeAtMost_one (n := n) q hqdeg
  have hsq :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 =
        Gaussian.SmallBall.singletonCoeffSqSum q := by
    have hmain :=
      Gaussian.SmallBall.gaussianVariance_eval_eq_singletonCoeffSqSum_add_higherCoeffSqSum (n := n) q
    rw [higherCoeffSqSum_eq_zero_of_hasDegreeAtMost_one (n := n) (q := q) hqdeg] at hmain
    simpa using hmain
  have ha : ∑ i : Fin n, (a i) ^ 2 = 1 := by
    -- `‖a‖₂² = 1`: the variance of an affine `q` is the sum of its squared singleton coefficients.
    have : Gaussian.SmallBall.singletonCoeffSqSum q = ∑ i : Fin n, (a i) ^ 2 := by
      rfl
    rw [this] at hsq
    linarith [hsq, hvar]
  have hIoc :
      (gaussianPi n).real {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε}
        ≤ (1 / Real.sqrt (2 * Real.pi)) * (3 * ε) := by
    -- `q z = q.coeff ∅ + ⟨a, z⟩`, since `q` is affine.
    have hqeval :
        ∀ z : Fin n → ℝ,
          q.eval z = q.coeff ∅ + linearFunctional a z := by
      intro z
      have := congrArg (fun (Q : MultilinearPoly n) => Q.eval z) hq_aff
      simpa [Gaussian.SmallBall.affinePart_eval, a, add_comm, add_left_comm, add_assoc] using this
    have hset :
        {z : Fin n → ℝ | x - 2 * ε < q.eval z ∧ q.eval z ≤ x + ε} =
          {z : Fin n → ℝ |
            x - 2 * ε < linearFunctional a z + q.coeff ∅ ∧
              linearFunctional a z + q.coeff ∅ ≤ x - 2 * ε + (3 * ε)} := by
      ext z
      have hx : x + ε = x - 2 * ε + (3 * ε) := by ring
      constructor <;> intro hz
      · refine ⟨?_, ?_⟩
        · simpa [hqeval z, add_comm, add_left_comm, add_assoc] using hz.1
        · simpa [hqeval z, hx, add_comm, add_left_comm, add_assoc] using hz.2
      · refine ⟨?_, ?_⟩
        · simpa [hqeval z, add_comm, add_left_comm, add_assoc] using hz.1
        · simpa [hqeval z, hx, add_comm, add_left_comm, add_assoc] using hz.2
    rw [hset]
    have hη_nonneg : 0 ≤ 3 * ε := by nlinarith
    -- The affine interval bound with `v := a` and `η := 3ε`.
    have hbound :=
      Gaussian.gaussianPi_real_interval_affine_le (n := n) (v := a) (hv := ha)
        (c := q.coeff ∅) (σ := x - 2 * ε) (η := 3 * ε) hη_nonneg
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hbound
  have hfinal :
      (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε} ≤
        100 * ε := by
    have hle :
        (1 / Real.sqrt (2 * Real.pi)) * (3 * ε) ≤ 100 * ε := by
      have hconst := three_div_sqrt_two_pi_le_hundred
      have hrew : (1 / Real.sqrt (2 * Real.pi)) * (3 * ε) = (3 / Real.sqrt (2 * Real.pi)) * ε := by
        ring
      have hmul : (3 / Real.sqrt (2 * Real.pi)) * ε ≤ 100 * ε :=
        mul_le_mul_of_nonneg_right hconst hε_nonneg
      calc
        (1 / Real.sqrt (2 * Real.pi)) * (3 * ε)
            = (3 / Real.sqrt (2 * Real.pi)) * ε := hrew
        _ ≤ 100 * ε := hmul
    exact le_trans (le_trans hmono hIoc) hle
  simpa [Real.rpow_one] using hfinal

/-- **Carbery–Wright (Gaussian).**

For a multilinear polynomial `q` of degree at most `d ≥ 1` with Gaussian variance `1`, and every
`x` and `ε > 0`, `γ{z | |q z - x| ≤ ε} ≤ cwConst · d · ε^(1/d)`.

This is the analytic input for the CDF-distance corollary of Filmus–Kindler–Mossel–Wimmer. -/
theorem gaussianPi_real_abs_sub_eval_le
    {n : ℕ} (q : MultilinearPoly n) (d : ℕ) (hd : 0 < d)
    (hqdeg : q.hasDegreeAtMost d)
    (hvar :
      gaussianMean n (fun z => (q.eval z) ^ 2) - (gaussianMean n (fun z => q.eval z)) ^ 2 = 1)
    (x ε : ℝ) (hε : 0 < ε) :
    (gaussianPi n).real {z : Fin n → ℝ | |q.eval z - x| ≤ ε}
      ≤ cwConst * (d : ℝ) * (ε ^ (1 / (d : ℝ))) := by
  -- The case `d = 1` is the affine bound; `d ≥ 2` is the localization argument.
  cases d with
  | zero =>
      cases (Nat.lt_asymm hd hd)
  | succ d' =>
      cases d' with
      | zero =>
          -- `d = 1`: affine case.
          have hq1 : q.hasDegreeAtMost 1 := by
            simpa using hqdeg
          have hbase :=
            gaussianPi_real_abs_sub_eval_le_of_hasDegreeAtMost_one_var_one
              (n := n) (q := q) hq1 hvar (x := x) (ε := ε) hε
          simp at hbase ⊢
          exact le_trans hbase (mul_le_mul_of_nonneg_right hundred_le_cwConst (le_of_lt hε))
      | succ d'' =>
          -- Degree ≥ 2: the localization argument.
          have hd_ge_two : 2 ≤ Nat.succ (Nat.succ d'') := by omega
          simpa using
            CarberyWright.gaussianPi_real_abs_sub_eval_le_of_degree_ge_two
              (n := n) (q := q) (d := Nat.succ (Nat.succ d'')) hd_ge_two hqdeg hvar x ε hε

end CarberyWright

end

end

end Gaussian
