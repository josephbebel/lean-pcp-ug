import UniqueGames.LongCodeMOO.Analytic.C3Concrete
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An explicit smooth approximation of `dist(·, [0, 1])²`

The Mossel–O'Donnell–Oleszkiewicz (MOO) analysis of the long-code test applies invariance to a
`C^3` function approximating `t ↦ dist(t, [0, 1])²`. This file defines such a family explicitly:
`mooExplicitZeta lam` replaces the two kinks of `dist(t, [0, 1])²` at `0` and `1` by the rescaled
degree-`7` polynomial patch `mooSmoothPatchPoly` on windows of width `2 lam`. It proves the
endpoint values of the patch and its derivatives, coarse sup-norm bounds, the uniform approximation
`|mooExplicitZeta lam x - dist(x, [0, 1])²| ≤ 6 lam²`, and exact agreement outside the transition
windows. The `C^3` regularity across the transition points is the statement
`MooExplicitZetaC3Bound`, proved in `UniqueGames.LongCodeMOO.Zeta.Gluing`.
-/

namespace UniqueGames
section

noncomputable section

open Real

/-- The degree-`7` polynomial patch used to smooth the kink of `x ↦ (max (-x) 0)^2`. -/
def mooSmoothPatchPoly (t : ℝ) : ℝ :=
  -((1 : ℝ) / 32) * t ^ 7 +
    (5 / 32 : ℝ) * t ^ 5 -
    (15 / 32 : ℝ) * t ^ 3 +
    (1 / 2 : ℝ) * t ^ 2 -
    (5 / 32 : ℝ) * t

/-- First derivative polynomial for `mooSmoothPatchPoly`. -/
def mooSmoothPatchPolyDeriv1 (t : ℝ) : ℝ :=
  -((7 : ℝ) / 32) * t ^ 6 +
    (25 / 32 : ℝ) * t ^ 4 -
    (45 / 32 : ℝ) * t ^ 2 +
    t -
    (5 / 32 : ℝ)

/-- Second derivative polynomial for `mooSmoothPatchPoly`. -/
def mooSmoothPatchPolyDeriv2 (t : ℝ) : ℝ :=
  -((21 : ℝ) / 16) * t ^ 5 +
    (25 / 8 : ℝ) * t ^ 3 -
    (45 / 16 : ℝ) * t + 1

/-- Third derivative polynomial for `mooSmoothPatchPoly`. -/
def mooSmoothPatchPolyDeriv3 (t : ℝ) : ℝ :=
  -((105 : ℝ) / 16) * t ^ 4 +
    (75 / 8 : ℝ) * t ^ 2 -
    (45 / 16 : ℝ)

lemma mooSmoothPatchPoly_neg_one : mooSmoothPatchPoly (-1) = 1 := by
  norm_num [mooSmoothPatchPoly]

lemma mooSmoothPatchPolyDeriv1_neg_one : mooSmoothPatchPolyDeriv1 (-1) = -2 := by
  unfold mooSmoothPatchPolyDeriv1
  ring_nf

lemma mooSmoothPatchPolyDeriv2_neg_one : mooSmoothPatchPolyDeriv2 (-1) = 2 := by
  unfold mooSmoothPatchPolyDeriv2
  ring_nf

lemma mooSmoothPatchPolyDeriv3_neg_one : mooSmoothPatchPolyDeriv3 (-1) = 0 := by
  unfold mooSmoothPatchPolyDeriv3
  ring_nf

lemma mooSmoothPatchPoly_one : mooSmoothPatchPoly 1 = 0 := by
  unfold mooSmoothPatchPoly
  ring_nf

lemma mooSmoothPatchPolyDeriv1_one : mooSmoothPatchPolyDeriv1 1 = 0 := by
  unfold mooSmoothPatchPolyDeriv1
  ring_nf

lemma mooSmoothPatchPolyDeriv2_one : mooSmoothPatchPolyDeriv2 1 = 0 := by
  unfold mooSmoothPatchPolyDeriv2
  ring_nf

lemma mooSmoothPatchPolyDeriv3_one : mooSmoothPatchPolyDeriv3 1 = 0 := by
  unfold mooSmoothPatchPolyDeriv3
  ring_nf

lemma abs_pow_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) (k : ℕ) : |t ^ k| ≤ 1 := by
  have ht_nonneg : 0 ≤ |t| := abs_nonneg _
  calc
    |t ^ k| = |t| ^ k := by rw [abs_pow]
    _ ≤ 1 ^ k := by
          gcongr
    _ = 1 := by simp

lemma sq_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : t ^ 2 ≤ 1 := by
  have hpow := abs_pow_le_one_of_abs_le_one ht 2
  simpa [abs_pow, abs_of_nonneg (sq_nonneg t)] using hpow

lemma fourth_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : t ^ 4 ≤ 1 := by
  have hpow := abs_pow_le_one_of_abs_le_one ht 4
  have hnonneg : 0 ≤ t ^ 4 := by positivity
  exact le_trans (by simpa [abs_of_nonneg hnonneg] using hpow) le_rfl

lemma fifth_abs_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : |t ^ 5| ≤ 1 :=
  abs_pow_le_one_of_abs_le_one ht 5

lemma third_abs_le_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : |t ^ 3| ≤ 1 :=
  abs_pow_le_one_of_abs_le_one ht 3

lemma abs_add_three_le (a b c : ℝ) :
    |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |(a + b) + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := by
      gcongr
      exact abs_add_le _ _
    _ = |a| + |b| + |c| := by ring

lemma abs_add_five_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  calc
    |(a + b + c) + d + e| ≤ |a + b + c| + |d| + |e| := by
      have habcd : |(a + b + c) + d| ≤ |a + b + c| + |d| := abs_add_le _ _
      have habcde : |((a + b + c) + d) + e| ≤ |(a + b + c) + d| + |e| := abs_add_le _ _
      linarith
    _ ≤ (|a| + |b| + |c|) + |d| + |e| := by
      gcongr
      exact abs_add_three_le _ _ _
    _ = |a| + |b| + |c| + |d| + |e| := by ring

lemma mooSmoothPatchPoly_abs_le_two {t : ℝ} (ht : |t| ≤ 1) :
    |mooSmoothPatchPoly t| < 2 := by
  have h7 : |t ^ 7| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 7
  have h5 : |t ^ 5| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 5
  have h3 : |t ^ 3| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 3
  have h2 : |t ^ 2| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 2
  have h1 : |t| ≤ 1 := ht
  have h7' : |-((1 : ℝ) / 32) * t ^ 7| ≤ 1 / 32 := by
    calc
      |-((1 : ℝ) / 32) * t ^ 7| = |-(1 / 32 : ℝ)| * |t ^ 7| := by
        rw [abs_mul]
      _ = (1 / 32 : ℝ) * |t ^ 7| := by norm_num
      _ ≤ (1 / 32 : ℝ) * 1 := by
        nlinarith
      _ = 1 / 32 := by ring
  have h5' : |(5 / 32 : ℝ) * t ^ 5| ≤ 5 / 32 := by
    calc
      |(5 / 32 : ℝ) * t ^ 5| = |(5 / 32 : ℝ)| * |t ^ 5| := by
        rw [abs_mul]
      _ = (5 / 32 : ℝ) * |t ^ 5| := by norm_num
      _ ≤ (5 / 32 : ℝ) * 1 := by
        nlinarith
      _ = 5 / 32 := by ring
  have h3' : |-((15 : ℝ) / 32) * t ^ 3| ≤ 15 / 32 := by
    calc
      |-((15 : ℝ) / 32) * t ^ 3| = |-(15 / 32 : ℝ)| * |t ^ 3| := by
        rw [abs_mul]
      _ = (15 / 32 : ℝ) * |t ^ 3| := by norm_num
      _ ≤ (15 / 32 : ℝ) * 1 := by
        nlinarith
      _ = 15 / 32 := by ring
  have h2' : |(1 / 2 : ℝ) * t ^ 2| ≤ 1 / 2 := by
    calc
      |(1 / 2 : ℝ) * t ^ 2| = |(1 / 2 : ℝ)| * |t ^ 2| := by
        rw [abs_mul]
      _ = (1 / 2 : ℝ) * |t ^ 2| := by norm_num
      _ ≤ (1 / 2 : ℝ) * 1 := by
        nlinarith
      _ = 1 / 2 := by ring
  have h1' : |-((5 : ℝ) / 32) * t| ≤ 5 / 32 := by
    calc
      |-((5 : ℝ) / 32) * t| = |-(5 / 32 : ℝ)| * |t| := by
        rw [abs_mul]
      _ = (5 / 32 : ℝ) * |t| := by norm_num
      _ ≤ (5 / 32 : ℝ) * 1 := by
        nlinarith
      _ = 5 / 32 := by ring
  unfold mooSmoothPatchPoly
  have hsum :
      |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 - (15 / 32 : ℝ) * t ^ 3 +
          (1 / 2 : ℝ) * t ^ 2 - (5 / 32 : ℝ) * t|
        ≤ 1 / 32 + 5 / 32 + 15 / 32 + 1 / 2 + 5 / 32 := by
    have habs1 :
        |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 - (15 / 32 : ℝ) * t ^ 3 +
            (1 / 2 : ℝ) * t ^ 2 - (5 / 32 : ℝ) * t|
          ≤
            |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 - (15 / 32 : ℝ) * t ^ 3 +
                (1 / 2 : ℝ) * t ^ 2| + |-(5 / 32 : ℝ) * t| := by
      have hterm :
          -(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 -
              (15 / 32 : ℝ) * t ^ 3 + (1 / 2 : ℝ) * t ^ 2 - (5 / 32 : ℝ) * t =
            (-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 -
              (15 / 32 : ℝ) * t ^ 3 + (1 / 2 : ℝ) * t ^ 2) +
              (-(5 / 32 : ℝ) * t) := by
        ring
      rw [hterm]
      exact abs_add_le _ _
    have habs2 :
        |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 - (15 / 32 : ℝ) * t ^ 3 +
            (1 / 2 : ℝ) * t ^ 2|
          ≤
            |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 - (15 / 32 : ℝ) * t ^ 3| +
              |(1 / 2 : ℝ) * t ^ 2| := by
      have hterm :
          -(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 -
              (15 / 32 : ℝ) * t ^ 3 + (1 / 2 : ℝ) * t ^ 2 =
            (-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 -
              (15 / 32 : ℝ) * t ^ 3) + ((1 / 2 : ℝ) * t ^ 2) := by
        ring
      rw [hterm]
      exact abs_add_le _ _
    have habs3 :
        |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 - (15 / 32 : ℝ) * t ^ 3|
          ≤
            |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5| + |-(15 / 32 : ℝ) * t ^ 3| := by
      have hterm :
          -(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5 -
              (15 / 32 : ℝ) * t ^ 3 =
            (-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5) +
              (-(15 / 32 : ℝ) * t ^ 3) := by
        ring
      rw [hterm]
      exact abs_add_le _ _
    have habs4 :
        |-(1 / 32 : ℝ) * t ^ 7 + (5 / 32 : ℝ) * t ^ 5|
          ≤ |-(1 / 32 : ℝ) * t ^ 7| + |(5 / 32 : ℝ) * t ^ 5| := by
      exact abs_add_le _ _
    linarith [habs1, habs2, habs3, habs4, h7', h5', h3', h2', h1']
  refine lt_of_le_of_lt hsum ?_
  norm_num

lemma mooSmoothPatchPolyDeriv3_abs_lt_nineteen {t : ℝ} (ht : |t| ≤ 1) :
    |mooSmoothPatchPolyDeriv3 t| < 19 := by
  have h4 : |t ^ 4| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 4
  have h2 : |t ^ 2| ≤ 1 := abs_pow_le_one_of_abs_le_one ht 2
  have h4' : |-((105 : ℝ) / 16) * t ^ 4| ≤ 105 / 16 := by
    calc
      |-((105 : ℝ) / 16) * t ^ 4| = |-(105 / 16 : ℝ)| * |t ^ 4| := by
        rw [abs_mul]
      _ = (105 / 16 : ℝ) * |t ^ 4| := by norm_num
      _ ≤ (105 / 16 : ℝ) * 1 := by
        nlinarith
      _ = 105 / 16 := by ring
  have h2' : |(75 / 8 : ℝ) * t ^ 2| ≤ 75 / 8 := by
    calc
      |(75 / 8 : ℝ) * t ^ 2| = |(75 / 8 : ℝ)| * |t ^ 2| := by
        rw [abs_mul]
      _ = (75 / 8 : ℝ) * |t ^ 2| := by norm_num
      _ ≤ (75 / 8 : ℝ) * 1 := by
        nlinarith
      _ = 75 / 8 := by ring
  have hconst : |-((45 : ℝ) / 16)| ≤ 45 / 16 := by
    norm_num
  unfold mooSmoothPatchPolyDeriv3
  have hsum :
      |-(105 / 16 : ℝ) * t ^ 4 + (75 / 8 : ℝ) * t ^ 2 - (45 / 16 : ℝ)|
        ≤ 105 / 16 + 75 / 8 + 45 / 16 := by
    have habs1 :
        |-(105 / 16 : ℝ) * t ^ 4 + (75 / 8 : ℝ) * t ^ 2 - (45 / 16 : ℝ)|
          ≤ |-(105 / 16 : ℝ) * t ^ 4 + (75 / 8 : ℝ) * t ^ 2| + |-(45 / 16 : ℝ)| := by
      have hterm :
          -(105 / 16 : ℝ) * t ^ 4 + (75 / 8 : ℝ) * t ^ 2 - (45 / 16 : ℝ) =
            (-(105 / 16 : ℝ) * t ^ 4 + (75 / 8 : ℝ) * t ^ 2) +
              (-(45 / 16 : ℝ)) := by
        ring
      rw [hterm]
      exact abs_add_le _ _
    have habs2 :
        |-(105 / 16 : ℝ) * t ^ 4 + (75 / 8 : ℝ) * t ^ 2|
          ≤ |-(105 / 16 : ℝ) * t ^ 4| + |(75 / 8 : ℝ) * t ^ 2| := by
      exact abs_add_le _ _
    linarith [habs1, habs2, h4', h2', hconst]
  refine lt_of_le_of_lt hsum ?_
  norm_num

/-- One-sided smoothing of `x ↦ (max (-x) 0)²`: equal to `x²` for `x ≤ -lam`, to
`lam² · mooSmoothPatchPoly (x / lam)` for `-lam < x ≤ lam`, and to `0` for `x > lam`. -/
def mooOneSidedZetaPatch (lam x : ℝ) : ℝ :=
  if x ≤ -lam then x ^ 2
  else if x ≤ lam then lam ^ 2 * mooSmoothPatchPoly (x / lam)
  else 0

/-- The explicit smooth approximation
`mooOneSidedZetaPatch lam x + mooOneSidedZetaPatch lam (1 - x)` of `t ↦ dist(t, [0, 1])²`. -/
def mooExplicitZeta (lam x : ℝ) : ℝ :=
  mooOneSidedZetaPatch lam x + mooOneSidedZetaPatch lam (1 - x)

lemma measurable_mooOneSidedZetaPatch (lam : ℝ) :
    Measurable (mooOneSidedZetaPatch lam) := by
  let s1 : Set ℝ := {x | x ≤ -lam}
  let s2 : Set ℝ := {x | x ≤ lam}
  have hs1 : MeasurableSet s1 := by
    simpa [s1] using
      (measurableSet_le measurable_id measurable_const : MeasurableSet {x : ℝ | x ≤ -lam})
  have hs2 : MeasurableSet s2 := by
    simpa [s2] using
      (measurableSet_le measurable_id measurable_const : MeasurableSet {x : ℝ | x ≤ lam})
  have hsq : Measurable (fun x : ℝ => x ^ 2) := by
    fun_prop
  have hmid : Measurable (fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam)) := by
    unfold mooSmoothPatchPoly
    fun_prop
  have hinner :
      Measurable (s2.piecewise (fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam)) (fun _ : ℝ => 0)) := by
    exact Measurable.piecewise hs2 hmid measurable_const
  have hpatch :
      mooOneSidedZetaPatch lam =
        s1.piecewise (fun x : ℝ => x ^ 2)
          (s2.piecewise (fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam))
            (fun _ : ℝ => 0)) := by
    funext x
    by_cases h1 : x ≤ -lam
    · simp [mooOneSidedZetaPatch, s1, h1]
    · by_cases h2 : x ≤ lam
      · simp [mooOneSidedZetaPatch, s1, s2, h1, h2]
      · simp [mooOneSidedZetaPatch, s1, s2, h1, h2]
  rw [hpatch]
  exact Measurable.piecewise hs1 hsq hinner

lemma measurable_mooExplicitZeta (lam : ℝ) :
    Measurable (mooExplicitZeta lam) := by
  unfold mooExplicitZeta
  refine (measurable_mooOneSidedZetaPatch lam).add ?_
  exact (measurable_mooOneSidedZetaPatch lam).comp (by fun_prop)

lemma mooOneSidedZetaPatch_eq_sq_of_le_neg
    {lam x : ℝ} (hx : x ≤ -lam) :
    mooOneSidedZetaPatch lam x = x ^ 2 := by
  unfold mooOneSidedZetaPatch
  simp [hx]

lemma mooOneSidedZetaPatch_eq_zero_of_lt
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    mooOneSidedZetaPatch lam x = 0 := by
  unfold mooOneSidedZetaPatch
  have hnot_left : ¬ x ≤ -lam := by linarith
  simp [hnot_left, not_le.mpr hx]

lemma abs_mooOneSidedZetaPatch_le_two_lambda_sq
    {lam x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ lam) :
    |mooOneSidedZetaPatch lam x| ≤ 2 * lam ^ 2 := by
  have hxle : x ≤ lam := by
    have := abs_le.mp hx
    linarith
  by_cases hleft : x ≤ -lam
  · have hxlower : -lam ≤ x := by
      have hx' := abs_le.mp hx
      linarith
    have hxeq : x = -lam := by linarith
    rw [mooOneSidedZetaPatch_eq_sq_of_le_neg hleft, hxeq]
    have hsq : lam ^ 2 ≤ 2 * lam ^ 2 := by
      nlinarith [sq_nonneg lam]
    simpa [abs_of_nonneg (sq_nonneg lam)] using hsq
  · have hratio : |x / lam| ≤ 1 := by
      rw [abs_div]
      exact (div_le_iff₀ (abs_pos.mpr hlam.ne')).2 (by simpa [abs_of_pos hlam] using hx)
    have hpatch_eq : mooOneSidedZetaPatch lam x = lam ^ 2 * mooSmoothPatchPoly (x / lam) := by
      unfold mooOneSidedZetaPatch
      simp [hleft, hxle]
    rw [hpatch_eq]
    calc
      |lam ^ 2 * mooSmoothPatchPoly (x / lam)|
          = |lam ^ 2| * |mooSmoothPatchPoly (x / lam)| := by rw [abs_mul]
      _ = lam ^ 2 * |mooSmoothPatchPoly (x / lam)| := by
            simp [abs_of_nonneg (sq_nonneg lam)]
      _ ≤ lam ^ 2 * 2 := by
            gcongr
            exact le_of_lt (mooSmoothPatchPoly_abs_le_two hratio)
      _ = 2 * lam ^ 2 := by ring

lemma mooOneSidedZetaPatch_eq_scaledPoly_of_mem
    {lam x : ℝ} (hxleft : -lam < x) (hxright : x ≤ lam) :
    mooOneSidedZetaPatch lam x = lam ^ 2 * mooSmoothPatchPoly (x / lam) := by
  unfold mooOneSidedZetaPatch
  simp [not_le.mpr hxleft, hxright]

lemma mooScaledPatch_value_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * mooSmoothPatchPoly ((-lam) / lam) = lam ^ 2 := by
  rw [neg_div, div_self hlam.ne', mooSmoothPatchPoly_neg_one]
  ring

lemma mooScaledPatch_deriv1_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    lam * mooSmoothPatchPolyDeriv1 ((-lam) / lam) = -2 * lam := by
  rw [neg_div, div_self hlam.ne', mooSmoothPatchPolyDeriv1_neg_one]
  ring

lemma mooScaledPatch_deriv2_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    mooSmoothPatchPolyDeriv2 ((-lam) / lam) = 2 := by
  rw [neg_div, div_self hlam.ne', mooSmoothPatchPolyDeriv2_neg_one]

lemma mooScaledPatch_deriv3_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    (1 / lam) * mooSmoothPatchPolyDeriv3 ((-lam) / lam) = 0 := by
  rw [neg_div, div_self hlam.ne', mooSmoothPatchPolyDeriv3_neg_one]
  ring

lemma mooScaledPatch_value_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * mooSmoothPatchPoly (lam / lam) = 0 := by
  rw [div_self hlam.ne', mooSmoothPatchPoly_one]
  ring

lemma mooScaledPatch_deriv1_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    lam * mooSmoothPatchPolyDeriv1 (lam / lam) = 0 := by
  rw [div_self hlam.ne', mooSmoothPatchPolyDeriv1_one]
  ring

lemma mooScaledPatch_deriv2_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    mooSmoothPatchPolyDeriv2 (lam / lam) = 0 := by
  rw [div_self hlam.ne', mooSmoothPatchPolyDeriv2_one]

lemma mooScaledPatch_deriv3_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    (1 / lam) * mooSmoothPatchPolyDeriv3 (lam / lam) = 0 := by
  rw [div_self hlam.ne', mooSmoothPatchPolyDeriv3_one]
  ring

/-- For every `lam > 0`, `mooExplicitZeta lam` is `C^3` with third derivative bounded by `40 / lam`
(`MooUniformThirdDerivBound`) and is within `6 lam²` of `dist(·, [0, 1])²` everywhere.

These are the bounds that make the rescaled family `mooExplicitZetaWitness` satisfy
`MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound`. -/
def MooExplicitZetaSmoothApproximation : Prop :=
  ∀ lam : ℝ, 0 < lam →
    MooUniformThirdDerivBound (mooExplicitZeta lam) (40 / lam) ∧
    ∀ x : ℝ,
      |(Gaussian.distToUnitInterval x) ^ 2 - mooExplicitZeta lam x| ≤ 6 * lam ^ 2

/-- The explicit family with `lam` replaced by `lam / sqrt 3`, so that the `6 lam²` approximation
error becomes the `2 lam²` required by `MooZetaSmoothApproximationC3Family`. -/
abbrev mooExplicitZetaWitness (lam x : ℝ) : ℝ :=
  mooExplicitZeta (lam / Real.sqrt 3) x

/-- The rescaled explicit family `mooExplicitZetaWitness` is a `C^3` smooth-approximation family
for `dist(·, [0, 1])²` with third-derivative constant `40 sqrt 3`. -/
theorem mooZetaSmoothApproximationC3Family_of_explicitZeta
    (hζ : MooExplicitZetaSmoothApproximation) :
    MooZetaSmoothApproximationC3Family MooUniformThirdDerivBound mooExplicitZetaWitness := by
  refine ⟨40 * Real.sqrt 3, by positivity, ?_, ?_, ?_⟩
  · intro lam
    simpa [mooExplicitZetaWitness] using measurable_mooExplicitZeta (lam / Real.sqrt 3)
  · intro lam hlam x
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by positivity)]
    have hscaled := (hζ (lam / Real.sqrt 3) (by exact div_pos hlam hsqrt3)).2 x
    have hscale :
        6 * (lam / Real.sqrt 3) ^ 2 = 2 * lam ^ 2 := by
      field_simp [pow_two, hsqrt3.ne']
      nlinarith [hsq3]
    simpa [mooExplicitZetaWitness, hscale] using hscaled
  · intro lam hlam
    have hsqrt3 : 0 < Real.sqrt 3 := by positivity
    have hc3 := (hζ (lam / Real.sqrt 3) (by exact div_pos hlam hsqrt3)).1
    change MooUniformThirdDerivBound (mooExplicitZeta (lam / Real.sqrt 3))
      (40 * Real.sqrt 3 / lam)
    simpa [div_eq_mul_inv, hsqrt3.ne', mul_assoc, mul_left_comm, mul_comm] using hc3

/-- Left-kink square loss `(x_-)^2`, written in the same piecewise form used by the patch. -/
def mooLeftKinkSq (x : ℝ) : ℝ :=
  if x < 0 then x ^ 2 else 0

lemma mooLeftKinkSq_eq_sq_of_neg {x : ℝ} (hx : x < 0) :
    mooLeftKinkSq x = x ^ 2 := by
  unfold mooLeftKinkSq
  simp [hx]

lemma mooLeftKinkSq_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    mooLeftKinkSq x = 0 := by
  unfold mooLeftKinkSq
  simp [not_lt.mpr hx]

lemma sq_le_lambda_sq_of_abs_le {lam x : ℝ} (hx : |x| ≤ lam) :
    x ^ 2 ≤ lam ^ 2 := by
  have hx' := abs_le.mp hx
  nlinarith

lemma abs_mooLeftKinkSq_le_lambda_sq
    {lam x : ℝ} (hx : |x| ≤ lam) :
    |mooLeftKinkSq x| ≤ lam ^ 2 := by
  by_cases hxneg : x < 0
  · rw [mooLeftKinkSq_eq_sq_of_neg hxneg]
    have hsq : x ^ 2 ≤ lam ^ 2 := sq_le_lambda_sq_of_abs_le hx
    simpa [abs_of_nonneg (sq_nonneg x)] using hsq
  · have hxnonneg : 0 ≤ x := le_of_not_gt hxneg
    rw [mooLeftKinkSq_eq_zero_of_nonneg hxnonneg]
    simp [sq_nonneg]

lemma abs_sub_mooOneSidedZetaPatch_leftKink_le_three_lambda_sq
    {lam x : ℝ} (hlam : 0 < lam) :
    |mooOneSidedZetaPatch lam x - mooLeftKinkSq x| ≤ 3 * lam ^ 2 := by
  by_cases hleft : x ≤ -lam
  · rw [mooOneSidedZetaPatch_eq_sq_of_le_neg hleft]
    have hxneg : x < 0 := by linarith
    rw [mooLeftKinkSq_eq_sq_of_neg hxneg]
    simp
    nlinarith [sq_nonneg lam]
  · by_cases hright : lam < x
    · rw [mooOneSidedZetaPatch_eq_zero_of_lt hlam hright]
      have hxnonneg : 0 ≤ x := by linarith
      rw [mooLeftKinkSq_eq_zero_of_nonneg hxnonneg]
      simp
      nlinarith [sq_nonneg lam]
    · have habs : |x| ≤ lam := by
        have hxle : x ≤ lam := le_of_not_gt hright
        rw [abs_le]
        constructor
        · linarith
        · exact hxle
      have hpatch : |mooOneSidedZetaPatch lam x| ≤ 2 * lam ^ 2 :=
        abs_mooOneSidedZetaPatch_le_two_lambda_sq hlam habs
      have hkink : |mooLeftKinkSq x| ≤ lam ^ 2 :=
        abs_mooLeftKinkSq_le_lambda_sq habs
      calc
        |mooOneSidedZetaPatch lam x - mooLeftKinkSq x|
          ≤ |mooOneSidedZetaPatch lam x| + |mooLeftKinkSq x| := by
              simpa [sub_eq_add_neg, abs_neg] using
                abs_add_le (mooOneSidedZetaPatch lam x) (-mooLeftKinkSq x)
        _ ≤ 2 * lam ^ 2 + lam ^ 2 := by linarith
        _ = 3 * lam ^ 2 := by ring

lemma distToUnitInterval_sq_eq_left_plus_reflected_left (x : ℝ) :
    (Gaussian.distToUnitInterval x) ^ 2 = mooLeftKinkSq x + mooLeftKinkSq (1 - x) := by
  unfold Gaussian.distToUnitInterval mooLeftKinkSq
  by_cases hx0 : x < 0
  · have hx1 : ¬ x > 1 := by linarith
    have h1x_nonneg : ¬ (1 - x) < 0 := by linarith
    simp [hx0, h1x_nonneg]
  · by_cases hx1 : x > 1
    · have hx_nonneg : ¬ x < 0 := hx0
      have h1x_neg : 1 - x < 0 := by linarith
      simp [hx_nonneg, hx1, h1x_neg]
      ring
    · have hx_nonneg : ¬ x < 0 := hx0
      have hx_le_one : x ≤ 1 := le_of_not_gt hx1
      have hx_not_gt_one : ¬ x > 1 := hx1
      have h1x_nonneg : ¬ (1 - x) < 0 := by linarith
      simp [hx_nonneg, hx_not_gt_one, h1x_nonneg]

lemma abs_mooExplicitZeta_sub_distToUnitInterval_sq_le_six_lambda_sq
    {lam x : ℝ} (hlam : 0 < lam) :
    |mooExplicitZeta lam x - (Gaussian.distToUnitInterval x) ^ 2| ≤ 6 * lam ^ 2 := by
  have hleft := abs_sub_mooOneSidedZetaPatch_leftKink_le_three_lambda_sq (lam := lam) (x := x) hlam
  have hright := abs_sub_mooOneSidedZetaPatch_leftKink_le_three_lambda_sq (lam := lam) (x := 1 - x) hlam
  rw [distToUnitInterval_sq_eq_left_plus_reflected_left]
  unfold mooExplicitZeta
  calc
    |(mooOneSidedZetaPatch lam x + mooOneSidedZetaPatch lam (1 - x)) -
        (mooLeftKinkSq x + mooLeftKinkSq (1 - x))|
      = |(mooOneSidedZetaPatch lam x - mooLeftKinkSq x) +
          (mooOneSidedZetaPatch lam (1 - x) - mooLeftKinkSq (1 - x))| := by ring_nf
    _ ≤ |mooOneSidedZetaPatch lam x - mooLeftKinkSq x| +
          |mooOneSidedZetaPatch lam (1 - x) - mooLeftKinkSq (1 - x)| := by
            exact abs_add_le _ _
    _ ≤ 3 * lam ^ 2 + 3 * lam ^ 2 := by linarith
    _ = 6 * lam ^ 2 := by ring

lemma mooOneSidedZetaPatch_eq_leftKink_of_outside
    {lam x : ℝ} (hlam : 0 < lam)
    (hout : x ≤ -lam ∨ lam < x) :
    mooOneSidedZetaPatch lam x = mooLeftKinkSq x := by
  rcases hout with hleft | hright
  · rw [mooOneSidedZetaPatch_eq_sq_of_le_neg hleft]
    have hxneg : x < 0 := by linarith
    rw [mooLeftKinkSq_eq_sq_of_neg hxneg]
  · rw [mooOneSidedZetaPatch_eq_zero_of_lt hlam hright]
    have hxnonneg : 0 ≤ x := by linarith
    rw [mooLeftKinkSq_eq_zero_of_nonneg hxnonneg]

theorem mooExplicitZeta_eq_distToUnitInterval_sq_of_outside
    {lam x : ℝ} (hlam : 0 < lam)
    (hx0 : x ≤ -lam ∨ lam < x)
    (hx1 : 1 - x ≤ -lam ∨ lam < 1 - x) :
    mooExplicitZeta lam x = (Gaussian.distToUnitInterval x) ^ 2 := by
  rw [distToUnitInterval_sq_eq_left_plus_reflected_left]
  unfold mooExplicitZeta
  rw [mooOneSidedZetaPatch_eq_leftKink_of_outside hlam hx0]
  rw [mooOneSidedZetaPatch_eq_leftKink_of_outside hlam hx1]

/-- Uniform approximation: `|mooExplicitZeta lam x - dist(x, [0, 1])²| ≤ 6 lam²` for `lam > 0`. -/
theorem mooExplicitZeta_uniformApprox
    {lam x : ℝ} (hlam : 0 < lam) :
    |mooExplicitZeta lam x - (Gaussian.distToUnitInterval x) ^ 2| ≤ 6 * lam ^ 2 :=
  abs_mooExplicitZeta_sub_distToUnitInterval_sq_le_six_lambda_sq hlam

lemma mooOneSidedZetaPatch_eq_zero_of_ge
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam ≤ x) :
    mooOneSidedZetaPatch lam x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact mooOneSidedZetaPatch_eq_zero_of_lt hlam hlt
  · rw [mooOneSidedZetaPatch_eq_scaledPoly_of_mem (by linarith) le_rfl]
    exact mooScaledPatch_value_pos_lambda hlam

lemma mooOneSidedZetaPatch_eq_leftKink_of_outside_closed
    {lam x : ℝ} (hlam : 0 < lam)
    (hout : x ≤ -lam ∨ lam ≤ x) :
    mooOneSidedZetaPatch lam x = mooLeftKinkSq x := by
  rcases hout with hleft | hright
  · rw [mooOneSidedZetaPatch_eq_sq_of_le_neg hleft]
    have hxneg : x < 0 := by linarith
    rw [mooLeftKinkSq_eq_sq_of_neg hxneg]
  · rw [mooOneSidedZetaPatch_eq_zero_of_ge hlam hright]
    have hxnonneg : 0 ≤ x := by linarith
    rw [mooLeftKinkSq_eq_zero_of_nonneg hxnonneg]

theorem mooExplicitZeta_eq_distToUnitInterval_sq_of_outside_closed
    {lam x : ℝ} (hlam : 0 < lam)
    (hx0 : x ≤ -lam ∨ lam ≤ x)
    (hx1 : 1 - x ≤ -lam ∨ lam ≤ 1 - x) :
    mooExplicitZeta lam x = (Gaussian.distToUnitInterval x) ^ 2 := by
  rw [distToUnitInterval_sq_eq_left_plus_reflected_left]
  unfold mooExplicitZeta
  rw [mooOneSidedZetaPatch_eq_leftKink_of_outside_closed hlam hx0]
  rw [mooOneSidedZetaPatch_eq_leftKink_of_outside_closed hlam hx1]

/-- `mooExplicitZeta lam` agrees with `dist(·, [0, 1])²` outside the transition windows
`(-lam, lam)` and `(1 - lam, 1 + lam)`. -/
theorem mooExplicitZeta_eq_distToUnitInterval_sq_off_transitionWindows
    {lam x : ℝ} (hlam : 0 < lam)
    (hx :
      x ≤ -lam ∨
      (lam ≤ x ∧ x ≤ 1 - lam) ∨
      1 + lam ≤ x) :
    mooExplicitZeta lam x = (Gaussian.distToUnitInterval x) ^ 2 := by
  rcases hx with hx | hx | hx
  · apply mooExplicitZeta_eq_distToUnitInterval_sq_of_outside_closed hlam
    · exact Or.inl hx
    · right
      linarith
  · apply mooExplicitZeta_eq_distToUnitInterval_sq_of_outside_closed hlam
    · right
      exact hx.1
    · right
      linarith [hx.2]
  · apply mooExplicitZeta_eq_distToUnitInterval_sq_of_outside_closed hlam
    · right
      linarith
    · left
      linarith

end
end
end UniqueGames

namespace UniqueGames
section

/-- For every `lam > 0`, `mooExplicitZeta lam` is `C^3` with `|ζ'''| ≤ 40 / lam` everywhere. Proved
as `mooExplicitZetaC3Bound` in `UniqueGames.LongCodeMOO.Zeta.Gluing`; together with the uniform
`6 lam²` approximation proved here it gives `MooExplicitZetaSmoothApproximation`. -/
def MooExplicitZetaC3Bound : Prop :=
  ∀ lam : ℝ, 0 < lam →
    MooUniformThirdDerivBound (mooExplicitZeta lam) (40 / lam)

theorem mooExplicitZetaSmoothApproximation_of_c3Bound
    (hc3 : MooExplicitZetaC3Bound) :
    MooExplicitZetaSmoothApproximation := by
  intro lam hlam
  refine ⟨hc3 lam hlam, ?_⟩
  intro x
  simpa [abs_sub_comm] using
    abs_mooExplicitZeta_sub_distToUnitInterval_sq_le_six_lambda_sq (lam := lam) (x := x) hlam

lemma abs_scaled_mooSmoothPatchPolyDeriv3_lt_nineteen_div_lambda
    {lam x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ lam) :
    |(1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam)| < 19 / lam := by
  have hratio : |x / lam| ≤ 1 := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hlam.ne')).2 (by simpa [abs_of_pos hlam] using hx)
  have hpoly : |mooSmoothPatchPolyDeriv3 (x / lam)| < 19 :=
    mooSmoothPatchPolyDeriv3_abs_lt_nineteen hratio
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hlam)]
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (mul_lt_mul_of_pos_left hpoly (one_div_pos.mpr hlam))

lemma abs_scaled_mooSmoothPatchPolyDeriv3_le_forty_div_lambda
    {lam x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ lam) :
    |(1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam)| ≤ 40 / lam := by
  have hlt : |(1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam)| < 19 / lam :=
    abs_scaled_mooSmoothPatchPolyDeriv3_lt_nineteen_div_lambda hlam hx
  have hbound : 19 / lam ≤ 40 / lam := by
    field_simp [hlam.ne']
    norm_num
  exact le_trans (le_of_lt hlt) hbound

end
end UniqueGames
