import Gaussian.Anticoncentration.SmallBall.Basic
import Gaussian.Linear.CastSuccProj
import Slice.Harmonic.Polynomial.Decomp
open Finset

/-!
# Recursive coordinate-splitting reductions for Gaussian small-ball bounds

Split a multilinear polynomial along the last coordinate and reduce interval mass
to three simpler pieces:

1. a large-slope event for the last-coordinate slope polynomial;
2. a Gaussian tail event for the last coordinate itself;
3. an interval event for the base polynomial in one fewer variable, with enlarged width.

This is the structural recursion behind a coordinate-by-coordinate multivariate small-ball
argument.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

section

namespace SmallBall
open Boolean Slice

/-- The indicator of the large-slope event `L ≤ |x|`. -/
def slopeLargeIndicator (L : ℝ) : ℝ → ℝ := fun x => if L ≤ |x| then 1 else 0

/-- The indicator of the tail event `R < |x|`. -/
def tailIndicator (R : ℝ) : ℝ → ℝ := fun x => if R < |x| then 1 else 0

lemma slopeLargeIndicator_nonneg (L x : ℝ) : 0 ≤ slopeLargeIndicator L x := by
  by_cases h : L ≤ |x| <;> simp [slopeLargeIndicator, h]

lemma slopeLargeIndicator_le_one (L x : ℝ) : slopeLargeIndicator L x ≤ 1 := by
  by_cases h : L ≤ |x| <;> simp [slopeLargeIndicator, h]

lemma tailIndicator_nonneg (R x : ℝ) : 0 ≤ tailIndicator R x := by
  by_cases h : R < |x| <;> simp [tailIndicator, h]

lemma tailIndicator_le_one (R x : ℝ) : tailIndicator R x ≤ 1 := by
  by_cases h : R < |x| <;> simp [tailIndicator, h]

lemma measurable_slopeLargeIndicator (L : ℝ) : Measurable (slopeLargeIndicator L) :=
  measurable_const.piecewise (measurableSet_le measurable_const measurable_abs) measurable_const

lemma measurable_tailIndicator (R : ℝ) : Measurable (tailIndicator R) :=
  measurable_const.piecewise (measurableSet_lt measurable_const measurable_abs) measurable_const

lemma extendLast_proj_last {m : ℕ} (z : Fin (m + 1) → ℝ) :
    Slice.HarmonicDecomp.extendLast (fun i : Fin m => z (Fin.castSucc i)) (z (Fin.last m)) = z := by
  funext j
  by_cases hj : j = Fin.last m
  · subst hj
    simp [Slice.HarmonicDecomp.extendLast_last]
  · have hj_lt : j.val < m := Fin.lt_last_iff_ne_last.mpr hj
    have hcast : j = Fin.castSucc ⟨j.val, hj_lt⟩ := by
      apply Fin.ext
      simp
    rw [hcast]
    simpa using
      (Slice.HarmonicDecomp.extendLast_castSucc
        (x := fun i : Fin m => z (Fin.castSucc i))
        (t := z (Fin.last m))
        (i := ⟨j.val, hj_lt⟩))

lemma base_interval_of_interval_of_small_slope
    {m : ℕ} (q : MultilinearPoly (m + 1))
    (σ η L R : ℝ)
    (hR_nonneg : 0 ≤ R)
    {y : Fin m → ℝ} {t : ℝ}
    (hq : σ < q.eval (Slice.HarmonicDecomp.extendLast y t) ∧
        q.eval (Slice.HarmonicDecomp.extendLast y t) ≤ σ + η)
    (hslope : |(Slice.HarmonicDecomp.polySlope q).eval y| ≤ L)
    (ht : |t| ≤ R) :
    σ - R * L < (Slice.HarmonicDecomp.polyBase q).eval y ∧
      (Slice.HarmonicDecomp.polyBase q).eval y ≤ σ + η + R * L := by
  have hmulti : IsMultilinearFn q.eval := by
    intro i x t'
    simpa using Slice.MultilinearPoly.eval_update q x i t'
  have hdecomp :
      q.eval (Slice.HarmonicDecomp.extendLast y t) =
        (Slice.HarmonicDecomp.polyBase q).eval y + t * (Slice.HarmonicDecomp.polySlope q).eval y := by
    calc
      q.eval (Slice.HarmonicDecomp.extendLast y t)
          = Slice.HarmonicDecomp.base (fun z : Fin (m + 1) → ℝ => q.eval z) y
              + t * Slice.HarmonicDecomp.slope (fun z : Fin (m + 1) → ℝ => q.eval z) y := by
                simpa using Slice.HarmonicDecomp.extendLast_decomp
                  (F := fun z : Fin (m + 1) → ℝ => q.eval z) hmulti y t
      _ =
          (Slice.HarmonicDecomp.polyBase q).eval y
            + t * Slice.HarmonicDecomp.slope (fun z : Fin (m + 1) → ℝ => q.eval z) y := by
              rw [Slice.HarmonicDecomp.polyBase_eval_eq_base]
      _ = (Slice.HarmonicDecomp.polyBase q).eval y
            + t * (Slice.HarmonicDecomp.polySlope q).eval y := by
              rw [Slice.HarmonicDecomp.polySlope_eval_eq_slope]
  have hmul_abs : |t * (Slice.HarmonicDecomp.polySlope q).eval y| ≤ R * L := by
    calc
      |t * (Slice.HarmonicDecomp.polySlope q).eval y|
          = |t| * |(Slice.HarmonicDecomp.polySlope q).eval y| := by rw [abs_mul]
      _ ≤ R * L := mul_le_mul ht hslope (abs_nonneg _) hR_nonneg
  rcases hq with ⟨hlow, hupp⟩
  have hlow' : σ - R * L < (Slice.HarmonicDecomp.polyBase q).eval y := by
    rw [hdecomp] at hlow
    by_contra h
    have haux :
        (Slice.HarmonicDecomp.polyBase q).eval y + t * (Slice.HarmonicDecomp.polySlope q).eval y
          ≤ σ := by
      have hle1 : t * (Slice.HarmonicDecomp.polySlope q).eval y ≤
          |t * (Slice.HarmonicDecomp.polySlope q).eval y| := le_abs_self _
      linarith
    linarith
  have hupp' : (Slice.HarmonicDecomp.polyBase q).eval y ≤ σ + η + R * L := by
    rw [hdecomp] at hupp
    by_contra h
    have haux :
        σ + η <
          (Slice.HarmonicDecomp.polyBase q).eval y + t * (Slice.HarmonicDecomp.polySlope q).eval y := by
      have hle1 : -|t * (Slice.HarmonicDecomp.polySlope q).eval y| ≤
          t * (Slice.HarmonicDecomp.polySlope q).eval y := neg_abs_le _
      linarith
    linarith
  exact ⟨hlow', hupp'⟩

/-- Writing `q(y, t) = base(y) + t · slope(y)` along the last coordinate, the interval event
`σ < q ≤ σ + η` is covered by three events: `L ≤ |slope(y)|`, `R < |t|`, and the widened
interval event `σ - R L < base(y) ≤ σ + η + R L` for the base polynomial. -/
lemma interval_event_subset_slope_tail_base
    {m : ℕ} (q : MultilinearPoly (m + 1))
    (σ η L R : ℝ)
    (hR_nonneg : 0 ≤ R) :
    {z : Fin (m + 1) → ℝ | σ < q.eval z ∧ q.eval z ≤ σ + η}
      ⊆
    {z : Fin (m + 1) → ℝ |
        L ≤ |(Slice.HarmonicDecomp.polySlope q).eval (fun i : Fin m => z (Fin.castSucc i))|} ∪
      {z : Fin (m + 1) → ℝ | R < |z (Fin.last m)|} ∪
      {z : Fin (m + 1) → ℝ |
        σ - R * L < (Slice.HarmonicDecomp.polyBase q).eval (fun i : Fin m => z (Fin.castSucc i)) ∧
          (Slice.HarmonicDecomp.polyBase q).eval (fun i : Fin m => z (Fin.castSucc i)) ≤ σ + η + R * L} := by
  intro z hz
  by_cases hslope :
      L ≤ |(Slice.HarmonicDecomp.polySlope q).eval (fun i : Fin m => z (Fin.castSucc i))|
  · simp [hslope]
  · by_cases htail : R < |z (Fin.last m)|
    · simp [hslope, htail]
    · have hslope' :
          |(Slice.HarmonicDecomp.polySlope q).eval (fun i : Fin m => z (Fin.castSucc i))| ≤ L := by
        exact le_of_not_ge hslope
      have htail' : |z (Fin.last m)| ≤ R := by
        exact le_of_not_gt htail
      have hbase :=
        base_interval_of_interval_of_small_slope
          (q := q) (σ := σ) (η := η) (L := L) (R := R)
          hR_nonneg
          (y := fun i : Fin m => z (Fin.castSucc i))
          (t := z (Fin.last m))
          (by simpa [extendLast_proj_last] using hz)
          hslope' htail'
      simp [hslope, htail, hbase]

end SmallBall

end

end

end Gaussian
