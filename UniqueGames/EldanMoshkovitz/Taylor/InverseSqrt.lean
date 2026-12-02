import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Polynomial.Module.Basic

/-!
# The inverse-square-root polynomial remainder

The Taylor step in Proposition 6.2.1 of Eldan–Moshkovitz must keep the codimension-two
singularity near `|ρ| = 1`.  No polynomial approximates `(1 - ρ²)⁻¹/²` there with uniformly
bounded error.  The global statement proved instead is

```text
|(1 - ρ²)⁻¹/² - p(ρ)| ≤ C_M |ρ|^(2M) (1 - ρ²)⁻¹/².
```

The proof uses the degree-`M` Taylor polynomial in `s = ρ²` near zero.  Away from zero, the
same polynomial is bounded by the sum of the absolute values of its coefficients, while the
singular factor is at least one, so no uniform estimate is claimed near the two collinear
endpoints `ρ = ±1`.
-/

namespace UniqueGames.EldanMoshkovitz

open Set BigOperators Filter
open scoped Topology

noncomputable section

/-- The global polynomial remainder for the codimension-two angular singularity: for each `M` there
are a polynomial `p` of degree at most `2M` and `C ≥ 0` with
`|(1 - ρ²)^{-1/2} - p(ρ)| ≤ C |ρ|^{2M} (1 - ρ²)^{-1/2}` for all `ρ² < 1`.  With `M = 2k + 2` this
gives the degree-`(4k + 4)` polynomial and the `|ρ|^{4k+4} / √(1-ρ²)` remainder used in
Proposition 6.2.1. -/
theorem exists_invSqrtOneSubSq_polynomial_remainder (M : ℕ) :
    ∃ p : Polynomial ℝ, ∃ C : ℝ, 0 ≤ C ∧ p.natDegree ≤ 2 * M ∧
      ∀ ρ : ℝ, ρ ^ 2 < 1 →
        |(Real.sqrt (1 - ρ ^ 2))⁻¹ - p.eval ρ| ≤
          C * |ρ| ^ (2 * M) * (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
  let g : ℝ → ℝ := fun s => (1 - s) ^ (-(1 / 2 : ℝ))
  let q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (M + 1),
      Polynomial.C (taylorCoeffWithin g i (Set.Iio 1) 0) * Polynomial.X ^ i
  have hqeval (s : ℝ) :
      q.eval s = taylorWithinEval g M (Set.Iio 1) 0 s := by
    dsimp [q]
    simp only [taylorWithinEval, taylorWithin]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_sum, PolynomialModule.comp_eval,
      Polynomial.eval_sub, PolynomialModule.eval_single, sub_zero]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [smul_eq_mul]
    ring
  have hqdeg : q.natDegree ≤ M := by
    dsimp [q]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hiM : i ≤ M := by
      have : i < M + 1 := Finset.mem_range.1 hi
      omega
    calc
      (Polynomial.C (taylorCoeffWithin g i (Set.Iio 1) 0) *
          Polynomial.X ^ i).natDegree ≤
          (Polynomial.C (taylorCoeffWithin g i (Set.Iio 1) 0)).natDegree +
            (Polynomial.X ^ i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + i := by
        gcongr <;> simp
      _ ≤ M := by simpa using hiM
  have hbase : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun s : ℝ => 1 - s) :=
    contDiff_const.sub contDiff_id
  have hg : ContDiffOn ℝ (⊤ : WithTop ℕ∞) g (Set.Iio 1) := by
    dsimp [g]
    apply hbase.contDiffOn.rpow_const_of_ne
    intro s hs
    exact ne_of_gt (sub_pos.mpr hs)
  have hlo :
      (fun s : ℝ => g s - taylorWithinEval g M (Set.Iio 1) 0 s)
        =o[nhdsWithin 0 (Set.Iio 1)] (fun s : ℝ => s ^ M) := by
    simpa [sub_zero] using
      (taylor_isLittleO (f := g) (x₀ := 0) (n := M)
        (s := Set.Iio 1) (convex_Iio (𝕜 := ℝ) 1) (by norm_num)
        (hg.of_le le_top))
  have hevent :
      ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Iio 1),
        ‖g s - taylorWithinEval g M (Set.Iio 1) 0 s‖ ≤ ‖s ^ M‖ := by
    simpa using hlo.def (by norm_num : (0 : ℝ) < 1)
  have hmem :
      {s : ℝ |
        ‖g s - taylorWithinEval g M (Set.Iio 1) 0 s‖ ≤ ‖s ^ M‖} ∈
        nhdsWithin 0 (Set.Iio 1) := hevent
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηδ : η < δ := by
    dsimp [η]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let B : ℝ := ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hqbound {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      |q.eval s| ≤ B := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * s ^ i| ≤
          ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i * s ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_pow, abs_of_nonneg hs0]
        calc
          |q.coeff i| * s ^ i ≤ |q.coeff i| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs1) (abs_nonneg _)
          _ = |q.coeff i| := mul_one _
      _ = B := by rfl
  let C : ℝ := max 1 ((1 + B) / η ^ M)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hqremainder (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
      |(Real.sqrt (1 - s))⁻¹ - q.eval s| ≤
        C * s ^ M * (Real.sqrt (1 - s))⁻¹ := by
    have hsle : s ≤ 1 := hs1.le
    have hsqrtpos : 0 < Real.sqrt (1 - s) :=
      Real.sqrt_pos.2 (sub_pos.mpr hs1)
    have hsqrtle : Real.sqrt (1 - s) ≤ 1 := by
      have hsqrt_sq := Real.sq_sqrt (sub_nonneg.mpr hsle)
      nlinarith [Real.sqrt_nonneg (1 - s)]
    have hinv : 1 ≤ (Real.sqrt (1 - s))⁻¹ :=
      (one_le_inv₀ hsqrtpos).2 hsqrtle
    have hg_eq : g s = (Real.sqrt (1 - s))⁻¹ := by
      dsimp [g]
      rw [Real.rpow_neg (sub_nonneg.mpr hsle)]
      rw [← Real.sqrt_eq_rpow]
    by_cases hsmall : s ≤ η
    · have hsball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        simpa [abs_of_nonneg hs0] using lt_of_le_of_lt hsmall hηδ
      have hsset : s ∈ Set.Iio (1 : ℝ) := hs1
      have hlocal := hδsub ⟨hsball, hsset⟩
      change ‖g s - taylorWithinEval g M (Set.Iio 1) 0 s‖ ≤ ‖s ^ M‖ at hlocal
      have hlocal' :
          |(Real.sqrt (1 - s))⁻¹ - q.eval s| ≤ s ^ M := by
        rw [← hg_eq, hqeval]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
          abs_of_nonneg hs0] at hlocal
        exact hlocal
      have hfactor :
          s ^ M ≤ C * s ^ M * (Real.sqrt (1 - s))⁻¹ := by
        have hC1 : 1 ≤ C := le_max_left _ _
        calc
          s ^ M = 1 * s ^ M * 1 := by ring
          _ ≤ C * s ^ M * (Real.sqrt (1 - s))⁻¹ := by
            gcongr
      exact hlocal'.trans hfactor
    · have hηs : η ≤ s := le_of_not_ge hsmall
      have hsM : η ^ M ≤ s ^ M :=
        pow_le_pow_left₀ hη.le hηs M
      have hrough :
          |(Real.sqrt (1 - s))⁻¹ - q.eval s| ≤
            (1 + B) * (Real.sqrt (1 - s))⁻¹ := by
        calc
          |(Real.sqrt (1 - s))⁻¹ - q.eval s| ≤
              |(Real.sqrt (1 - s))⁻¹| + |q.eval s| := abs_sub _ _
          _ ≤ (Real.sqrt (1 - s))⁻¹ + B := by
            rw [abs_of_pos (inv_pos.mpr hsqrtpos)]
            gcongr
            exact hqbound hs0 hsle
          _ ≤ (1 + B) * (Real.sqrt (1 - s))⁻¹ := by
            nlinarith [mul_le_mul_of_nonneg_left hinv hB]
      have hηpow : 0 < η ^ M := pow_pos hη M
      have hratio :
          (1 + B) * (Real.sqrt (1 - s))⁻¹ ≤
            ((1 + B) / η ^ M) * s ^ M *
              (Real.sqrt (1 - s))⁻¹ := by
        have hscale : 1 + B ≤ ((1 + B) / η ^ M) * s ^ M := by
          calc
            1 + B = ((1 + B) / η ^ M) * η ^ M := by field_simp
            _ ≤ ((1 + B) / η ^ M) * s ^ M := by
              gcongr
        exact mul_le_mul_of_nonneg_right hscale
          (inv_nonneg.mpr hsqrtpos.le)
      have hmax :
          ((1 + B) / η ^ M) * s ^ M *
              (Real.sqrt (1 - s))⁻¹ ≤
            C * s ^ M * (Real.sqrt (1 - s))⁻¹ := by
        have hcoeff : (1 + B) / η ^ M ≤ C := le_max_right _ _
        gcongr
      exact hrough.trans (hratio.trans hmax)
  let p : Polynomial ℝ := q.comp (Polynomial.X ^ 2)
  have hpdeg : p.natDegree ≤ 2 * M := by
    dsimp [p]
    calc
      (q.comp (Polynomial.X ^ 2)).natDegree ≤
          q.natDegree * (Polynomial.X ^ 2).natDegree :=
        Polynomial.natDegree_comp_le
      _ ≤ M * 2 := by
        gcongr
        simp
      _ = 2 * M := by omega
  refine ⟨p, C, hC, hpdeg, ?_⟩
  intro ρ hρ
  have h := hqremainder (ρ ^ 2) (sq_nonneg ρ) hρ
  rw [show p.eval ρ = q.eval (ρ ^ 2) by
    simp [p, Polynomial.eval_comp]]
  convert h using 1
  rw [← sq_abs ρ, ← pow_mul]

/-- The inverse-square-root remainder on the closed interval `ρ² ≤ 1`, with `max (1 - ρ²) 0` in
the square root and the bound `C |ρ|^{2M} ((1 - ρ²)^{-1/2} + 1)`.  The added `+ 1` costs nothing
in the source estimate and covers the endpoints `ρ = ±1`, where Lean's inverse of zero is zero. -/
theorem exists_invSqrtMaxOneSubSq_polynomial_remainder (M : ℕ) :
    ∃ p : Polynomial ℝ, ∃ C : ℝ, 0 ≤ C ∧ p.natDegree ≤ 2 * M ∧
      ∀ ρ : ℝ, ρ ^ 2 ≤ 1 →
        |(Real.sqrt (max (1 - ρ ^ 2) 0))⁻¹ - p.eval ρ| ≤
          C * |ρ| ^ (2 * M) *
            ((Real.sqrt (max (1 - ρ ^ 2) 0))⁻¹ + 1) := by
  obtain ⟨p, C, hC, hpdeg, hrem⟩ :=
    exists_invSqrtOneSubSq_polynomial_remainder M
  let D : ℝ := C + |p.eval 1| + |p.eval (-1)|
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨p, D, hD, hpdeg, ?_⟩
  intro ρ hρ
  by_cases hlt : ρ ^ 2 < 1
  · have hmax : max (1 - ρ ^ 2) 0 = 1 - ρ ^ 2 :=
      max_eq_left (sub_nonneg.mpr hρ)
    rw [hmax]
    have hbase := hrem ρ hlt
    have hCD : C ≤ D := by
      dsimp [D]
      linarith [abs_nonneg (p.eval 1), abs_nonneg (p.eval (-1))]
    have hinv : 0 ≤ (Real.sqrt (1 - ρ ^ 2))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc
      |(Real.sqrt (1 - ρ ^ 2))⁻¹ - p.eval ρ| ≤
          C * |ρ| ^ (2 * M) * (Real.sqrt (1 - ρ ^ 2))⁻¹ := hbase
      _ ≤ D * |ρ| ^ (2 * M) *
          ((Real.sqrt (1 - ρ ^ 2))⁻¹ + 1) := by
        gcongr
        linarith
  · have heq : ρ ^ 2 = 1 := le_antisymm hρ (le_of_not_gt hlt)
    by_cases hpos : 0 ≤ ρ
    · have hρone : ρ = 1 := by nlinarith
      subst ρ
      dsimp [D]
      norm_num
      linarith [abs_nonneg (p.eval (-1))]
    · have hρneg : ρ = -1 := by
        have hρle : ρ ≤ 0 := le_of_not_ge hpos
        nlinarith
      subst ρ
      dsimp [D]
      norm_num
      linarith [abs_nonneg (p.eval 1)]

end

end UniqueGames.EldanMoshkovitz
