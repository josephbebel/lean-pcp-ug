import Invariance.Mossel.Multilinear.Influence

/-!
# Influences of smoothed functions

This file proves the coefficient estimate used in Section 6.4 of Mossel, "Gaussian bounds for
noise correlation of functions", in the proof of the relaxed Majority Is Stablest bound
(Proposition 1.15). For `0 ≤ θ ≤ 1`, the influence of a coordinate on `T_θ Q` is
at most its degree-`≤ d` influence on `Q` plus `θ^(2d) Var(Q)`. Scalar and vector-valued versions
are given.
-/

namespace Invariance.Mossel

open scoped BigOperators

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ} (Q : MultilinearCoefficientModel n m)

/--
The part `∑_{|σ| > d, σ i ≠ 0} c_σ²` of the influence of coordinate `i` coming from monomials of
degree `> d`.
-/
def highDegreeInfluence (d : ℕ) (i : Fin n) : ℝ :=
  ∑ σ : MultiIndex n m,
    if d < Q.degree σ ∧ σ i ≠ 0 then Q.coeffSq σ else 0

theorem highDegreeInfluence_nonneg (d : ℕ) (i : Fin n) :
    0 ≤ Q.highDegreeInfluence d i := by
  unfold highDegreeInfluence
  exact Finset.sum_nonneg fun σ _hσ => by
    by_cases hterm : d < Q.degree σ ∧ σ i ≠ 0
    · simp [hterm, Q.coeffSq_nonneg σ]
    · simp [hterm]

theorem influence_eq_lowDegreeInfluence_add_highDegreeInfluence
    (d : ℕ) (i : Fin n) :
    Q.influence i =
      Q.lowDegreeInfluence d i + Q.highDegreeInfluence d i := by
  unfold influence lowDegreeInfluence highDegreeInfluence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  by_cases hle : Q.degree σ ≤ d
  · have hnot_high : ¬ d < Q.degree σ := not_lt.mpr hle
    by_cases hi : σ i ≠ 0
    · simp [hle, hnot_high, hi]
    · simp [hi]
  · have hhigh : d < Q.degree σ := Nat.lt_of_not_ge hle
    by_cases hi : σ i ≠ 0
    · simp [hle, hhigh, hi]
    · simp [hi]

theorem highDegreeInfluence_le_highDegreeVariance (d : ℕ) (i : Fin n) :
    Q.highDegreeInfluence d i ≤ Q.highDegreeVariance d := by
  unfold highDegreeInfluence highDegreeVariance
  exact Finset.sum_le_sum fun σ _hσ => by
    by_cases hterm : d < Q.degree σ ∧ σ i ≠ 0
    · simp [hterm]
    · by_cases hhigh : d < Q.degree σ
      · rw [ite_eq_right hterm, ite_eq_left hhigh]
        exact Q.coeffSq_nonneg σ
      · simp [hhigh]

theorem influence_le_lowDegreeInfluence_add_highDegreeVariance
    (d : ℕ) (i : Fin n) :
    Q.influence i ≤ Q.lowDegreeInfluence d i + Q.highDegreeVariance d := by
  calc
    Q.influence i =
        Q.lowDegreeInfluence d i + Q.highDegreeInfluence d i :=
      Q.influence_eq_lowDegreeInfluence_add_highDegreeInfluence d i
    _ ≤ Q.lowDegreeInfluence d i + Q.highDegreeVariance d :=
      add_le_add (le_refl (Q.lowDegreeInfluence d i))
        (Q.highDegreeInfluence_le_highDegreeVariance d i)

/--
For `0 ≤ θ ≤ 1`: `Inf_i(T_θ Q) ≤ Inf_i^{≤ d}(Q) + θ^(2d) Var(Q)`.
-/
theorem influence_noise_le_lowDegreeInfluence_add_pow_mul_variance
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) (i : Fin n) :
    (Q.noise θ).influence i
      ≤ Q.lowDegreeInfluence d i + θ ^ (2 * d) * Q.variance := by
  calc
    (Q.noise θ).influence i
        ≤ (Q.noise θ).lowDegreeInfluence d i +
            (Q.noise θ).highDegreeVariance d :=
      (Q.noise θ).influence_le_lowDegreeInfluence_add_highDegreeVariance d i
    _ ≤ Q.lowDegreeInfluence d i + θ ^ (2 * d) * Q.variance :=
      add_le_add
        (Q.lowDegreeInfluence_noise_le hθ0 hθ1 d i)
        (Q.highDegreeVariance_noise_le_pow_mul_variance hθ0 hθ1 d)

theorem influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hvar : Q.variance ≤ 1) (i : Fin n) :
    (Q.noise θ).influence i
      ≤ Q.lowDegreeInfluence d i + θ ^ (2 * d) := by
  have hbase :=
    Q.influence_noise_le_lowDegreeInfluence_add_pow_mul_variance
      hθ0 hθ1 d i
  have hpow_nonneg : 0 ≤ θ ^ (2 * d) := pow_nonneg hθ0 _
  have htail : θ ^ (2 * d) * Q.variance ≤ θ ^ (2 * d) := by
    calc
      θ ^ (2 * d) * Q.variance
          ≤ θ ^ (2 * d) * 1 :=
        mul_le_mul_of_nonneg_left hvar hpow_nonneg
      _ = θ ^ (2 * d) := by ring
  exact hbase.trans (add_le_add (le_refl (Q.lowDegreeInfluence d i)) htail)

end MultilinearCoefficientModel

namespace VectorMultilinearCoefficientModel

variable {n m k : ℕ} (Q : VectorMultilinearCoefficientModel n m k)

/--
The degree-`> d` part of the influence of coordinate `i`, summed over the `k` coordinates of `Q`.
-/
def highDegreeInfluence (d : ℕ) (i : Fin n) : ℝ :=
  ∑ j : Fin k, (Q.coord j).highDegreeInfluence d i

theorem highDegreeInfluence_nonneg (d : ℕ) (i : Fin n) :
    0 ≤ Q.highDegreeInfluence d i := by
  unfold highDegreeInfluence
  exact Finset.sum_nonneg fun j _hj =>
    (Q.coord j).highDegreeInfluence_nonneg d i

theorem influence_eq_lowDegreeInfluence_add_highDegreeInfluence
    (d : ℕ) (i : Fin n) :
    Q.influence i =
      Q.lowDegreeInfluence d i + Q.highDegreeInfluence d i := by
  unfold influence lowDegreeInfluence highDegreeInfluence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  exact (Q.coord j).influence_eq_lowDegreeInfluence_add_highDegreeInfluence d i

theorem highDegreeInfluence_le_highDegreeVariance (d : ℕ) (i : Fin n) :
    Q.highDegreeInfluence d i ≤ Q.highDegreeVariance d := by
  unfold highDegreeInfluence highDegreeVariance
  exact Finset.sum_le_sum fun j _hj =>
    (Q.coord j).highDegreeInfluence_le_highDegreeVariance d i

theorem influence_le_lowDegreeInfluence_add_highDegreeVariance
    (d : ℕ) (i : Fin n) :
    Q.influence i ≤ Q.lowDegreeInfluence d i + Q.highDegreeVariance d := by
  calc
    Q.influence i =
        Q.lowDegreeInfluence d i + Q.highDegreeInfluence d i :=
      Q.influence_eq_lowDegreeInfluence_add_highDegreeInfluence d i
    _ ≤ Q.lowDegreeInfluence d i + Q.highDegreeVariance d :=
      add_le_add (le_refl (Q.lowDegreeInfluence d i))
        (Q.highDegreeInfluence_le_highDegreeVariance d i)

/-- Vector version of `Inf_i(T_θ Q) ≤ Inf_i^{≤ d}(Q) + θ^(2d) Var(Q)`. -/
theorem influence_noise_le_lowDegreeInfluence_add_pow_mul_variance
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (d : ℕ) (i : Fin n) :
    (Q.noise θ).influence i
      ≤ Q.lowDegreeInfluence d i + θ ^ (2 * d) * Q.variance := by
  calc
    (Q.noise θ).influence i
        ≤ (Q.noise θ).lowDegreeInfluence d i +
            (Q.noise θ).highDegreeVariance d :=
      (Q.noise θ).influence_le_lowDegreeInfluence_add_highDegreeVariance d i
    _ ≤ Q.lowDegreeInfluence d i + θ ^ (2 * d) * Q.variance :=
      add_le_add
        (Q.lowDegreeInfluence_noise_le hθ0 hθ1 d i)
        (Q.highDegreeVariance_noise_le_pow_mul_variance hθ0 hθ1 d)

theorem influence_noise_le_lowDegreeInfluence_add_pow_of_variance_le_one
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hvar : Q.variance ≤ 1) (i : Fin n) :
    (Q.noise θ).influence i
      ≤ Q.lowDegreeInfluence d i + θ ^ (2 * d) := by
  have hbase :=
    Q.influence_noise_le_lowDegreeInfluence_add_pow_mul_variance
      hθ0 hθ1 d i
  have hpow_nonneg : 0 ≤ θ ^ (2 * d) := pow_nonneg hθ0 _
  have htail : θ ^ (2 * d) * Q.variance ≤ θ ^ (2 * d) := by
    calc
      θ ^ (2 * d) * Q.variance
          ≤ θ ^ (2 * d) * 1 :=
        mul_le_mul_of_nonneg_left hvar hpow_nonneg
      _ = θ ^ (2 * d) := by ring
  exact hbase.trans (add_le_add (le_refl (Q.lowDegreeInfluence d i)) htail)

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
