import Gaussian.Measure.NormMean

/-!
# The Khot–O'Donnell SDP gap on Gaussian space: the completeness half

Reference: Khot–O'Donnell, *SDP gaps and UGC-hardness for Max-Cut-Gain*, §5, the Gaussian SDP gap
theorem for the Davie–Reeds operator `R_{1-ε}`.

This file proves the completeness bound of that theorem: there is a universal `C` with

  `sup_{f : (ℝᵈ, γ) → B_d} ⟨f, R_{1-ε} f⟩ ≥ ε − C/d`

for every `d ≥ 1`, where `B_d` is the unit ball of `ℝᵈ`.  The witness is the paper's
`f(z) = z/‖z‖₂` (`vecNormalize`), and the constant comes out as `C = 2`.

## Why this needs no vector-valued `L²` theory

The paper takes `f` into `ℝᵈ`, but every quantity in the argument is a *finite sum of
ordinary real integrals*, so working componentwise removes the need for Bochner integrals, for
`Lp` quotients, and for a Hermite basis.  `vecCoeff f i j = E[zᵢ · f(z)ⱼ]` and
`vecIp f g = E[∑ⱼ f(z)ⱼ g(z)ⱼ]` are the whole apparatus.

Two further simplifications shorten the paper's argument.

* The paper checks that `f̂(i)ⱼ = 0` for `i ≠ j` (by oddness of the density), which would need the
  measure-preserving reflection in coordinate `i`.  But `⟨f, P₁f⟩ = ∑ᵢ∑ⱼ f̂(i)ⱼ²` and we want a
  *lower* bound, so the off-diagonal terms, being squares, can be dropped.
* The paper then argues that all `‖f̂(i)‖` are equal "by symmetry", which would need the
  measure-preserving coordinate permutations.  Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) gives
  `∑ᵢ f̂(i)ᵢ² ≥ (∑ᵢ f̂(i)ᵢ)²/d` directly, with no symmetry input.

What survives is exactly the one quantitative fact the paper quotes without proof,
`E‖z‖₂ ≥ √d − C/√d`, which is `sqrt_sub_le_integral_sqrtSqSum` (with `C = 1`).

## The chain

`∑ᵢ f̂(i)ᵢ = E[∑ᵢ zᵢ·zᵢ/‖z‖] = E‖z‖ ≥ √d − 1/√d`, so by Cauchy–Schwarz
`⟨f, P₁f⟩ ≥ ∑ᵢ f̂(i)ᵢ² ≥ (√d − 1/√d)²/d = 1 − 2/d + 1/d²`; and `‖f‖² ≤ 1` pointwise, so
`⟨f, R_{1−ε}f⟩ = ⟨f, P₁f⟩ − (1−ε)‖f‖² ≥ ε − 2/d + 1/d²`.

Every step is an identity or a dropped nonnegative term; nothing is lost beyond the `1/d²`.
-/

namespace UniqueGames.KhotODonnell
open Gaussian

open MeasureTheory

open scoped BigOperators

noncomputable section

variable {d : ℕ}

/-! ## The componentwise level-1 calculus for `ℝᵈ`-valued functions -/

/-- The level-1 coefficient of an `ℝᵈ`-valued function, componentwise: `f̂(i)ⱼ = E[zᵢ · f(z)ⱼ]`. -/
def vecCoeff (f : (Fin d → ℝ) → (Fin d → ℝ)) (i j : Fin d) : ℝ :=
  ∫ z, z i * f z j ∂(Gaussian.gaussianPi d)

/-- The averaged pointwise Euclidean inner product of two `ℝᵈ`-valued functions. -/
def vecIp (f g : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  ∫ z, ∑ j, f z j * g z j ∂(Gaussian.gaussianPi d)

/-- The level-1 projection `P₁f(z) = ∑ᵢ f̂(i)·zᵢ`. -/
def vecP1 (f : (Fin d → ℝ) → (Fin d → ℝ)) : (Fin d → ℝ) → (Fin d → ℝ) :=
  fun z j => ∑ i, vecCoeff f i j * z i

/-- The Davie–Reeds quadratic form `⟨f, R_{1-ε} f⟩ = ⟨f, P₁f⟩ − (1−ε)‖f‖²` for `ℝᵈ`-valued `f`. -/
def vecGain (eps : ℝ) (f : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  vecIp f (vecP1 f) - (1 - eps) * vecIp f f

/-- A `[-1,1]`-valued component times a coordinate is integrable. -/
lemma integrable_coord_mul_vec {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hmeas : ∀ j, Measurable fun z : Fin d → ℝ => f z j) (hbdd : ∀ z j, |f z j| ≤ 1)
    (i j : Fin d) :
    Integrable (fun z : Fin d → ℝ => z i * f z j) (Gaussian.gaussianPi d) := by
  have hdom : Integrable (fun z : Fin d → ℝ => |z i|) (Gaussian.gaussianPi d) := by
    simpa using integrable_coord_abs_pow_gaussianPi i 1
  refine hdom.mono' ((measurable_pi_apply i).mul (hmeas j)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hbdd z j)

/-- The level-1 Parseval identity `⟨f, P₁f⟩ = ∑ᵢ ∑ⱼ f̂(i)ⱼ²`, the vector-valued form of the paper's
identity `⟨f, P₁ f⟩ = ∑ᵢ ‖f̂(i)‖²` (§5). Only linearity of the integral and finiteness of the sums
are used. -/
theorem vecIp_vecP1_self {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hmeas : ∀ j, Measurable fun z : Fin d → ℝ => f z j) (hbdd : ∀ z j, |f z j| ≤ 1) :
    vecIp f (vecP1 f) = ∑ i, ∑ j, vecCoeff f i j ^ 2 := by
  have hpt : ∀ z : Fin d → ℝ, ∑ j, f z j * vecP1 f z j
      = ∑ j, ∑ i, vecCoeff f i j * (z i * f z j) := by
    intro z
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [vecP1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [vecIp, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun i _ => (integrable_coord_mul_vec hmeas hbdd i j).const_mul _]
  have hrow : ∀ j : Fin d, ∫ z : Fin d → ℝ, ∑ i, vecCoeff f i j * (z i * f z j)
      ∂(Gaussian.gaussianPi d) = ∑ i, vecCoeff f i j ^ 2 := by
    intro j
    rw [integral_finsetSum _ fun i _ => (integrable_coord_mul_vec hmeas hbdd i j).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, ← vecCoeff, sq]
  rw [Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_comm]

/-- Dropping the off-diagonal squares: `⟨f, P₁f⟩ ≥ ∑ᵢ f̂(i)ᵢ²`.

This is what replaces the paper's "`f̂(i)ⱼ = 0` for `j ≠ i`, since the density of `yⱼ` is even",
and it needs no reflection argument because the statement being proved is a lower bound. -/
lemma diag_le_vecIp_vecP1_self {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hmeas : ∀ j, Measurable fun z : Fin d → ℝ => f z j) (hbdd : ∀ z j, |f z j| ≤ 1) :
    ∑ i, vecCoeff f i i ^ 2 ≤ vecIp f (vecP1 f) := by
  rw [vecIp_vecP1_self hmeas hbdd]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum (f := fun j => vecCoeff f i j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-! ## The extremal function `z ↦ z/‖z‖₂` -/

/-- `f(z) = z/‖z‖₂`, the witness of the completeness bound.  At `z = 0` this is `0` (Lean's
`0/0`), which is in the unit ball, so no case split is needed anywhere below. -/
def vecNormalize (d : ℕ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun j => z j / Real.sqrt (∑ k, (z k) ^ 2)

lemma measurable_vecNormalize (d : ℕ) (j : Fin d) :
    Measurable fun z : Fin d → ℝ => vecNormalize d z j :=
  (measurable_pi_apply j).div (measurable_sqrtSqSum d)

lemma abs_coord_le_sqrtSqSum (z : Fin d → ℝ) (j : Fin d) :
    |z j| ≤ Real.sqrt (∑ k, (z k) ^ 2) := by
  have hle : (z j) ^ 2 ≤ ∑ k, (z k) ^ 2 :=
    Finset.single_le_sum (f := fun k => (z k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  calc |z j| = Real.sqrt ((z j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ k, (z k) ^ 2) := Real.sqrt_le_sqrt hle

lemma abs_vecNormalize_le_one (d : ℕ) (z : Fin d → ℝ) (j : Fin d) :
    |vecNormalize d z j| ≤ 1 := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ k, (z k) ^ 2)) with h | h
  · rw [vecNormalize, ← h, div_zero, abs_zero]
    norm_num
  · rw [vecNormalize, abs_div, abs_of_pos h, div_le_one h]
    exact abs_coord_le_sqrtSqSum z j

/-- `∑ᵢ zᵢ · f(z)ᵢ = ‖z‖₂` pointwise — at `z = 0` both sides are `0`. -/
lemma sum_coord_mul_vecNormalize (d : ℕ) (z : Fin d → ℝ) :
    ∑ i, z i * vecNormalize d z i = Real.sqrt (∑ k, (z k) ^ 2) := by
  have hs : (0 : ℝ) ≤ ∑ k, (z k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ k, (z k) ^ 2)) with h | h
  · rw [← h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [vecNormalize, ← h, div_zero, mul_zero]
  · have hsq : Real.sqrt (∑ k, (z k) ^ 2) ^ 2 = ∑ k, (z k) ^ 2 := Real.sq_sqrt hs
    have hpt : ∀ i : Fin d, z i * vecNormalize d z i
        = (z i) ^ 2 / Real.sqrt (∑ k, (z k) ^ 2) := by
      intro i
      rw [vecNormalize]
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_div]
    rw [eq_comm, eq_div_iff (ne_of_gt h), ← sq, hsq]

/-- `‖f(z)‖₂² ≤ 1` pointwise. -/
lemma sum_sq_vecNormalize_le_one (d : ℕ) (z : Fin d → ℝ) :
    ∑ j, vecNormalize d z j ^ 2 ≤ 1 := by
  have hs : (0 : ℝ) ≤ ∑ k, (z k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ k, (z k) ^ 2)) with h | h
  · have : ∀ j : Fin d, vecNormalize d z j ^ 2 = 0 := by
      intro j; rw [vecNormalize, ← h, div_zero]; ring
    rw [Finset.sum_congr rfl fun j _ => this j]
    simp
  · have hspos : (0 : ℝ) < ∑ k, (z k) ^ 2 := Real.sqrt_pos.mp h
    have hpt : ∀ j : Fin d, vecNormalize d z j ^ 2
        = (z j) ^ 2 / (∑ k, (z k) ^ 2) := by
      intro j
      rw [vecNormalize, div_pow, Real.sq_sqrt hs]
    rw [Finset.sum_congr rfl fun j _ => hpt j, ← Finset.sum_div,
      div_self (ne_of_gt hspos)]

/-- `∑ᵢ f̂(i)ᵢ = E‖z‖₂` for `f(z) = z/‖z‖₂`. -/
theorem sum_diag_vecCoeff_vecNormalize (d : ℕ) :
    ∑ i, vecCoeff (vecNormalize d) i i
      = ∫ z : Fin d → ℝ, Real.sqrt (∑ k, (z k) ^ 2) ∂(Gaussian.gaussianPi d) := by
  have hswap : ∫ z : Fin d → ℝ, ∑ i, z i * vecNormalize d z i ∂(Gaussian.gaussianPi d)
      = ∑ i, vecCoeff (vecNormalize d) i i :=
    integral_finsetSum _ fun i _ =>
      integrable_coord_mul_vec (measurable_vecNormalize d) (abs_vecNormalize_le_one d) i i
  rw [← hswap]
  exact integral_congr_ae (Filter.Eventually.of_forall (sum_coord_mul_vecNormalize d))

/-- `‖f‖² ≤ 1` for `f(z) = z/‖z‖₂`. -/
theorem vecIp_vecNormalize_self_le_one (d : ℕ) :
    vecIp (vecNormalize d) (vecNormalize d) ≤ 1 := by
  have hpt : ∀ z : Fin d → ℝ, ∑ j, vecNormalize d z j * vecNormalize d z j
      = ∑ j, vecNormalize d z j ^ 2 := fun z => Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [vecIp, integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint : Integrable (fun z : Fin d → ℝ => ∑ j, vecNormalize d z j ^ 2)
      (Gaussian.gaussianPi d) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Finset.measurable_sum _ fun j _ =>
        (measurable_vecNormalize d j).pow_const 2).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sum_sq_vecNormalize_le_one d z
  calc ∫ z : Fin d → ℝ, ∑ j, vecNormalize d z j ^ 2 ∂(Gaussian.gaussianPi d)
      ≤ ∫ _z : Fin d → ℝ, (1 : ℝ) ∂(Gaussian.gaussianPi d) :=
        integral_mono hint (integrable_const 1) (sum_sq_vecNormalize_le_one d)
    _ = 1 := by simp

/-! ## The completeness bound -/

/-- The completeness bound of the Gaussian SDP gap theorem, for the explicit witness.

`⟨f, R_{1-ε} f⟩ ≥ ε − 2/d` for `f(z) = z/‖z‖₂` and `ε ≤ 1`.  In fact `≥ ε − 2/d + 1/d²`; the
`1/d²` is discarded to match the paper's form. -/
theorem le_vecGain_vecNormalize {d : ℕ} (hd : 0 < d) {eps : ℝ} (heps : eps ≤ 1) :
    eps - 2 / (d : ℝ) ≤ vecGain eps (vecNormalize d) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrtd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hdsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (le_of_lt hdR)
  have hone : Real.sqrt d * (1 / Real.sqrt d) = 1 := by field_simp
  -- `∑ᵢ f̂(i)ᵢ = E‖z‖₂ ≥ √d − 1/√d`
  set m : ℝ := ∑ i, vecCoeff (vecNormalize d) i i with hmdef
  have hmge : Real.sqrt d - 1 / Real.sqrt d ≤ m := by
    rw [hmdef, sum_diag_vecCoeff_vecNormalize d]
    exact sqrt_sub_le_integral_sqrtSqSum d
  have hpos : 0 ≤ Real.sqrt d - 1 / Real.sqrt d := by
    rw [sub_nonneg, div_le_iff₀ hsqrtd, ← sq, hdsq]
    exact_mod_cast hd
  have hinv : (1 / Real.sqrt d) ^ 2 = 1 / (d : ℝ) := by rw [div_pow, one_pow, hdsq]
  have hexp : (Real.sqrt d - 1 / Real.sqrt d) ^ 2 = (d : ℝ) - 2 + 1 / (d : ℝ) := by
    have hring : (Real.sqrt d - 1 / Real.sqrt d) ^ 2
        = Real.sqrt d ^ 2 - 2 * (Real.sqrt d * (1 / Real.sqrt d))
          + (1 / Real.sqrt d) ^ 2 := by ring
    rw [hring, hdsq, hone, hinv]
    ring
  have hmsq : (d : ℝ) - 2 + 1 / (d : ℝ) ≤ m ^ 2 := by
    rw [← hexp]
    nlinarith [hmge, hpos]
  -- Cauchy–Schwarz on the diagonal coefficients
  have hcs : m ^ 2 ≤ (d : ℝ) * ∑ i, vecCoeff (vecNormalize d) i i ^ 2 := by
    rw [hmdef]
    simpa using sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin d))) (f := fun i => vecCoeff (vecNormalize d) i i)
  have hdiag : 1 - 2 / (d : ℝ) ≤ ∑ i, vecCoeff (vecNormalize d) i i ^ 2 := by
    have h1 : (d : ℝ) - 2 + 1 / (d : ℝ) ≤ (d : ℝ) * ∑ i, vecCoeff (vecNormalize d) i i ^ 2 :=
      le_trans hmsq hcs
    have h2 : (d : ℝ) * (1 - 2 / (d : ℝ)) = (d : ℝ) - 2 := by field_simp
    have hd1 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hdR
    rw [h2]
    linarith
  have hP1 : 1 - 2 / (d : ℝ) ≤ vecIp (vecNormalize d) (vecP1 (vecNormalize d)) :=
    le_trans hdiag (diag_le_vecIp_vecP1_self (measurable_vecNormalize d) (abs_vecNormalize_le_one d))
  have hnorm := vecIp_vecNormalize_self_le_one d
  have hipnn : 0 ≤ vecIp (vecNormalize d) (vecNormalize d) := by
    have hpt : ∀ z : Fin d → ℝ, (0 : ℝ) ≤ ∑ j, vecNormalize d z j * vecNormalize d z j :=
      fun z => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    exact integral_nonneg hpt
  rw [vecGain]
  nlinarith [hP1, hnorm, hipnn, heps]

/-- The completeness bound of the Gaussian SDP gap theorem of Khot–O'Donnell (§5).  There is a
universal constant `C` — here `2` — such that for every `d ≥ 1` and every `ε ≤ 1`, some
`f : (ℝᵈ, γ) → B_d` has `⟨f, R_{1-ε} f⟩ ≥ ε − C/d`.

Together with `exists_gaussianGain_le` this is the whole Gaussian SDP gap theorem. -/
theorem exists_le_vecGain :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ eps : ℝ, eps ≤ 1 →
      ∃ f : (Fin d → ℝ) → (Fin d → ℝ),
        (∀ z, ∑ j, f z j ^ 2 ≤ 1) ∧ eps - C / (d : ℝ) ≤ vecGain eps f :=
  ⟨2, by norm_num, fun d hd eps heps =>
    ⟨vecNormalize d, sum_sq_vecNormalize_le_one d, le_vecGain_vecNormalize hd heps⟩⟩

end

end UniqueGames.KhotODonnell
