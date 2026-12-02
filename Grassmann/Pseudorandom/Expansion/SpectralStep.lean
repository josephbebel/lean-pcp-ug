import Grassmann.Pseudorandom.Fourier.Parseval
import Grassmann.Pseudorandom.Expansion.Theorem213

/-!
# The expansion estimate of Section 2.4

This file formalizes the spectral step of Section 2.4 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): if every Fourier level up to `r` of
a `0/1`-valued `F` has squared mass at most `ζ E[F]`, then the inside mass of the `H` walk is at
most `(r + 1) ζ + 2^{-(r+1)}`, so its expansion is at least `1 - ((r + 1) ζ + 2^{-(r+1)})`
(`hGraphExpansion_ge_of_lowLevel_fourierMass_le`). Combined with the bound on Fourier-level mass
derived from four-correlation bounds of the form of Theorem 2.15 at the zoom levels, this gives
expansion at least `1 - ζ` under explicit conditions on `r` and `ε`. The final result,
`exists_cutoff_epsilonBudget_for_hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds`,
states the parameter choice: for every `ζ > 0` there are a cutoff `r` and a threshold
`εBudget > 0` that work for all `ε ≤ εBudget`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v

/-- The inside mass of `F` in the `H` walk: `E[F · H F] / E[F]`, the probability that one step of
the walk from a uniform point of a `0/1`-valued `F` stays in `F`. -/
def hGraphInsideMass {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (F : HVertex ι V → ℝ) : ℝ :=
  Probability.avg (fun x : HVertex ι V => F x * HOperator F x) / Probability.avg F

/-- The expansion `1 - hGraphInsideMass F` of a `0/1`-valued `F` in the `H` walk. -/
def hGraphExpansion {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [AddCommGroup V] [Module F2 V]
    (F : HVertex ι V → ℝ) : ℝ :=
  1 - hGraphInsideMass F

/-- The coefficient `(r + 1) · 2^(7 r³ + 3)` of the analytic term in the Section 2.4 expansion
error. -/
def expansionAnalyticCoeff (r : ℕ) : ℝ :=
  (r + 1 : ℝ) * (2 : ℝ) ^ (7 * r ^ 3 + 3)

/-- The spectral tail term `2^{-(r+1)}` of the Section 2.4 expansion error. -/
def expansionSpectralTail (r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (r + 1))⁻¹

/-- The Section 2.4 expansion error `expansionAnalyticCoeff r · ε^{1/4} + 2^{-(r+1)}`, written with
`√(√ε)`. -/
def expansionRootError (r : ℕ) (ε : ℝ) : ℝ :=
  expansionAnalyticCoeff r * Real.sqrt (Real.sqrt ε) + expansionSpectralTail r

/-- The Section 2.4 expansion error with `ε^{1/4}` replaced by a parameter `α`:
`expansionAnalyticCoeff r · α + 2^{-(r+1)}`. -/
def expansionAlphaError (r : ℕ) (α : ℝ) : ℝ :=
  expansionAnalyticCoeff r * α + expansionSpectralTail r

/-- The analytic coefficient is nonnegative. -/
theorem expansionAnalyticCoeff_nonneg (r : ℕ) : 0 ≤ expansionAnalyticCoeff r := by
  dsimp [expansionAnalyticCoeff]
  exact mul_nonneg (by positivity)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (7 * r ^ 3 + 3))

/-- The analytic coefficient is positive, so it can be used as a denominator. -/
theorem expansionAnalyticCoeff_pos (r : ℕ) : 0 < expansionAnalyticCoeff r := by
  dsimp [expansionAnalyticCoeff]
  positivity

/-- The spectral tail term is nonnegative. -/
theorem expansionSpectralTail_nonneg (r : ℕ) : 0 ≤ expansionSpectralTail r := by
  dsimp [expansionSpectralTail]
  exact inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r + 1))

/--
For every `ζ > 0` there is a cutoff `r` with `2^{-(r+1)} ≤ ζ / 2`.
-/
theorem exists_expansionSpectralTail_le_half {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r : ℕ, expansionSpectralTail r ≤ ζ / 2 := by
  have hhalf_pos : 0 < ζ / 2 := by positivity
  rcases Real.exists_nat_pos_inv_lt hhalf_pos with ⟨n, hnpos, hnlt⟩
  refine ⟨n, ?_⟩
  have hn_pos_real : 0 < (n : ℝ) := by
    exact_mod_cast hnpos
  have hpow_pos : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast
      (Nat.le_of_lt
        ((Nat.lt_succ_self n).trans ((n + 1).lt_two_pow_self)))
  have hinv_le : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ (n : ℝ)⁻¹ :=
    (inv_le_inv₀ hpow_pos hn_pos_real).2 hn_le_pow
  exact hinv_le.trans hnlt.le

/--
For every `ζ > 0` there is a cutoff `r` with `2^{-(r+1)} ≤ ζ / 2`; for it the threshold
`(ζ / (2 · expansionAnalyticCoeff r))^4` is positive.
-/
theorem exists_pos_expansionEpsilonBudget_and_spectralTail_le_half {ζ : ℝ}
    (hζ : 0 < ζ) :
    ∃ r : ℕ,
      0 < (ζ / (2 * expansionAnalyticCoeff r)) ^ 4 ∧
        expansionSpectralTail r ≤ ζ / 2 := by
  rcases exists_expansionSpectralTail_le_half hζ with ⟨r, htail⟩
  refine ⟨r, ?_, htail⟩
  have hden_pos : 0 < 2 * expansionAnalyticCoeff r :=
    mul_pos (by norm_num : (0 : ℝ) < 2) (expansionAnalyticCoeff_pos r)
  exact pow_pos (div_pos hζ hden_pos) 4

/--
Fourth-root smallness in the exact form used by the Section 2.4 parameter
choice: `ε ≤ α^4` implies `sqrt (sqrt ε) ≤ α`.
-/
theorem sqrt_sqrt_le_of_nonneg_le_pow_four {ε α : ℝ}
    (hε : 0 ≤ ε) (hα : 0 ≤ α) (hεα : ε ≤ α ^ 4) :
    Real.sqrt (Real.sqrt ε) ≤ α := by
  have hα_sq_nonneg : 0 ≤ α ^ 2 := sq_nonneg α
  have hsqrtε_sq :
      (Real.sqrt ε) ^ 2 ≤ (α ^ 2) ^ 2 := by
    calc
      (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε
      _ ≤ α ^ 4 := hεα
      _ = (α ^ 2) ^ 2 := by ring
  have hsqrtε_le : Real.sqrt ε ≤ α ^ 2 :=
    le_of_sq_le_sq hsqrtε_sq hα_sq_nonneg
  have hroot_sq :
      (Real.sqrt (Real.sqrt ε)) ^ 2 ≤ α ^ 2 := by
    calc
      (Real.sqrt (Real.sqrt ε)) ^ 2 = Real.sqrt ε :=
        Real.sq_sqrt (Real.sqrt_nonneg ε)
      _ ≤ α ^ 2 := hsqrtε_le
  exact le_of_sq_le_sq hroot_sq hα

/-- Replacing `sqrt (sqrt ε)` by `α` when `ε ≤ α^4` only increases the error. -/
theorem expansionRootError_le_expansionAlphaError_of_nonneg_le_pow_four
    (r : ℕ) {ε α : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α) (hεα : ε ≤ α ^ 4) :
    expansionRootError r ε ≤ expansionAlphaError r α := by
  have hroot : Real.sqrt (Real.sqrt ε) ≤ α :=
    sqrt_sqrt_le_of_nonneg_le_pow_four hε hα hεα
  have hcoef_nonneg : 0 ≤ expansionAnalyticCoeff r :=
    expansionAnalyticCoeff_nonneg r
  dsimp [expansionRootError, expansionAlphaError]
  have hmul := mul_le_mul_of_nonneg_left hroot hcoef_nonneg
  linarith

/-- The `α`-form of the error is at most `ζ` if each of its two summands is at most `ζ / 2`. -/
theorem expansionAlphaError_le_of_halves (r : ℕ) {α ζ : ℝ}
    (hanalytic : expansionAnalyticCoeff r * α ≤ ζ / 2)
    (htail : expansionSpectralTail r ≤ ζ / 2) :
    expansionAlphaError r α ≤ ζ := by
  dsimp [expansionAlphaError]
  linarith

/--
For fixed `r`, choosing `α ≤ ζ / (2 * expansionAnalyticCoeff r)` makes the analytic term at most
`ζ/2`.
-/
theorem expansionAnalyticTerm_le_half_of_le_div_coeff (r : ℕ) {α ζ : ℝ}
    (hα : α ≤ ζ / (2 * expansionAnalyticCoeff r)) :
    expansionAnalyticCoeff r * α ≤ ζ / 2 := by
  have hcoeff_pos : 0 < expansionAnalyticCoeff r :=
    expansionAnalyticCoeff_pos r
  calc
    expansionAnalyticCoeff r * α
        ≤ expansionAnalyticCoeff r * (ζ / (2 * expansionAnalyticCoeff r)) := by
          exact mul_le_mul_of_nonneg_left hα (le_of_lt hcoeff_pos)
    _ = ζ / 2 := by
          field_simp [hcoeff_pos.ne']

/--
Section 2.4 of TR18-006: low Fourier mass through level `r` forces near-perfect expansion in the
`H` walk. If `F` is `0/1`-valued with `0 < E[F]`, `B` is orthogonal, `r ≤ |ι|`, and every Fourier
level `i ≤ r` has `E[(F^{=i})²] ≤ ζ E[F]`, then the expansion of `F` is at least
`1 - ((r + 1) ζ + 2^{-(r+1)})`.
-/
theorem hGraphExpansion_ge_of_lowLevel_fourierMass_le
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    {r : ℕ} (hr : r < Fintype.card ι + 1) {ζ : ℝ} (hδpos : 0 < Probability.avg F)
    (hlow : ∀ i : Fin (Fintype.card ι + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg F) :
    hGraphExpansion F ≥ 1 - ((r + 1 : ℝ) * ζ + ((2 : ℝ) ^ (r + 1))⁻¹) := by
  have hsq : Probability.avg (fun x : HVertex ι V => F x ^ 2) = Probability.avg F :=
    avg_sq_eq_avg_of_forall_eq_zero_or_one F hF
  have hsqpos : 0 < Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
    rw [hsq]
    exact hδpos
  have hlow_sq :
      ∀ i : Fin (Fintype.card ι + 1), i.1 ≤ r →
        Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
          ζ * Probability.avg (fun x : HVertex ι V => F x ^ 2) := by
    intro i hi
    rw [hsq]
    exact hlow i hi
  have hinside :=
    normalized_avg_mul_HOperator_le_of_lowLevel_fourierMass_le
      B hB F hr hsqpos hlow_sq
  have hinsideMass :
      hGraphInsideMass F ≤ (r + 1 : ℝ) * ζ + ((2 : ℝ) ^ (r + 1))⁻¹ := by
    simpa [hGraphInsideMass, hsq] using hinside
  dsimp [hGraphExpansion]
  linarith

/--
The bound of `hGraphExpansion_ge_of_lowLevel_fourierMass_le` without the hypothesis `0 < E[F]`, for
`0 ≤ ζ`. If `E[F] = 0`, the inside mass is `0/0 = 0` and the bound holds trivially.
-/
theorem hGraphExpansion_ge_of_lowLevel_fourierMass_le_total
    {ι : Type u} {V : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex ι V → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1)
    {r : ℕ} (hr : r < Fintype.card ι + 1) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hlow : ∀ i : Fin (Fintype.card ι + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex ι V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg F) :
    hGraphExpansion F ≥ 1 - ((r + 1 : ℝ) * ζ + ((2 : ℝ) ^ (r + 1))⁻¹) := by
  have hδ_nonneg : 0 ≤ Probability.avg F := by
    apply Probability.avg_nonneg
    intro x
    rcases hF x with hx | hx <;> simp [hx]
  by_cases hδ_zero : Probability.avg F = 0
  · have htail_nonneg :
        0 ≤ (r + 1 : ℝ) * ζ + ((2 : ℝ) ^ (r + 1))⁻¹ := by
      exact add_nonneg
        (mul_nonneg (by positivity) hζ)
        (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (r + 1)))
    dsimp [hGraphExpansion, hGraphInsideMass]
    rw [hδ_zero]
    simp
    linarith
  · have hδpos : 0 < Probability.avg F := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_zero)
    exact hGraphExpansion_ge_of_lowLevel_fourierMass_le B hB F hF hr hδpos hlow

/--
The expansion estimate from four-correlation bounds. Let `F` be basis-invariant and `0/1`-valued
with `0 < E[F]`, `B` orthogonal, `r ≤ l` and `0 ≤ ε`, and suppose that at every level `idx ≤ r`
every four-correlation of the zoom-level table for maps `A` is at most
`2^(7 r³) · E[(F^{=idx})²] · ε / 2^(d l)` in absolute value, where `d` is the dimension of the span
of the rowspaces of `A`. Then the expansion of `F` in the `H` walk is at least
`1 - ((r + 1) 2^(7 r³ + 3) ε^{1/4} + 2^{-(r+1)})`.
-/
theorem hGraphExpansion_ge_of_zoomLevel_correlation_bounds
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε : ℝ} (hδpos : 0 < Probability.avg F) (hε : 0 ≤ ε)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * r ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥
      1 -
        ((r + 1 : ℝ) * ((2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε)) +
          ((2 : ℝ) ^ (r + 1))⁻¹) := by
  let ζ : ℝ := (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε)
  have hlow : ∀ i : Fin (Fintype.card (Fin l) + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg F := by
    intro i hi
    let idx : Fin (l + 1) := ⟨i.1, by
      have hi_lt : i.1 < Fintype.card (Fin l) + 1 := i.2
      simpa using hi_lt⟩
    have hmass :=
      fourierLevel_mass_le_coarse_of_zoomLevel_correlation_bound_total
        B hB F hBasis hF idx hi hε (hcorr idx hi)
    simpa [ζ, idx] using hmass
  have hr' : r < Fintype.card (Fin l) + 1 := by
    simpa using hr
  simpa [ζ] using
    hGraphExpansion_ge_of_lowLevel_fourierMass_le B hB F hF hr' hδpos hlow

/--
The bound of `hGraphExpansion_ge_of_zoomLevel_correlation_bounds` without the hypothesis
`0 < E[F]`; for `E[F] = 0` the expansion is `1` with the convention `0/0 = 0`.
-/
theorem hGraphExpansion_ge_of_zoomLevel_correlation_bounds_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * r ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥
      1 -
        ((r + 1 : ℝ) * ((2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε)) +
          ((2 : ℝ) ^ (r + 1))⁻¹) := by
  let ζ : ℝ := (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε)
  have hζ : 0 ≤ ζ := by
    dsimp [ζ]
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (7 * r ^ 3 + 3))
      (Real.sqrt_nonneg (Real.sqrt ε))
  have hlow : ∀ i : Fin (Fintype.card (Fin l) + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg F := by
    intro i hi
    let idx : Fin (l + 1) := ⟨i.1, by
      have hi_lt : i.1 < Fintype.card (Fin l) + 1 := i.2
      simpa using hi_lt⟩
    have hmass :=
      fourierLevel_mass_le_coarse_of_zoomLevel_correlation_bound_total
        B hB F hBasis hF idx hi hε (hcorr idx hi)
    simpa [ζ, idx] using hmass
  have hr' : r < Fintype.card (Fin l) + 1 := by
    simpa using hr
  simpa [ζ] using
    hGraphExpansion_ge_of_lowLevel_fourierMass_le_total B hB F hF hr' hζ hlow

/--
The expansion estimate from four-correlation bounds with the level-dependent constant
`2^(7 idx³)` in place of `2^(7 r³)`, the form in which Theorem 2.15 of TR18-006 is proved at each
level `idx ≤ r`. The conclusion is the same: the expansion of `F` is at least
`1 - ((r + 1) 2^(7 r³ + 3) ε^{1/4} + 2^{-(r+1)})`.
-/
theorem hGraphExpansion_ge_of_zoomLevel_levelCorrelation_bounds_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥
      1 -
        ((r + 1 : ℝ) * ((2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε)) +
          ((2 : ℝ) ^ (r + 1))⁻¹) := by
  let ζ : ℝ := (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt ε)
  have hζ : 0 ≤ ζ := by
    dsimp [ζ]
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (7 * r ^ 3 + 3))
      (Real.sqrt_nonneg (Real.sqrt ε))
  have hlow : ∀ i : Fin (Fintype.card (Fin l) + 1), i.1 ≤ r →
      Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F i.1 x) ^ 2) ≤
        ζ * Probability.avg F := by
    intro i hi
    let idx : Fin (l + 1) := ⟨i.1, by
      have hi_lt : i.1 < Fintype.card (Fin l) + 1 := i.2
      simpa using hi_lt⟩
    have hmass :=
      fourierLevel_mass_le_coarse_of_zoomLevel_levelCorrelation_bound_total
        B hB F hBasis hF idx hi hε (hcorr idx hi)
    simpa [ζ, idx] using hmass
  have hr' : r < Fintype.card (Fin l) + 1 := by
    simpa using hr
  simpa [ζ] using
    hGraphExpansion_ge_of_lowLevel_fourierMass_le_total B hB F hF hr' hζ hlow

/--
Target-error form: under the hypotheses of
`hGraphExpansion_ge_of_zoomLevel_levelCorrelation_bounds_total`, if
`expansionRootError r ε ≤ ζ` then the expansion of `F` is at least `1 - ζ`.
-/
theorem hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε ζ : ℝ} (hε : 0 ≤ ε)
    (herror : expansionRootError r ε ≤ ζ)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥ 1 - ζ := by
  have hmain :=
    hGraphExpansion_ge_of_zoomLevel_levelCorrelation_bounds_total
      B hB F hBasis hF hr hε hcorr
  dsimp [expansionRootError, expansionAnalyticCoeff, expansionSpectralTail] at herror
  linarith

/--
The target-error form with `ε ≤ α^4`: if `0 ≤ α`, `ε ≤ α^4` and `expansionAlphaError r α ≤ ζ`,
then the expansion of `F` is at least `1 - ζ`.
-/
theorem hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_pow_four_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε α ζ : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α)
    (hεα : ε ≤ α ^ 4)
    (herror : expansionAlphaError r α ≤ ζ)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥ 1 - ζ := by
  have hactual :
      expansionRootError r ε ≤ ζ := by
    exact (expansionRootError_le_expansionAlphaError_of_nonneg_le_pow_four
      r hε hα hεα).trans herror
  exact hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_total
    B hB F hBasis hF hr hε hactual hcorr

/--
The target-error form with the error split in halves: if `ε ≤ α^4`,
`expansionAnalyticCoeff r · α ≤ ζ/2` and `2^{-(r+1)} ≤ ζ/2`, then the expansion of `F` is at
least `1 - ζ`.
-/
theorem hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_half_budget_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε α ζ : ℝ} (hε : 0 ≤ ε) (hα : 0 ≤ α)
    (hεα : ε ≤ α ^ 4)
    (hanalytic : expansionAnalyticCoeff r * α ≤ ζ / 2)
    (htail : expansionSpectralTail r ≤ ζ / 2)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥ 1 - ζ := by
  have herror :
      expansionAlphaError r α ≤ ζ :=
    expansionAlphaError_le_of_halves r hanalytic htail
  exact hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_pow_four_total
    B hB F hBasis hF hr hε hα hεα herror hcorr

/--
The target-error form for an explicit `α`: for fixed `r`, if `0 ≤ α ≤ ζ / (2 C_r)` with
`C_r = expansionAnalyticCoeff r`, `ε ≤ α^4` and `2^{-(r+1)} ≤ ζ/2`, then the expansion of `F` is at
least `1 - ζ`.
-/
theorem hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_alpha_selector_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε α ζ : ℝ} (hε : 0 ≤ ε) (hα_nonneg : 0 ≤ α)
    (hεα : ε ≤ α ^ 4)
    (hα : α ≤ ζ / (2 * expansionAnalyticCoeff r))
    (htail : expansionSpectralTail r ≤ ζ / 2)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥ 1 - ζ := by
  have hanalytic : expansionAnalyticCoeff r * α ≤ ζ / 2 :=
    expansionAnalyticTerm_le_half_of_le_div_coeff r hα
  exact hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_half_budget_total
    B hB F hBasis hF hr hε hα_nonneg hεα hanalytic htail hcorr

/--
The target-error form in terms of `ε` alone: for fixed `r`, if
`0 ≤ ε ≤ (ζ / (2 * expansionAnalyticCoeff r))^4` and `2^{-(r+1)} ≤ ζ/2`, then the expansion of `F`
is at least `1 - ζ`.
-/
theorem hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_epsilon_selector_total
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (hF : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {ε ζ : ℝ} (hε : 0 ≤ ε)
    (hεζ : ε ≤ (ζ / (2 * expansionAnalyticCoeff r)) ^ 4)
    (htail : expansionSpectralTail r ≤ ζ / 2)
    (hcorr : ∀ idx : Fin (l + 1), idx.1 ≤ r →
      ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
        |Probability.avg (fun x : HVertex (Fin l) V =>
          ∏ s : Fin 4,
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
          ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
              Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                ε) /
            (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) :
    hGraphExpansion F ≥ 1 - ζ := by
  let α : ℝ := ζ / (2 * expansionAnalyticCoeff r)
  have hζ_nonneg : 0 ≤ ζ := by
    have hhalf_nonneg : 0 ≤ ζ / 2 :=
      (expansionSpectralTail_nonneg r).trans htail
    linarith
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    exact div_nonneg hζ_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (le_of_lt (expansionAnalyticCoeff_pos r)))
  have hα : α ≤ ζ / (2 * expansionAnalyticCoeff r) := le_rfl
  exact hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_alpha_selector_total
    B hB F hBasis hF hr hε hα_nonneg hεζ hα htail hcorr

/--
The parameter choice of Section 2.4. For every `ζ > 0` there are a cutoff `r` and a threshold
`εBudget > 0` such that, for every `l ≥ r`, every orthogonal pairing `B`, every basis-invariant
`0/1`-valued `F` and every `0 ≤ ε ≤ εBudget`: if every four-correlation of the zoom-level table at
a level `idx ≤ r` is at most `2^(7 idx³) · E[(F^{=idx})²] · ε / 2^(d l)` in absolute value, then
the expansion of `F` in the `H` walk is at least `1 - ζ`.
-/
theorem exists_cutoff_epsilonBudget_for_hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r : ℕ, ∃ εBudget : ℝ,
      0 < εBudget ∧
        ∀ {l : ℕ} {V : Type v}
          [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V],
          (B : Pairing V) → PairingOrthogonal B →
          (F : HVertex (Fin l) V → ℝ) → BasisInvariant F →
          (∀ x, F x = 0 ∨ F x = 1) →
          r < l + 1 → (ε : ℝ) → 0 ≤ ε → ε ≤ εBudget →
          (∀ idx : Fin (l + 1), idx.1 ≤ r →
            ∀ A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l),
              |Probability.avg (fun x : HVertex (Fin l) V =>
                ∏ s : Fin 4,
                  theorem213ZoomLevelTable F idx
                    (tupleLinearMapAction
                      ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                        (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
                ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
                    Probability.avg
                      (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
                      ε) /
                  (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l)) →
          hGraphExpansion F ≥ 1 - ζ := by
  rcases exists_pos_expansionEpsilonBudget_and_spectralTail_le_half hζ with
    ⟨r, hbudget_pos, htail⟩
  refine ⟨r, (ζ / (2 * expansionAnalyticCoeff r)) ^ 4, hbudget_pos, ?_⟩
  intro l V _ _ _ _ B hB F hBasis hF hr ε hε hεBudget hcorr
  exact hGraphExpansion_ge_one_sub_of_zoomLevel_levelCorrelation_bounds_epsilon_selector_total
    B hB F hBasis hF hr hε hεBudget htail hcorr

end Grassmann.Pseudorandom
