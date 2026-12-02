import Grassmann.Pseudorandom.FourCorrelation.PositiveNormal

/-!
# Theorem 2.15 and its Section 2 consequences, Theorems 2.13 and 2.6

This file assembles the four-correlation bound, Theorem 2.15 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), and derives
from it Theorems 2.13 and 2.6 of that paper.

`FourCorrelation.levelCorrelation_bound` is Theorem 2.15 at an exact level. Its proof splits into
four cases: level zero, large rank (`3 * idx < fourRowSpaceDim A`), some rowspace not contained in
the span of the other three, and the remaining positive normal-form case. The file then restates
the bound in the paper's rank-monotone and generated-subspace forms and combines it with the
Section 2 reduction, giving Theorem 2.13 (`FourCorrelation.theorem213`) and Theorem 2.6
(`FourCorrelation.theorem26`, `FourCorrelation.theorem26_generatedSubspace`).

The paper's "for all sufficiently large `ℓ`" is made explicit as `2 * r ≤ l`, the regime
`r ≤ ℓ/2` in which Lemmas 3.19 and 3.20 apply.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Theorem 2.15 at an exact level `idx`, in the regime `2 * idx ≤ l`: for a basis-invariant
`0/1`-valued `F` that is `(idx, eps)`-pseudorandom, the four-correlation of the zoomed level table
is at most `2^(7 * idx^3) * E[(F^{=idx})^2] * eps / 2^(dim * l)`, where `dim` is the dimension of
the span of the four row spaces. -/
theorem FourCorrelation.levelCorrelation_bound
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hregime : 2 * idx.1 ≤ l) {eps : ℝ} (hε : 0 ≤ eps)
    (hpr : HPseudorandom F idx.1 eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
    |Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
      ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  by_cases hidx_zero : idx.1 = 0
  · exact FourCorrelation.levelCorrelation_bound_of_level_zero B h01 idx hidx_zero
      hpr A
  by_cases hlarge : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A
  · exact FourCorrelation.levelCorrelation_bound_of_three_mul_lt_fourRowSpaceDim
      B hBasis idx hε A hlarge
  by_cases hfresh :
      ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s
  · exact FourCorrelation.levelCorrelation_bound_of_exists_not_le B hBasis idx hε A
      hfresh
  · have hnormal :
        ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
      (FullRowRankMap.not_exists_rowSpace_not_le_otherThreeRowSpaceSpan_iff_forall_le A).1
        hfresh
    have hidx_pos : 0 < idx.1 := Nat.pos_of_ne_zero hidx_zero
    exact FourCorrelation.positiveNormalLevelCorrelation_bound
      B hB hBasis h01 idx hε hpr A hidx_pos hregime hnormal

/--
Theorem 2.15 in rank-monotone form, positive normal-form case: if `0 < idx ≤ r`, `F` is
`(r, eps)`-pseudorandom, `2 * r ≤ l`, and each rowspace of `A` lies in the span of the other
three, the four-correlation is at most `2^(7 * r^3) * E[(F^{=idx})^2] * eps / 2^(dim * l)`.

The proof applies the exact-level positive normal-form bound and enlarges the numerator from
`2^(7 * idx^3)` to `2^(7 * r^3)`. The hypothesis `hlr : 2 * r ≤ l` is the explicit form of the
paper's "sufficiently large `ℓ`" (Theorem 2.6), coming from the regime `r ≤ ℓ/2` of
Lemmas 3.19 and 3.20; with `idx ≤ r` it gives `2 * idx ≤ l`.
-/
theorem FourCorrelation.positiveNormalRankMonotone_bound
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hir : idx.1 ≤ r) {eps : ℝ} (hε : 0 ≤ eps)
    (hpr : HPseudorandom F r eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hidx_pos : 0 < idx.1) (hlr : 2 * r ≤ l)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    |Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
      ((2 : ℝ) ^ (7 * r ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  have hregime : 2 * idx.1 ≤ l := by omega
  let eta : ℝ :=
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2)
  have hlevel :
      |Probability.avg (fun x : HVertex (Fin l) V =>
        ∏ s : Fin 4,
          theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
        ((2 : ℝ) ^ (7 * idx.1 ^ 3) * eta * eps) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
    dsimp [eta]
    exact FourCorrelation.positiveNormalLevelCorrelation_bound
      B hB hBasis h01 idx hε (hpr.mono_rank hir) A hidx_pos hregime hnormal
  have heta : 0 ≤ eta := by
    dsimp [eta]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  exact MainTheorem.Boundary.localCorrelationBound_mono_rank hir heta hε (by positivity) hlevel

/--
Theorem 2.15 in the paper's rank-monotone form: if `F` is `(r, eps)`-pseudorandom, `idx ≤ r` and
`2 * r ≤ l`, the four-correlation is at most `2^(7 * r^3) * E[(F^{=idx})^2] * eps / 2^(dim * l)`.

The proof follows the four cases of `FourCorrelation.levelCorrelation_bound`, with
pseudorandomness weakened from rank `r` to rank `idx` and the numerator enlarged from
`2^(7 * idx^3)` to `2^(7 * r^3)`.
-/
theorem FourCorrelation.rankMonotone_bound
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hir : idx.1 ≤ r) {eps : ℝ} (hε : 0 ≤ eps)
    (hpr : HPseudorandom F r eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (hlr : 2 * r ≤ l) :
    |Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
      ((2 : ℝ) ^ (7 * r ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  by_cases hidx_zero : idx.1 = 0
  · exact FourCorrelation.rankMonotone_bound_of_level_zero
      B h01 idx hidx_zero hir hpr A
  by_cases hlarge : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A
  · exact FourCorrelation.rankMonotone_bound_of_three_mul_lt_fourRowSpaceDim
      B hBasis idx hε A hlarge
  by_cases hfresh :
      ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s
  · exact FourCorrelation.rankMonotone_bound_of_exists_not_le
      B hBasis idx hε A hfresh
  have hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
    (FullRowRankMap.not_exists_rowSpace_not_le_otherThreeRowSpaceSpan_iff_forall_le A).1
      hfresh
  have hidx_pos : 0 < idx.1 := Nat.pos_of_ne_zero hidx_zero
  exact FourCorrelation.positiveNormalRankMonotone_bound
    B hB hBasis h01 idx hir hε hpr A hidx_pos hlr hnormal

/--
The side condition `i ≤ d ≤ 4i` of Theorem 2.15: if the four rowspaces of
`A : Fin 4 → FullRowRankMap (Fin i) (Fin l)` span a `d`-dimensional subspace `P`, then
`i ≤ d ≤ 4 * i`.
-/
theorem FourCorrelation.generatedSubspace_dim_range
    {l d : ℕ} (idx : Fin (l + 1))
    (P : FullRowRankMap.DimSubspace d l)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hspan : FullRowRankMap.fourRowSpaceSpan A = P.1) :
    idx.1 ≤ d ∧ d ≤ 4 * idx.1 := by
  have hdim : FullRowRankMap.fourRowSpaceDim A = d := by
    unfold FullRowRankMap.fourRowSpaceDim
    rw [hspan, P.2]
  constructor
  · have hle := FullRowRankMap.le_fourRowSpaceDim A
    omega
  · have hle := FullRowRankMap.fourRowSpaceDim_le_four_mul A
    omega

/--
Theorem 2.15 at an exact level, in generated-subspace form: if the four rowspaces span a
`d`-dimensional subspace `P`, the bound of `FourCorrelation.levelCorrelation_bound` holds with
denominator `2^(d * l)`. It assumes `2 * idx ≤ l`, the regime of Lemmas 3.19 and 3.20.
-/
theorem FourCorrelation.exactLevel_generatedSubspace
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hregime : 2 * idx.1 ≤ l) {eps : ℝ} (hε : 0 ≤ eps)
    (hpr : HPseudorandom F idx.1 eps)
    (P : FullRowRankMap.DimSubspace d l)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hspan : FullRowRankMap.fourRowSpaceSpan A = P.1) :
    |Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
      ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (d * l) := by
  have hdim : FullRowRankMap.fourRowSpaceDim A = d := by
    unfold FullRowRankMap.fourRowSpaceDim
    rw [hspan, P.2]
  have hbound :=
    FourCorrelation.levelCorrelation_bound B hB hBasis h01 idx hregime hε hpr A
  rwa [hdim] at hbound

/--
Theorem 2.15 in the paper's generated-subspace form: if `F` is `(r, eps)`-pseudorandom,
`idx ≤ r`, `2 * r ≤ l`, and the four rowspaces span a `d`-dimensional subspace `P`, the
four-correlation is at most `2^(7 * r^3) * E[(F^{=idx})^2] * eps / 2^(d * l)`.

This is `FourCorrelation.rankMonotone_bound` with `fourRowSpaceDim A` rewritten to `d`.
-/
theorem FourCorrelation.generatedSubspace
    {l d r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hir : idx.1 ≤ r) {eps : ℝ} (hε : 0 ≤ eps)
    (hpr : HPseudorandom F r eps)
    (P : FullRowRankMap.DimSubspace d l)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hspan : FullRowRankMap.fourRowSpaceSpan A = P.1) (hlr : 2 * r ≤ l) :
    |Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
      ((2 : ℝ) ^ (7 * r ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (d * l) := by
  have hdim : FullRowRankMap.fourRowSpaceDim A = d := by
    unfold FullRowRankMap.fourRowSpaceDim
    rw [hspan, P.2]
  have hbound :=
    FourCorrelation.rankMonotone_bound
      B hB hBasis h01 idx hir hε hpr A hlr
  rwa [hdim] at hbound

/--
The scalar inequality behind the level-zero case of Theorem 2.13: if `0 ≤ mu ≤ 1`, `0 ≤ eps`,
`mu ≤ eps` and `1 ≤ const`, then `mu^2 ≤ const * sqrt (sqrt eps) * mu`.
-/
theorem FourCorrelation.levelZero_scalar_bound
    {mu eps const : ℝ}
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (heps0 : 0 ≤ eps) (hmueps : mu ≤ eps)
    (hconst : 1 ≤ const) :
    mu ^ 2 ≤ const * Real.sqrt (Real.sqrt eps) * mu := by
  have hmu_le_root : mu ≤ Real.sqrt (Real.sqrt eps) :=
    le_sqrt_sqrt_of_nonneg_le_one_le hmu0 hmu1 heps0 hmueps
  have hroot_nonneg : 0 ≤ Real.sqrt (Real.sqrt eps) := by
    positivity
  have hroot_mul_nonneg : 0 ≤ Real.sqrt (Real.sqrt eps) * mu :=
    mul_nonneg hroot_nonneg hmu0
  calc
    mu ^ 2 = mu * mu := by ring
    _ ≤ Real.sqrt (Real.sqrt eps) * mu :=
      mul_le_mul_of_nonneg_right hmu_le_root hmu0
    _ = 1 * (Real.sqrt (Real.sqrt eps) * mu) := by ring
    _ ≤ const * (Real.sqrt (Real.sqrt eps) * mu) :=
      mul_le_mul_of_nonneg_right hconst hroot_mul_nonneg
    _ = const * Real.sqrt (Real.sqrt eps) * mu := by ring

/--
Theorem 2.13 at level zero.

At level zero the Fourier component is the constant density `μ(F)`, so the mass is `μ(F)^2`.
Pseudorandomness gives `μ(F) ≤ eps`, hence `μ(F) ≤ sqrt (sqrt eps)`, and the factor
`2^(7r^3+3)` is at least `1`.
-/
theorem FourCorrelation.levelZero
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hidx : idx.1 = 0) {eps : ℝ}
    (hε : 0 ≤ eps) (hpr : HPseudorandom F r eps) :
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt eps) * Probability.avg F := by
  cases idx with
  | mk val hval =>
      simp only at hidx
      subst val
      rw [avg_fourierLevel_zero_sq]
      let μ : ℝ := Probability.avg F
      have hμ_nonneg : 0 ≤ μ := by
        dsimp [μ]
        exact avg_nonneg_of_forall_eq_zero_or_one F h01
      have hμ_le_one : μ ≤ 1 := by
        dsimp [μ]
        exact avg_le_one_of_forall_eq_zero_or_one F h01
      have hμ_le_eps : μ ≤ eps := by
        dsimp [μ]
        exact hpr.avg_le_eps
      have hpow_ge_one : 1 ≤ (2 : ℝ) ^ (7 * r ^ 3 + 3) :=
        one_le_pow₀ (a := (2 : ℝ)) (n := 7 * r ^ 3 + 3) (by norm_num)
      change μ ^ 2 ≤ (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt eps) * μ
      exact FourCorrelation.levelZero_scalar_bound hμ_nonneg hμ_le_one hε
        hμ_le_eps hpow_ge_one

/--
Theorem 2.13: if `F` is a basis-invariant `0/1`-valued `(r, eps)`-pseudorandom function,
`idx ≤ r` and `2 * r ≤ l`, then the level-`idx` Fourier mass satisfies
`E[(F^{=idx})^2] ≤ 2^(7r^3+3) * sqrt (sqrt eps) * μ(F)`.

Level zero is `FourCorrelation.levelZero`. At positive levels the bound follows from the
Section 2 fourth-moment argument
(`fourierLevel_mass_le_coarse_of_zoomLevel_levelCorrelation_bound_total`), with the
four-correlation bounded by the cases of Theorem 2.15.
-/
theorem FourCorrelation.theorem213
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hir : idx.1 ≤ r) {eps : ℝ}
    (hε : 0 ≤ eps) (hpr : HPseudorandom F r eps) (hlr : 2 * r ≤ l) :
    Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) ≤
      (2 : ℝ) ^ (7 * r ^ 3 + 3) * Real.sqrt (Real.sqrt eps) * Probability.avg F := by
  by_cases hidx_zero : idx.1 = 0
  · exact FourCorrelation.levelZero B F h01 idx hidx_zero hε hpr
  exact fourierLevel_mass_le_coarse_of_zoomLevel_levelCorrelation_bound_total
    B hB F hBasis h01 idx hir hε
    (fun A => by
      by_cases hlarge : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A
      · exact FourCorrelation.levelCorrelation_bound_of_three_mul_lt_fourRowSpaceDim
          B hBasis idx hε A hlarge
      by_cases hfresh :
          ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s
      · exact FourCorrelation.levelCorrelation_bound_of_exists_not_le B hBasis idx hε A
          hfresh
      · have hnormal :
            ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
          (FullRowRankMap.not_exists_rowSpace_not_le_otherThreeRowSpaceSpan_iff_forall_le A).1
            hfresh
        have hidx_pos : 0 < idx.1 := Nat.pos_of_ne_zero hidx_zero
        have hregime : 2 * idx.1 ≤ l := by omega
        exact FourCorrelation.positiveNormalLevelCorrelation_bound
          B hB hBasis h01 idx hε (hpr.mono_rank hir) A hidx_pos hregime hnormal)

/--
Theorem 2.6: for every `ζ > 0` there are `r` and `epsBudget > 0` such that, whenever
`r < l + 1` and `2 * r ≤ l`, every basis-invariant `0/1`-valued function `F` that is
`(r, eps)`-pseudorandom with `0 ≤ eps ≤ epsBudget` has expansion `hGraphExpansion F ≥ 1 - ζ`.

The proof is the Section 2 reduction (`Paper.Section2.from_rankMonotoneLocalCorrelationBounds`)
with the four-correlation bounded by the cases of Theorem 2.15. The paper's quantifier "for all
sufficiently large integers `ℓ`" is made explicit as `2 * r ≤ l`, the regime `r ≤ ℓ/2` of
Lemmas 3.19 and 3.20; the paper's proof of Theorem 2.15 does not cover levels with
`2 * idx > l`.
-/
theorem FourCorrelation.theorem26
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r : ℕ, ∃ epsBudget : ℝ,
      0 < epsBudget ∧
        ∀ {l : ℕ} {V : Type v}
          [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
          [FiniteDimensional F2 V],
          (B : Pairing V) → PairingOrthogonal B →
          (F : HVertex (Fin l) V → ℝ) → BasisInvariant F →
          (∀ x, F x = 0 ∨ F x = 1) →
          r < l + 1 → 2 * r ≤ l → (eps : ℝ) → 0 ≤ eps → eps ≤ epsBudget →
          HPseudorandom F r eps →
          hGraphExpansion F ≥ 1 - ζ := by
  rcases Paper.Section2.from_rankMonotoneLocalCorrelationBounds hζ with
    ⟨r, epsBudget, hpos, hmain⟩
  refine ⟨r, epsBudget, hpos, ?_⟩
  intro l V _ _ _ _ _ B hB F hBasis h01 hlt hlr eps hε hle hpr
  exact hmain B hB F hBasis h01 hlt eps hε hle
    (fun idx hir A => by
      by_cases hidx_zero : idx.1 = 0
      · exact FourCorrelation.levelCorrelation_bound_of_level_zero B h01 idx
          hidx_zero (hpr.mono_rank hir) A
      by_cases hlarge : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A
      · exact FourCorrelation.levelCorrelation_bound_of_three_mul_lt_fourRowSpaceDim
          B hBasis idx hε A hlarge
      by_cases hfresh :
          ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s
      · exact FourCorrelation.levelCorrelation_bound_of_exists_not_le B hBasis idx hε A
          hfresh
      · have hnormal :
            ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
          (FullRowRankMap.not_exists_rowSpace_not_le_otherThreeRowSpaceSpan_iff_forall_le A).1
            hfresh
        have hidx_pos : 0 < idx.1 := Nat.pos_of_ne_zero hidx_zero
        have hregime : 2 * idx.1 ≤ l := by omega
        exact FourCorrelation.positiveNormalLevelCorrelation_bound
          B hB hBasis h01 idx hε (hpr.mono_rank hir) A hidx_pos hregime hnormal)

/--
Theorem 2.6 with explicit parameters: if `r < l + 1`, `2 * r ≤ l`, `F` is a basis-invariant
`0/1`-valued `(r, eps)`-pseudorandom function and the Section 2.4 error
`expansionRootError r eps` is at most `ζ`, then `hGraphExpansion F ≥ 1 - ζ`.

The four-correlation input is the generated-subspace form `FourCorrelation.generatedSubspace`.
-/
theorem FourCorrelation.theorem26_explicit
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (hr : r < l + 1) {eps ζ : ℝ} (hε : 0 ≤ eps)
    (herror : expansionRootError r eps ≤ ζ)
    (hpr : HPseudorandom F r eps) (hlr : 2 * r ≤ l) :
    hGraphExpansion F ≥ 1 - ζ := by
  exact
    Paper.Section2.hGraphExpansion_ge_one_sub_of_paperGeneratedSubspaceLocalBounds
      B hB F hBasis h01 hr hε herror
      (fun idx hir {d} P A hspan =>
        FourCorrelation.generatedSubspace
          B hB hBasis h01 idx hir hε hpr P A hspan hlr)

/--
Theorem 2.6, derived from the generated-subspace form of Theorem 2.15: the same statement as
`FourCorrelation.theorem26`.

Here the four-correlation input is indexed, as in the paper, by a `d`-dimensional subspace
generated by the four rowspaces, with numerator `2^(7 * r^3)`
(`FourCorrelation.generatedSubspace`); the reduction is
`Paper.Section2.from_paperGeneratedSubspaceLocalCorrelationBounds`.
-/
theorem FourCorrelation.theorem26_generatedSubspace
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r : ℕ, ∃ epsBudget : ℝ,
      0 < epsBudget ∧
        ∀ {l : ℕ} {V : Type v}
          [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
          [FiniteDimensional F2 V],
          (B : Pairing V) → PairingOrthogonal B →
          (F : HVertex (Fin l) V → ℝ) → BasisInvariant F →
          (∀ x, F x = 0 ∨ F x = 1) →
          r < l + 1 → 2 * r ≤ l → (eps : ℝ) → 0 ≤ eps → eps ≤ epsBudget →
          HPseudorandom F r eps →
          hGraphExpansion F ≥ 1 - ζ := by
  rcases Paper.Section2.from_paperGeneratedSubspaceLocalCorrelationBounds hζ with
    ⟨r, epsBudget, hpos, hmain⟩
  refine ⟨r, epsBudget, hpos, ?_⟩
  intro l V _ _ _ _ _ B hB F hBasis h01 hlt hlr eps hε hle hpr
  exact hmain B hB F hBasis h01 hlt eps hε hle
    (fun idx hir {d} P A hspan =>
      FourCorrelation.generatedSubspace
        B hB hBasis h01 idx hir hε hpr P A hspan hlr)



end Grassmann.Pseudorandom
