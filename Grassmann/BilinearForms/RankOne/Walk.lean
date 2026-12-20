import ForMathlib.LinearAlgebra.Matrix.RankOneWalk
import Grassmann.BilinearForms.ConditionalRowAverage
import Grassmann.BilinearForms.RankTail

/-!
# Spectrum of the rank-one matrix walk

This file proves Proposition 8.1 (Spectrum of the rank-one walk) of "Dimension-Free Stability of
Boolean Degree One on Binary Bilinear Forms Graphs". The rank-one matrix walk adds a uniformly
sampled outer product `b cᵀ`; a matrix character of rank `r` is an eigenfunction with eigenvalue
`2⁻ʳ`. Consequently the walk quadratic form of a sign function `g` with mean `μ` is at most
`1/2 + μ²/2 - ε(g)/4`, and for balanced `g` the equality acceptance of the walk is at most
`3/4 - ε(g)/8`, where `ε(g)` is the high-rank Fourier tail.
-/

noncomputable section

open scoped BigOperators

namespace Grassmann.BilinearForms
section

/-- The averaging operator which adds a uniformly sampled binary outer product. -/
def rankOneMatrixWalk {p q : ℕ} (f : MatrixSpace p q → ℝ) : MatrixSpace p q → ℝ :=
  fun T ↦ Probability.avg fun c : Fin q → F2 ↦
    Probability.avg fun b : Fin p → F2 ↦ f (T + outerProduct b c)

/-- View the binary sign as an additive character with real coefficients. -/
def f2SignAddChar : AddChar F2 ℝ where
  toFun := Grassmann.f2Sign
  map_zero_eq_one' := Grassmann.f2Sign_zero
  map_add_eq_mul' := Grassmann.f2Sign_add

theorem f2SignAddChar_ne_zero : f2SignAddChar ≠ 0 := by
  intro h
  have h₁ := congrArg (fun χ : AddChar F2 ℝ => χ 1) h
  change Grassmann.f2Sign 1 = 1 at h₁
  norm_num at h₁

/-- The two finite-average APIs agree even when they use different
enumerations of the same type. -/
theorem avg_eq_expect_univ {α : Type*} [F : Fintype α] (f : α → ℝ) (I : Fintype α) :
    @Probability.avg α F f = Finset.expect (@Finset.univ α I) f := by
  obtain rfl : I = F := Subsingleton.elim _ _
  exact (Fintype.expect_eq_sum_div_card f).symm

/-- Use the same finite vector enumeration as the generic matrix walk. -/
theorem avg_binaryVector_eq_expect {d : ℕ} (f : (Fin d → F2) → ℝ) :
    Probability.avg f = Finset.expect (@Finset.univ (Fin d → F2)
      (@Pi.instFintype (Fin d) (fun _ => F2) (fun _ _ => Classical.propDecidable _)
        (Fin.fintype d) (fun _ => ZMod.fintype 2))) f :=
  @avg_eq_expect_univ (Fin d → F2) (UniqueGames.instFintypeV1 d) f
    (@Pi.instFintype (Fin d) (fun _ => F2) (fun _ _ => Classical.propDecidable _)
      (Fin.fintype d) (fun _ => ZMod.fintype 2))

/-- For fixed c, averaging the character of the outer product over the
left factor detects exactly whether c lies in the frequency matrix's kernel. -/
theorem avg_matrixCharacter_outerProduct_left {p q : ℕ}
    (A : MatrixSpace p q) (c : Fin q → F2) :
    Probability.avg (fun b : Fin p → F2 ↦ matrixCharacter A (outerProduct b c)) =
      if columnReadout A c = 0 then 1 else 0 := by
  rw [avg_binaryVector_eq_expect]
  have h := Matrix.expect_frobeniusChar_vecMulVec_left f2SignAddChar f2SignAddChar_ne_zero A c
  by_cases hc : Matrix.mulVec A c = 0
  · rw [ite_eq_left (show columnReadout A c = 0 from hc)]
    rwa [ite_eq_left hc] at h
  · rw [ite_eq_right (show columnReadout A c ≠ 0 from hc)]
    rwa [ite_eq_right hc] at h

/-- The density of the kernel of the matrix frequency is exactly two
raised to the negative of its rank. -/
theorem avg_columnReadout_kernel_indicator {p q : ℕ} (A : MatrixSpace p q) :
    Probability.avg (fun c : Fin q → F2 ↦ if columnReadout A c = 0 then 1 else 0) =
      ((2 : ℝ) ^ A.rank)⁻¹ := by
  have h := LinearMap.expect_kernel_indicator (R := ℝ) A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h
  change (𝔼 c : Fin q → F2, if columnReadout A c = 0 then (1 : ℝ) else 0) =
    ((Fintype.card F2 : ℝ) ^ A.rank)⁻¹ at h
  have hcard : Fintype.card F2 = 2 := ZMod.card 2
  simpa only [Probability.avg, Fintype.expect_eq_sum_div_card, hcard, Nat.cast_ofNat] using h

/-- A rank-r matrix character is an eigenfunction with eigenvalue 2⁻ʳ,
the first part of Proposition 8.1 of the stability paper. -/
theorem rankOneMatrixWalk_matrixCharacter {p q : ℕ}
    (A T : MatrixSpace p q) :
    rankOneMatrixWalk (matrixCharacter A) T =
      ((2 : ℝ) ^ A.rank)⁻¹ * matrixCharacter A T := by
  have hcard : Fintype.card F2 = 2 := ZMod.card 2
  calc
    _ = Matrix.rankOneOuterWalk (Matrix.frobeniusChar f2SignAddChar A) T := by
      rw [rankOneMatrixWalk, avg_binaryVector_eq_expect]
      apply Finset.expect_congr rfl
      intro c _
      exact avg_binaryVector_eq_expect _
    _ = _ := by
      rw [Matrix.rankOneOuterWalk_frobeniusChar _ f2SignAddChar_ne_zero, hcard, Nat.cast_ofNat]
      rfl

/-- The rank-one matrix walk acts diagonally on the full matrix Fourier expansion. -/
theorem rankOneMatrixWalk_fourierExpansion {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (T : MatrixSpace p q) :
    rankOneMatrixWalk f T =
      ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * matrixFourierCoeff f A * matrixCharacter A T := by
  unfold rankOneMatrixWalk
  calc
    Probability.avg (fun c : Fin q → F2 ↦
        Probability.avg (fun b : Fin p → F2 ↦ f (T + outerProduct b c))) =
        Probability.avg (fun c : Fin q → F2 ↦
          Probability.avg (fun b : Fin p → F2 ↦
            ∑ A : MatrixSpace p q,
              matrixFourierCoeff f A * matrixCharacter A (T + outerProduct b c))) := by
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro b
      exact matrixFourier_inversion f (T + outerProduct b c)
    _ = Probability.avg (fun c : Fin q → F2 ↦
          ∑ A : MatrixSpace p q,
            Probability.avg (fun b : Fin p → F2 ↦
              matrixFourierCoeff f A *
                matrixCharacter A (T + outerProduct b c))) := by
      apply Probability.avg_eq_of_const
      intro c
      rw [Probability.avg_sum_comm]
    _ = ∑ A : MatrixSpace p q,
        Probability.avg (fun c : Fin q → F2 ↦
          Probability.avg (fun b : Fin p → F2 ↦
            matrixFourierCoeff f A *
              matrixCharacter A (T + outerProduct b c))) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ A : MatrixSpace p q,
        matrixFourierCoeff f A * rankOneMatrixWalk (matrixCharacter A) T := by
      apply Finset.sum_congr rfl
      intro A _
      unfold rankOneMatrixWalk
      calc
        Probability.avg (fun c : Fin q → F2 ↦
            Probability.avg (fun b : Fin p → F2 ↦
              matrixFourierCoeff f A * matrixCharacter A (T + outerProduct b c))) =
            Probability.avg (fun c : Fin q → F2 ↦
              matrixFourierCoeff f A *
                Probability.avg (fun b : Fin p → F2 ↦
                  matrixCharacter A (T + outerProduct b c))) := by
          apply Probability.avg_eq_of_const
          intro c
          rw [Probability.avg_mul_left]
        _ = matrixFourierCoeff f A *
            Probability.avg (fun c : Fin q → F2 ↦
              Probability.avg (fun b : Fin p → F2 ↦
                matrixCharacter A (T + outerProduct b c))) := by
          rw [Probability.avg_mul_left]
    _ = ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * matrixFourierCoeff f A * matrixCharacter A T := by
      apply Finset.sum_congr rfl
      intro A _
      rw [rankOneMatrixWalk_matrixCharacter]
      ring

/-- The walk quadratic form is the Fourier square mass weighted by `2⁻ʳᵃⁿᵏ ᴬ`. -/
theorem avg_mul_rankOneMatrixWalk_eq_fourierSum {p q : ℕ}
    (f : MatrixSpace p q → ℝ) :
    Probability.avg (fun T ↦ f T * rankOneMatrixWalk f T) =
      ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 := by
  rw [show rankOneMatrixWalk f = fun T ↦
      ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * matrixFourierCoeff f A * matrixCharacter A T by
    funext T
    exact rankOneMatrixWalk_fourierExpansion f T]
  calc
    Probability.avg (fun T ↦ f T *
        ∑ A : MatrixSpace p q,
          ((2 : ℝ) ^ A.rank)⁻¹ * matrixFourierCoeff f A * matrixCharacter A T) =
        Probability.avg (fun T ↦
          ∑ A : MatrixSpace p q,
            ((2 : ℝ) ^ A.rank)⁻¹ * matrixFourierCoeff f A *
              (f T * matrixCharacter A T)) := by
      apply Probability.avg_eq_of_const
      intro T
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      ring
    _ = ∑ A : MatrixSpace p q,
        Probability.avg (fun T ↦
          ((2 : ℝ) ^ A.rank)⁻¹ * matrixFourierCoeff f A *
            (f T * matrixCharacter A T)) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Probability.avg_mul_left]
      unfold matrixFourierCoeff
      ring

/-- For signs `x`, `y`, the indicator of `x = y` equals `1/2 + xy/2`. -/
theorem signEqualityIndicator_eq_half_add_half_mul (x y : Sign) :
    (if x = y then (1 : ℝ) else 0) = 1 / 2 + 1 / 2 * (x : ℝ) * (y : ℝ) := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [Subtype.ext_iff]

/-- The acceptance probability of the equality test `g T = g (T + b cᵀ)` for the rank-one matrix
walk, with `T`, `b` and `c` uniform and independent. -/
def rankOneMatrixWalkAcceptance {p q : ℕ} (g : MatrixSpace p q → Sign) : ℝ :=
  Probability.avg fun T ↦ Probability.avg fun c : Fin q → F2 ↦ Probability.avg fun b : Fin p → F2 ↦
    if g T = g (T + outerProduct b c) then 1 else 0

/-- Equality acceptance is `1/2 + 1/2` times the rank-one walk quadratic form. -/
theorem rankOneMatrixWalkAcceptance_eq_half_add_half_avg {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    rankOneMatrixWalkAcceptance g =
      1 / 2 + 1 / 2 * Probability.avg (fun T ↦
        (g T : ℝ) * rankOneMatrixWalk (fun S ↦ (g S : ℝ)) T) := by
  unfold rankOneMatrixWalkAcceptance rankOneMatrixWalk
  calc
    Probability.avg (fun T ↦ Probability.avg (fun c : Fin q → F2 ↦
        Probability.avg (fun b : Fin p → F2 ↦
          if g T = g (T + outerProduct b c) then 1 else 0))) =
        Probability.avg (fun T ↦ Probability.avg (fun c : Fin q → F2 ↦
          Probability.avg (fun b : Fin p → F2 ↦
            1 / 2 + 1 / 2 * (g T : ℝ) * (g (T + outerProduct b c) : ℝ)))) := by
      apply Probability.avg_eq_of_const
      intro T
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro b
      exact signEqualityIndicator_eq_half_add_half_mul _ _
    _ = Probability.avg (fun T ↦ Probability.avg (fun c : Fin q → F2 ↦
        1 / 2 + 1 / 2 * (g T : ℝ) *
          Probability.avg (fun b : Fin p → F2 ↦ (g (T + outerProduct b c) : ℝ)))) := by
      apply Probability.avg_eq_of_const
      intro T
      apply Probability.avg_eq_of_const
      intro c
      rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    _ = Probability.avg (fun T ↦
        1 / 2 + 1 / 2 * (g T : ℝ) *
          Probability.avg (fun c : Fin q → F2 ↦
            Probability.avg (fun b : Fin p → F2 ↦ (g (T + outerProduct b c) : ℝ)))) := by
      apply Probability.avg_eq_of_const
      intro T
      rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
    _ = 1 / 2 + 1 / 2 * Probability.avg (fun T ↦
        (g T : ℝ) * Probability.avg (fun c : Fin q → F2 ↦
          Probability.avg (fun b : Fin p → F2 ↦ (g (T + outerProduct b c) : ℝ)))) := by
      rw [Probability.avg_add, Probability.avg_const]
      rw [show (fun T ↦ 1 / 2 * (g T : ℝ) *
          Probability.avg (fun c : Fin q → F2 ↦
            Probability.avg (fun b : Fin p → F2 ↦ (g (T + outerProduct b c) : ℝ)))) =
          fun T ↦ 1 / 2 * ((g T : ℝ) *
            Probability.avg (fun c : Fin q → F2 ↦
              Probability.avg (fun b : Fin p → F2 ↦
                (g (T + outerProduct b c) : ℝ)))) by
        funext T
        ring]
      rw [Probability.avg_mul_left]

/-- Over `F₂`, a matrix of rank zero is the zero matrix. -/
theorem matrix_eq_zero_of_rank_eq_zero {p q : ℕ} (A : MatrixSpace p q)
    (hrank : A.rank = 0) : A = 0 := by
  have hspan : Submodule.span F2 (Set.range A.col) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [Matrix.finrank_span_range_col]
    exact hrank
  ext i j
  have hcolumn : A.col j ∈ Submodule.span F2 (Set.range A.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  rw [hspan] at hcolumn
  have hzero : A.col j = 0 := hcolumn
  exact congrFun hzero i

/-- Parseval gives total squared Fourier mass one for every sign-valued function. -/
theorem sum_matrixFourierCoeff_sq_sign_eq_one {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    ∑ A : MatrixSpace p q,
      (matrixFourierCoeff (fun T ↦ (g T : ℝ)) A) ^ 2 = 1 := by
  rw [← matrixFourier_parseval]
  rw [show (fun T ↦ (g T : ℝ) ^ 2) = fun _ ↦ 1 by
    funext T
    rcases (g T).2 with h | h <;> simp [h]]
  exact Probability.avg_const 1

/-- The quadratic-form bound (9.1) of Proposition 8.1 of the stability paper, for a sign function
of arbitrary mean `μ`: `⟨g, P g⟩ ≤ 1/2 + μ²/2 - ε(g)/4`. The rank-zero mass has eigenvalue one,
rank-one mass eigenvalue one half, and rank-at-least-two mass eigenvalue at most one quarter. -/
theorem avg_mul_rankOneMatrixWalk_le_half_add_half_mean_sq_sub_quarter_highRankTail
    {p q : ℕ} (g : MatrixSpace p q → Sign) :
    Probability.avg (fun T ↦
      (g T : ℝ) * rankOneMatrixWalk (fun S ↦ (g S : ℝ)) T) ≤
        1 / 2 + 1 / 2 * (Probability.avg (fun T ↦ (g T : ℝ))) ^ 2 -
          1 / 4 * highRankTail (fun T ↦ (g T : ℝ)) := by
  let f : MatrixSpace p q → ℝ := fun T ↦ (g T : ℝ)
  have hterm : ∀ A : MatrixSpace p q,
      ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 ≤
        1 / 2 * (matrixFourierCoeff f A) ^ 2 +
          (if A.rank = 0 then 1 / 2 * (matrixFourierCoeff f A) ^ 2 else 0) -
          (if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0) := by
    intro A
    by_cases hrankZero : A.rank = 0
    · rw [ite_eq_left hrankZero, ite_eq_right (by omega), hrankZero]
      ring_nf
      exact le_rfl
    · have hrankPos : 1 ≤ A.rank := Nat.one_le_iff_ne_zero.mpr hrankZero
      by_cases hhigh : 2 ≤ A.rank
      · rw [ite_eq_right hrankZero, ite_eq_left hhigh]
        have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ A.rank := by
          calc
            (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ A.rank :=
              pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hhigh
        have heigen : ((2 : ℝ) ^ A.rank)⁻¹ ≤ 1 / 4 := by
          calc
            ((2 : ℝ) ^ A.rank)⁻¹ ≤ (4 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) hpow
            _ = 1 / 4 := by norm_num
        have hsquare : 0 ≤ (matrixFourierCoeff f A) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right heigen hsquare]
      · have hrankOne : A.rank = 1 := by omega
        rw [ite_eq_right hrankZero, ite_eq_right hhigh, hrankOne]
        norm_num
  have hsumBound :
      ∑ A : MatrixSpace p q,
          ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 ≤
        ∑ A : MatrixSpace p q,
          (1 / 2 * (matrixFourierCoeff f A) ^ 2 +
            (if A.rank = 0 then 1 / 2 * (matrixFourierCoeff f A) ^ 2 else 0) -
            (if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0)) := by
    exact Finset.sum_le_sum fun A _ ↦ hterm A
  have hzeroRankSum :
      ∑ A : MatrixSpace p q,
          (if A.rank = 0 then 1 / 2 * (matrixFourierCoeff f A) ^ 2 else 0) =
        1 / 2 * (matrixFourierCoeff f 0) ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · norm_num
    · intro A _ hA
      have hrankNe : A.rank ≠ 0 := by
        intro hrank
        exact hA (matrix_eq_zero_of_rank_eq_zero A hrank)
      simp [hrankNe]
    · simp
  have hsumIdentity :
      ∑ A : MatrixSpace p q,
          (1 / 2 * (matrixFourierCoeff f A) ^ 2 +
            (if A.rank = 0 then 1 / 2 * (matrixFourierCoeff f A) ^ 2 else 0) -
            (if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0)) =
        1 / 2 * ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 +
          1 / 2 * (matrixFourierCoeff f 0) ^ 2 - 1 / 4 * highRankTail f := by
    unfold highRankTail
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      hzeroRankSum, Finset.mul_sum]
    congr 1
    simp [Finset.sum_filter]
  have hparseval :
      ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 = 1 :=
    sum_matrixFourierCoeff_sq_sign_eq_one g
  rw [avg_mul_rankOneMatrixWalk_eq_fourierSum]
  calc
    ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 ≤
        ∑ A : MatrixSpace p q,
          (1 / 2 * (matrixFourierCoeff f A) ^ 2 +
            (if A.rank = 0 then 1 / 2 * (matrixFourierCoeff f A) ^ 2 else 0) -
            (if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0)) :=
      hsumBound
    _ = 1 / 2 * ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 +
        1 / 2 * (matrixFourierCoeff f 0) ^ 2 - 1 / 4 * highRankTail f :=
      hsumIdentity
    _ = 1 / 2 + 1 / 2 * (Probability.avg f) ^ 2 - 1 / 4 * highRankTail f := by
      rw [hparseval, matrixFourierCoeff_zero]
      ring

/-- For a balanced sign function, `⟨g, P g⟩ ≤ 1/2 - ε(g)/4`. -/
theorem avg_mul_rankOneMatrixWalk_le_half_sub_quarter_highRankTail_of_balanced
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (hbalanced : Probability.avg (fun T ↦ (g T : ℝ)) = 0) :
    Probability.avg (fun T ↦
      (g T : ℝ) * rankOneMatrixWalk (fun S ↦ (g S : ℝ)) T) ≤
        1 / 2 - 1 / 4 * highRankTail (fun T ↦ (g T : ℝ)) := by
  let f : MatrixSpace p q → ℝ := fun T ↦ (g T : ℝ)
  have hzeroCoeff : matrixFourierCoeff f 0 = 0 := by
    rw [matrixFourierCoeff_zero]
    exact hbalanced
  have hterm : ∀ A : MatrixSpace p q,
      ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 ≤
        1 / 2 * (matrixFourierCoeff f A) ^ 2 -
          if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0 := by
    intro A
    by_cases hrankZero : A.rank = 0
    · have hA : A = 0 := matrix_eq_zero_of_rank_eq_zero A hrankZero
      subst A
      rw [hzeroCoeff]
      norm_num
    · have hrankPos : 1 ≤ A.rank := Nat.one_le_iff_ne_zero.mpr hrankZero
      by_cases hhigh : 2 ≤ A.rank
      · rw [ite_eq_left hhigh]
        have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ A.rank := by
          calc
            (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ A.rank :=
              pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hhigh
        have heigen : ((2 : ℝ) ^ A.rank)⁻¹ ≤ 1 / 4 := by
          calc
            ((2 : ℝ) ^ A.rank)⁻¹ ≤ (4 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) hpow
            _ = 1 / 4 := by norm_num
        have hsquare : 0 ≤ (matrixFourierCoeff f A) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right heigen hsquare]
      · have hrankOne : A.rank = 1 := by omega
        rw [ite_eq_right hhigh, hrankOne]
        norm_num
  have hsumBound :
      ∑ A : MatrixSpace p q,
          ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 ≤
        ∑ A : MatrixSpace p q,
          (1 / 2 * (matrixFourierCoeff f A) ^ 2 -
            if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0) := by
    exact Finset.sum_le_sum fun A _ ↦ hterm A
  have hsumIdentity :
      ∑ A : MatrixSpace p q,
          (1 / 2 * (matrixFourierCoeff f A) ^ 2 -
            if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0) =
        1 / 2 * ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 -
          1 / 4 * highRankTail f := by
    unfold highRankTail
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    simp [Finset.sum_filter]
  have hparseval : ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 = 1 := by
    exact sum_matrixFourierCoeff_sq_sign_eq_one g
  rw [avg_mul_rankOneMatrixWalk_eq_fourierSum]
  calc
    ∑ A : MatrixSpace p q,
        ((2 : ℝ) ^ A.rank)⁻¹ * (matrixFourierCoeff f A) ^ 2 ≤
        ∑ A : MatrixSpace p q,
          (1 / 2 * (matrixFourierCoeff f A) ^ 2 -
            if 2 ≤ A.rank then 1 / 4 * (matrixFourierCoeff f A) ^ 2 else 0) :=
      hsumBound
    _ = 1 / 2 * ∑ A : MatrixSpace p q, (matrixFourierCoeff f A) ^ 2 -
        1 / 4 * highRankTail f := hsumIdentity
    _ = 1 / 2 - 1 / 4 * highRankTail f := by rw [hparseval]; ring

/-- For a balanced sign function `g`, the equality acceptance of the rank-one matrix walk is at most
`3/4 - ε(g)/8`, where `ε(g)` is the high-rank Fourier tail. -/
theorem rankOneMatrixWalkAcceptance_le_three_quarters_sub_eighth_highRankTail
    {p q : ℕ} (g : MatrixSpace p q → Sign)
    (hbalanced : Probability.avg (fun T ↦ (g T : ℝ)) = 0) :
    rankOneMatrixWalkAcceptance g ≤
      3 / 4 - 1 / 8 * highRankTail (fun T ↦ (g T : ℝ)) := by
  rw [rankOneMatrixWalkAcceptance_eq_half_add_half_avg]
  have hquadratic :=
    avg_mul_rankOneMatrixWalk_le_half_sub_quarter_highRankTail_of_balanced g hbalanced
  linarith

end
end Grassmann.BilinearForms
