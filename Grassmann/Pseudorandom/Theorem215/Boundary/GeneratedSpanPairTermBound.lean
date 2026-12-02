import Grassmann.Pseudorandom.Theorem215.Boundary.CommonAmbientFrequencyFiberBound

/-!
# Pair estimates and the degenerate cases of Theorem 2.15

For Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), this file proves:

* the pair bound `pairTermBound` for a pair-square mass, in generated or common-ambient
  coordinates, from a bound on its square or on the product of the two fourth moments;
* monotonicity of the bound `2^(7 i³) η ε / denom` in the rank parameter;
* the bound of Theorem 2.15 in three degenerate cases: level zero (the correlation is
  `E[F]⁴`), a row space not contained in the span of the other three (Lemma 5.1 makes the
  correlation vanish), and generated dimension larger than `3 i` (which forces such a row space).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
A generated-coordinate pair-square mass is at most `pairTermBound` if its square is at most the
square of `pairTermBound` (for `η, ε ≥ 0`).
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_le_pairTermBound_of_sq_le
    {l dTerm : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4)
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hsq :
      (MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t) ^ 2 ≤
        (MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps) ^ 2) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t ≤
      MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps := by
  exact (sq_le_sq₀
    (MainTheorem.Boundary.generatedSpanPairSqMass_nonneg F idx A s t)
    (MainTheorem.Boundary.pairTermBound_nonneg heta heps)).mp hsq

/--
A common-ambient pair-square mass is at most `pairTermBound` if its square is at most the square
of `pairTermBound` (for `η, ε ≥ 0`).
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_pairTermBound_of_sq_le
    {l d dTerm : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hsq :
      (MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t) ^ 2 ≤
        (MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps) ^ 2) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps := by
  exact (sq_le_sq₀
    (MainTheorem.Boundary.commonAmbientPairSqMass_nonneg F idx C s t)
    (MainTheorem.Boundary.pairTermBound_nonneg heta heps)).mp hsq

/--
A generated-coordinate pair-square mass is at most `pairTermBound` if the product of the two
fourth moments is at most the square of `pairTermBound`.
-/
theorem MainTheorem.Boundary.generatedSpanPairSqMass_le_pairTermBound_of_fourth_moments_mul_le
    {l dTerm : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) (s t : Fin 4)
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hfourth :
      MainTheorem.Boundary.generatedSpanFourthMomentProduct F idx A s t ≤
        (MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps) ^ 2) :
    MainTheorem.Boundary.generatedSpanPairSqMass F idx A s t ≤
      MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps := by
  exact MainTheorem.Boundary.generatedSpanPairSqMass_le_pairTermBound_of_sq_le
    F idx A s t heta heps
    ((MainTheorem.Boundary.generatedSpanPairSqMass_sq_le_fourth_moments
      F idx A s t).trans hfourth)

/--
A common-ambient pair-square mass is at most `pairTermBound` if the product of the two fourth
moments is at most the square of `pairTermBound`.
-/
theorem MainTheorem.Boundary.commonAmbientPairSqMass_le_pairTermBound_of_fourth_moments_mul_le
    {l d dTerm : ℕ} {V : Type v}
    [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4)
    {eta eps : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hfourth :
      MainTheorem.Boundary.commonAmbientFourthMomentProduct F idx C s t ≤
        (MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps) ^ 2) :
    MainTheorem.Boundary.commonAmbientPairSqMass F idx C s t ≤
      MainTheorem.Boundary.pairTermBound idx.1 dTerm l eta eps := by
  exact MainTheorem.Boundary.commonAmbientPairSqMass_le_pairTermBound_of_sq_le
    F idx C s t heta heps
    ((MainTheorem.Boundary.commonAmbientPairSqMass_sq_le_fourth_moments
      F idx C s t).trans hfourth)

/-- If `0 ≤ a ≤ 1` and `a ≤ eps`, then `a^4` is bounded by `a^2 * eps`. -/
theorem pow_four_le_sq_mul_of_nonneg_le_one_le {a eps : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (haeps : a ≤ eps) :
    a ^ 4 ≤ a ^ 2 * eps := by
  have ha2_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
  have ha3_nonneg : 0 ≤ a ^ 3 := by positivity
  have h41' := mul_le_mul_of_nonneg_left ha1 ha3_nonneg
  have h41 : a ^ 4 ≤ a ^ 3 := by
    nlinarith [h41']
  have h3eps' := mul_le_mul_of_nonneg_left haeps ha2_nonneg
  have h3eps : a ^ 3 ≤ a ^ 2 * eps := by
    nlinarith [h3eps']
  exact h41.trans h3eps

/--
Rank monotonicity of the Theorem 2.15 bound: for `i ≤ r`, `η, ε ≥ 0` and `denom ≥ 0`, a bound
`lhs ≤ 2^(7 i³) η ε / denom` implies `lhs ≤ 2^(7 r³) η ε / denom`.
-/
theorem MainTheorem.Boundary.localCorrelationBound_mono_rank
    {lhs eta eps denom : ℝ} {i r : ℕ}
    (hir : i ≤ r) (heta : 0 ≤ eta) (heps : 0 ≤ eps) (hdenom : 0 ≤ denom)
    (hbound : lhs ≤ ((2 : ℝ) ^ (7 * i ^ 3) * eta * eps) / denom) :
    lhs ≤ ((2 : ℝ) ^ (7 * r ^ 3) * eta * eps) / denom := by
  have hmass : 0 ≤ eta * eps := mul_nonneg heta heps
  have hexp : 7 * i ^ 3 ≤ 7 * r ^ 3 :=
    Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hir 3)
  have hpow : (2 : ℝ) ^ (7 * i ^ 3) ≤ (2 : ℝ) ^ (7 * r ^ 3) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hnum :
      (2 : ℝ) ^ (7 * i ^ 3) * eta * eps ≤
        (2 : ℝ) ^ (7 * r ^ 3) * eta * eps := by
    calc
      (2 : ℝ) ^ (7 * i ^ 3) * eta * eps =
          (2 : ℝ) ^ (7 * i ^ 3) * (eta * eps) := by
            ring
      _ ≤ (2 : ℝ) ^ (7 * r ^ 3) * (eta * eps) :=
            mul_le_mul_of_nonneg_right hpow hmass
      _ = (2 : ℝ) ^ (7 * r ^ 3) * eta * eps := by
            ring
  exact hbound.trans (div_le_div_of_nonneg_right hnum hdenom)

/-- At level zero the local four-correlation equals `(E[F])⁴`. -/
theorem MainTheorem.Boundary.levelCorrelation_avg_eq_avg_pow_four_of_level_zero
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ}
    (idx : Fin (l + 1)) (hidx : idx.1 = 0)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      (Probability.avg F) ^ 4 := by
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))
        = Probability.avg (fun _ : HVertex (Fin l) V => (Probability.avg F) ^ 4) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [MainTheorem.Boundary.fin4_product_eq_explicit]
          simp [theorem213ZoomLevelTable_zero_apply F hidx]
          ring
    _ = (Probability.avg F) ^ 4 := Probability.avg_const _

/--
Theorem 2.15 of TR18-006 at level zero. The zoom table is constant, the generated dimension is
zero, and for `0/1`-valued `F` pseudorandomness gives `E[F] ≤ ε`, so `E[F]⁴ ≤ E[F]² ε`.
-/
theorem FourCorrelation.levelCorrelation_bound_of_level_zero
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V)
    {F : HVertex (Fin l) V → ℝ} (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hidx : idx.1 = 0) {eps : ℝ}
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
  cases idx with
  | mk val hval =>
      simp only at hidx
      subst val
      rw [MainTheorem.Boundary.levelCorrelation_avg_eq_avg_pow_four_of_level_zero
        (F := F) ⟨0, hval⟩ rfl A]
      simp [avg_fourierLevel_zero_sq, FullRowRankMap.fourRowSpaceDim_eq_zero_of_zero_rows]
      rw [abs_of_nonneg (avg_nonneg_of_forall_eq_zero_or_one F h01)]
      exact pow_four_le_sq_mul_of_nonneg_le_one_le
        (avg_nonneg_of_forall_eq_zero_or_one F h01)
        (avg_le_one_of_forall_eq_zero_or_one F h01)
        hpr.avg_le_eps

/--
Theorem 2.15 of TR18-006 at level zero with the numerator `2^(7 r³)` for a rank parameter
`r ≥ idx.1`, assuming `(r, ε)`-pseudorandomness.
-/
theorem FourCorrelation.rankMonotone_bound_of_level_zero
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V)
    {F : HVertex (Fin l) V → ℝ} (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) (hidx : idx.1 = 0) (hir : idx.1 ≤ r) {eps : ℝ}
    (hpr : HPseudorandom F r eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)) :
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
    exact FourCorrelation.levelCorrelation_bound_of_level_zero B h01 idx hidx
      (hpr.mono_rank hir) A
  have heta : 0 ≤ eta := by
    dsimp [eta]
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hε : 0 ≤ eps := by
    exact (avg_nonneg_of_forall_eq_zero_or_one F h01).trans hpr.avg_le_eps
  exact MainTheorem.Boundary.localCorrelationBound_mono_rank hir heta hε (by positivity) hlevel

/--
If one of the four row spaces is not contained in the span of the other three, the local
four-correlation vanishes (Lemma 5.1 of TR18-006).
-/
theorem MainTheorem.Boundary.levelCorrelation_avg_eq_zero_of_exists_not_le
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  have hzero :=
    FourCorrelation.FreshVanishing.theorem213ZoomLevelTable_eq_zero_of_exists_not_le hBasis idx A hnot
  calc
    Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))
        = Probability.avg (fun x : HVertex (Fin l) V =>
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A (0 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A (1 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A (2 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x) *
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A (3 : Fin 4) : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) := by
          apply Probability.avg_eq_of_const
          intro x
          exact MainTheorem.Boundary.fin4_product_eq_explicit fun s =>
            theorem213ZoomLevelTable F idx
              (tupleLinearMapAction
                ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)
    _ = 0 := hzero

/--
Theorem 2.15 of TR18-006 when some row space is not contained in the span of the other three:
the correlation is zero, so the bound holds. The remaining case of Theorem 2.15 is the
normal-form case, in which every row space lies in the span of the other three.
-/
theorem FourCorrelation.levelCorrelation_bound_of_exists_not_le
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) {eps : ℝ} (hε : 0 ≤ eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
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
  rw [MainTheorem.Boundary.levelCorrelation_avg_eq_zero_of_exists_not_le hBasis idx A hnot]
  have heta : 0 ≤ Probability.avg (fun x : HVertex (Fin l) V =>
      (fourierLevel B F idx.1 x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hrhs_nonneg :
      0 ≤
        ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              eps) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) heta) hε) (by positivity)
  simpa using hrhs_nonneg

/--
Theorem 2.15 of TR18-006 with the numerator `2^(7 r³)` when some row space is not contained in the
span of the other three; the correlation vanishes by Lemma 5.1.
-/
theorem FourCorrelation.rankMonotone_bound_of_exists_not_le
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) {eps : ℝ} (hε : 0 ≤ eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hnot : ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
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
  rw [MainTheorem.Boundary.levelCorrelation_avg_eq_zero_of_exists_not_le hBasis idx A hnot]
  have heta : 0 ≤ Probability.avg (fun x : HVertex (Fin l) V =>
      (fourierLevel B F idx.1 x) ^ 2) := by
    apply Probability.avg_nonneg
    intro x
    exact sq_nonneg _
  have hrhs_nonneg :
      0 ≤
        ((2 : ℝ) ^ (7 * r ^ 3) *
            Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
              eps) /
          (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) heta) hε) (by positivity)
  simpa using hrhs_nonneg

/--
If the generated four-row span has dimension larger than `3 i`, some row space is not contained
in the span of the other three, so the local four-correlation vanishes.
-/
theorem MainTheorem.Boundary.levelCorrelation_avg_eq_zero_of_three_mul_lt_fourRowSpaceDim
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1))
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hdim : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A) :
    Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x)) =
      0 := by
  have hfresh :
      ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
    FullRowRankMap.exists_rowSpace_not_le_otherThree_of_three_mul_lt_fourRowSpaceDim
      A hdim
  exact MainTheorem.Boundary.levelCorrelation_avg_eq_zero_of_exists_not_le hBasis idx A
    hfresh

/--
Theorem 2.15 of TR18-006 when the generated dimension `d` exceeds `3 i`: the correlation is zero.
-/
theorem FourCorrelation.levelCorrelation_bound_of_three_mul_lt_fourRowSpaceDim
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) {eps : ℝ} (hε : 0 ≤ eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hdim : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A) :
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
  have hfresh :
      ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
    FullRowRankMap.exists_rowSpace_not_le_otherThree_of_three_mul_lt_fourRowSpaceDim
      A hdim
  exact FourCorrelation.levelCorrelation_bound_of_exists_not_le B hBasis idx hε A
    hfresh

/--
Theorem 2.15 of TR18-006 with the numerator `2^(7 r³)` when the generated dimension `d` exceeds
`3 i`: the correlation is zero.
-/
theorem FourCorrelation.rankMonotone_bound_of_three_mul_lt_fourRowSpaceDim
    {l r : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (idx : Fin (l + 1)) {eps : ℝ} (hε : 0 ≤ eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hdim : 3 * idx.1 < FullRowRankMap.fourRowSpaceDim A) :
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
  have hfresh :
      ∃ s : Fin 4, ¬ (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s :=
    FullRowRankMap.exists_rowSpace_not_le_otherThree_of_three_mul_lt_fourRowSpaceDim
      A hdim
  exact FourCorrelation.rankMonotone_bound_of_exists_not_le
    B hBasis idx hε A hfresh


end Grassmann.Pseudorandom
