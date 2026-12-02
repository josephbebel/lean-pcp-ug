import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Slice.Influence.Coordinate
import Slice.Harmonic.CharacterNorm.PLike
import Boolean.Cube.Influence
import Boolean.Cube.Completeness
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.StepC
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.Derivative
import ForMathlib.Algebra.Order.AbsSubConvexComb
import Boolean.Cube.Parseval
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean Slice Probability

open BigOperators Real Slice.Fourier

variable {n : ℕ}

/-! # Cube Poincaré bound and the similar-slices lemma

This file proves Lemma 5.5 of Filmus–Kindler–Mossel–Wimmer (`similar_slices_expectation_close`):
for a harmonic function `f` on the `r`-slice of degree at most `d`, with `p = r/n ≤ 1/2`, and a
`C`-Lipschitz `ψ`, the averages of `ψ ∘ P` over two adjacent p-like slices `ℓ` and `ℓ+1` differ
by at most `C` times an explicit quantity of order `√(d/n)`, where `P` is the harmonic
extension of `f`.

The ingredients proved here are:
* the cube Poincaré bound `∑ᵢ Infᵢ[F] ≤ (d/(p(1-p))) Var[F]` for a function `F` of degree at
  most `d` on the `p`-biased cube (`sum_cubeInfluence_le_degree_mul_var`);
* a bound on the cube variance of the harmonic extension (`cubeVarBool_harmonicExtensionBool_le`);
* the bound `O_p(d/n)` on the average squared derivative `(∂ᵢ P(1_S))²` over `S` in the
  `ℓ`-slice and `i ∉ S` (`harmonicExtension_derivative_sq_avg_bound`), which is the
  squared difference `(P(S) - P(S ∪ {i}))²` along the coupling of adjacent slices
  (`harmonicExtension_coupling_l2_bound`).
-/

/-! ### Cube influence and Poincaré bounds -/

/-- Cube Poincaré bound: for `F` on the `p`-biased cube whose Fourier coefficients vanish above
degree `d`, `∑ᵢ Infᵢ[F] ≤ (d/(p(1-p))) · Var[F]`, where `Infᵢ = cubeInfluenceBool n p F i`.

From the Fourier expansion:
  Infᵢ[F] = (1/(p(1-p))) · ∑_{S ∋ i} F̂(S)²,
  ∑ᵢ Infᵢ[F] = (1/(p(1-p))) · ∑_S |S| · F̂(S)² ≤ (d/(p(1-p))) · ∑_{S ≠ ∅} F̂(S)²,
and the last sum is `Var[F]` by Parseval.
-/
lemma sum_cubeInfluence_le_degree_mul_var {n d : ℕ}
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ)
    (hdeg : ∀ S : Finset (Fin n), d < S.card → MultilinearPoly.cubeFourierCoeff n p f S = 0) :
    ∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p f i ≤
      (d : ℝ) / (p * (1 - p)) * MultilinearPoly.cubeVarBool n p f := by
  classical
  let hat : Finset (Fin n) → ℝ := MultilinearPoly.cubeFourierCoeff n p f
  -- Expand the influences and exchange the sums:
  -- `∑ᵢ Infᵢ = (1/(p(1-p))) ∑ᵢ ∑_{S ∋ i} F̂(S)² = (1/(p(1-p))) ∑_S |S| F̂(S)²`.
  have hp_pos' : (0 : ℝ) < p * (1 - p) := by
    apply mul_pos hp_pos; linarith
  have hp_ne : p * (1 - p) ≠ 0 := ne_of_gt hp_pos'
  have h_expand : ∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p f i =
      (1 / (p * (1 - p))) * ∑ i : Fin n, ∑ S : Finset (Fin n),
        (if i ∈ S then (hat S) ^ 2 else 0) := by
    simp only [MultilinearPoly.cubeInfluenceBool, hat]
    conv_lhs =>
      arg 2
      ext i
      rw [mul_comm]
    rw [← Finset.sum_mul]
    ring
  rw [h_expand]
  -- Swap sums: ∑_i ∑_S (if i ∈ S then f² else 0) = ∑_S |S| · f²
  have h_swap : ∑ i : Fin n, ∑ S : Finset (Fin n), (if i ∈ S then (hat S) ^ 2 else 0) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (hat S) ^ 2 := by
    rw [Finset.sum_comm]
    congr 1
    ext S
    -- ∑_i (if i ∈ S then f² else 0) = |S| · f²
    have h1 : ∑ i : Fin n, (if i ∈ S then (hat S) ^ 2 else 0) =
        ∑ i ∈ S, (hat S) ^ 2 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [h_swap]
  -- Degree bound: `|S| ≤ d` whenever `F̂(S) ≠ 0`, so
  -- `∑_S |S| F̂(S)² ≤ d ∑_{S≠∅} F̂(S)²`.
  have h_bound : ∑ S : Finset (Fin n), (S.card : ℝ) * (hat S) ^ 2 ≤
      (d : ℝ) * ∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2) := by
    have h_eq1 : ∑ S : Finset (Fin n), (S.card : ℝ) * (hat S) ^ 2 =
        ∑ S : Finset (Fin n), (if S = ∅ then 0 else (S.card : ℝ) * (hat S) ^ 2) := by
      congr 1; ext S
      by_cases hS : S = ∅ <;> simp [hS]
    have h_le : ∑ S : Finset (Fin n), (if S = ∅ then 0 else (S.card : ℝ) * (hat S) ^ 2) ≤
        ∑ S : Finset (Fin n), (if S = ∅ then 0 else (d : ℝ) * (hat S) ^ 2) := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hS : S = ∅
      · simp [hS]
      · simp only [hS, ↓reduceIte]
        by_cases hdS : d < S.card
        · -- hat(S) = 0 by degree bound
          have hzero := hdeg S hdS
          simp [hat, hzero]
        · -- |S| ≤ d
          push Not at hdS
          have hcard_le : (S.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdS
          have hsq_nn : (0 : ℝ) ≤ (hat S) ^ 2 := sq_nonneg _
          exact mul_le_mul_of_nonneg_right hcard_le hsq_nn
    have h_eq2 : ∑ S : Finset (Fin n), (if S = ∅ then 0 else (d : ℝ) * (hat S) ^ 2) =
        (d : ℝ) * ∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2) := by
      rw [Finset.mul_sum]
      congr 1; ext S
      by_cases hS : S = ∅ <;> simp [hS]
    calc ∑ S : Finset (Fin n), (S.card : ℝ) * (hat S) ^ 2
        = ∑ S : Finset (Fin n), (if S = ∅ then 0 else (S.card : ℝ) * (hat S) ^ 2) := h_eq1
      _ ≤ ∑ S : Finset (Fin n), (if S = ∅ then 0 else (d : ℝ) * (hat S) ^ 2) := h_le
      _ = (d : ℝ) * ∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2) := h_eq2
  -- Parseval: `Var[F] = ∑_S F̂(S)² - F̂(∅)² = ∑_{S≠∅} F̂(S)²`.
  have h_var : MultilinearPoly.cubeVarBool n p f =
      ∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2) := by
    simp only [MultilinearPoly.cubeVarBool, MultilinearPoly.cubeMeanBool]
    have hParseval := cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one f
    rw [hParseval]
    have h_split : ∑ S : Finset (Fin n), (hat S) ^ 2 =
        (hat ∅) ^ 2 + ∑ S : Finset (Fin n), (if S = ∅ then 0 else (hat S) ^ 2) := by
      have hsum_eq : ∑ S : Finset (Fin n), (hat S) ^ 2 =
          ∑ S : Finset (Fin n), (if S = ∅ then (hat S) ^ 2 else (hat S) ^ 2) := by
        apply Finset.sum_congr rfl
        intro S _
        simp
      rw [hsum_eq]
      rw [Finset.sum_ite]
      simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S = ∅
      · simp [hS]
      · simp [hS]
    linarith [h_split]
  calc (1 / (p * (1 - p))) * ∑ S : Finset (Fin n), (S.card : ℝ) * (hat S) ^ 2
      ≤ (1 / (p * (1 - p))) * ((d : ℝ) * ∑ S : Finset (Fin n),
          (if S = ∅ then 0 else (hat S) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left h_bound
        apply one_div_nonneg.mpr (le_of_lt hp_pos')
    _ = (1 / (p * (1 - p))) * ((d : ℝ) * MultilinearPoly.cubeVarBool n p f) := by
        rw [h_var]
    _ = (d : ℝ) / (p * (1 - p)) * MultilinearPoly.cubeVarBool n p f := by
        ring

/-! ### The derivative-squared bound

For a harmonic extension `P` of a function `f` of degree at most `d`,
  E_S[avgOn_{i ∉ S} (∂ᵢ P(1_S))²] ≤ O_p(d/n) · Var[f],
where `S` ranges over the `ℓ`-slice. This is the consequence of Lemma 5.4 of
Filmus–Kindler–Mossel–Wimmer used in the proof of their Lemma 5.5. The proof of
`harmonicExtension_derivative_sq_avg_bound` below:

1. **Exchange the averages** (`avg_compl_swap`): the left side equals
   `(1/(n-ℓ)) · ∑ᵢ E_S[1_{i∉S} · (∂ᵢ P(1_S))²]`; then drop the indicator.
2. **Derivatives are harmonic extensions**: `∂ᵢ P` is the harmonic extension of
   `derivativeSliceRestriction f i`, which again has degree at most `d`.
3. **L² invariance** (`l2_invariance_plike_slices`): for p-like `ℓ` the slice average of `(∂ᵢ P)²`
   is at most `plikeScalarFactor` times its cube average, which equals the cube influence
   `Infᵢ[P]` (`cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool`).
4. **Cube Poincaré** (`sum_cubeInfluence_le_degree_mul_var`):
   `∑ᵢ Infᵢ[P] ≤ (d/(p(1-p))) · Var_cube[P]`.
5. **Variance transfer** (`cubeVarBool_harmonicExtensionBool_le`): `Var_cube[P]` is at most
   `(1 + 4d²/(p(1-p)n)) · 2` under the hypotheses `Var[f] ≤ 1` and `(E f)² ≤ 1`.

Combining gives the bound with the scale `d / ((n-ℓ) · p(1-p))`, which is `O_p(d/n)` for fixed
`p` and p-like `ℓ`.
-/

/-! ### Auxiliary bounds for the derivative-squared bound -/

/-- `plikeScalarFactor n p d` is nonnegative for `0 < p < 1`. -/
lemma plikeScalarFactor_nonneg (n : ℕ) (p : ℝ) (d : ℕ)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ plikeScalarFactor n p d := by
  unfold plikeScalarFactor
  apply mul_nonneg
  · -- `1 + 4d²/n ≥ 0`
    apply add_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    apply div_nonneg
    · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)
    · exact Nat.cast_nonneg n
  · -- `1 + (d √(p(1-p)/n) / (p(1-p))) (e - 1) ≥ 0`
    apply add_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    apply mul_nonneg
    · apply mul_nonneg
      · exact Nat.cast_nonneg d
      · apply div_nonneg
        · apply Real.sqrt_nonneg
        · apply mul_nonneg (le_of_lt hp_pos)
          linarith
    · have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)
      linarith

/-- If `f` on the `r`-slice has no component of degree above `d` (and `d ≤ min(r, n-r)`), then
the `p`-biased cube Fourier coefficients of its harmonic extension vanish on sets of size `> d`,
for `0 < p < 1`. -/
lemma harmonicExtensionBool_cubeFourierCoeff_zero_of_gt_deg {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (S : Finset (Fin n)) (hS : d < S.card) :
    MultilinearPoly.cubeFourierCoeff n p (harmonicExtensionBool f) S = 0 := by
  classical
  -- Normalize the `DecidableEq` instance to match lemmas stated with `instDecidableEqFin`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let q := toMultilinearPoly (harmonicExtension f)
  have hq_deg : q.hasDegreeAtMost d := harmonicExtension_hasDegreeAtMost (n := n) (r := r) f d hd hdeg
  -- The coefficient of `S` in the polynomial of the harmonic extension vanishes for `|S| > d`.
  have hcoeff : q.coeff S = 0 := hq_deg S hS
  have hd_le : d ≤ S.card := Nat.le_of_lt hS
  have hqS : q.hasDegreeAtMost S.card := MultilinearPoly.hasDegreeAtMost_mono (n := n) (p := q) hd_le hq_deg
  -- The cube Fourier coefficient of a polynomial of degree at most `|S|` is a multiple of its
  -- coefficient of `S`.
  have hg_eq : harmonicExtensionBool f =
      fun x : Fin n → Bool => q.eval (fun i => if x i then 1 else 0) := by
    funext x
    simp only [harmonicExtensionBool]
    have hmulti : IsMultilinearFn (harmonicExtension f) := (harmonicExtension_spec f).multilinear
    exact (toMultilinearPoly_eval_eq_of_multilinear hmulti _).symm
  have hform := MultilinearPoly.cubeFourierCoeff_eval_eq_sqrt_pow_mul_coeff_of_hasDegreeAtMost
    (n := n) (p := p) hp_pos hp_lt_one q S hqS
  simp only [hg_eq, hform, hcoeff, mul_zero]

/-- For `f` on the `r`-slice of degree at most `d`, with `p = r/n`, `0 < p < 1`,
`n ≥ d²/(p(1-p))`, `Var[f] ≤ 1` and `(E f)² ≤ 1`, the variance of the harmonic extension on the
`p`-biased cube satisfies `Var_cube ≤ (1 + 4d²/(p(1-p)n)) · 2`.

Indeed `Var_cube ≤ ‖P‖²_cube ≤ (1 + 4δ) E_{ν_r}[f²]` with `δ = d²/(p(1-p)n)`
(`harmonicExtension_norm_cube_comparable`), and `E_{ν_r}[f²] = Var[f] + (E f)² ≤ 2`. -/
lemma cubeVarBool_harmonicExtensionBool_le {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) ≤
      (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2 := by
  -- `Var_cube ≤ ‖P‖²_cube`, since the variance is the second moment minus the squared mean.
  have hvar_le_l2 : MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) ≤
      cubeL2Sq n p (harmonicExtensionBool f) := by
    simp only [MultilinearPoly.cubeVarBool]
    have hmean_sq_nonneg : 0 ≤ (MultilinearPoly.cubeMeanBool n p (harmonicExtensionBool f)) ^ 2 :=
      sq_nonneg _
    linarith
  -- Compare the cube and slice second moments (`harmonicExtension_norm_cube_comparable`).
  have : Nonempty (Slice n r) := by
    have hn_pos : 0 < n := by
      by_contra h
      simp only [not_lt, Nat.le_zero] at h
      simp [h, hp] at hp_pos
    have hr_pos : 0 < r := by
      by_contra h
      simp only [not_lt, Nat.le_zero] at h
      simp [h, hp] at hp_pos
    have hr_le : r ≤ n := by
      by_contra h
      push Not at h
      have hrn : (r : ℝ) > n := Nat.cast_lt.mpr h
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hp_gt : p > 1 := by
        rw [hp]
        exact (one_lt_div hn_posR).mpr hrn
      linarith
    exact ⟨⟨(Finset.univ : Finset (Fin r)).map (Fin.castLEEmb hr_le),
      by simp [Finset.card_map]⟩⟩
  classical
  -- Normalize the `DecidableEq` instance to match `harmonicExtension_norm_cube_comparable`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hcomp := harmonicExtension_norm_cube_comparable f d hd hdeg p hp
    (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large
  -- `|E_{ν_r}[f²] - ‖P‖²_cube| ≤ 4δ · E_{ν_r}[f²]` with `δ = d²/(p(1-p)n)`.
  let sliceL2sq := avg (fun S : Slice n r => f S ^ 2)
  let cubeL2sq := cubeL2Sq n p (harmonicExtensionBool f)
  have hcube_le : cubeL2sq ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * sliceL2sq := by
    have hδ : 0 ≤ 4 * (d^2 : ℝ) / (p * (1 - p) * n) := by
      apply div_nonneg
      · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)
      · apply mul_nonneg
        · exact mul_nonneg (le_of_lt hp_pos) (le_of_lt (sub_pos.mpr hp_lt_one))
        · exact Nat.cast_nonneg n
    have hslice_nonneg : 0 ≤ sliceL2sq := avg_nonneg (fun S => sq_nonneg (f S))
    have habs : |sliceL2sq - cubeL2sq| ≤ (4 * ((d : ℝ)^2 / (p * (1 - p) * n))) * sliceL2sq := hcomp
    have h := abs_sub_le_iff.mp habs
    calc cubeL2sq ≤ sliceL2sq + (4 * ((d : ℝ)^2 / (p * (1 - p) * n))) * sliceL2sq := by linarith [h.2]
      _ = (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * sliceL2sq := by ring
  -- `E_{ν_r}[f²] = Var[f] + (E f)² ≤ 2`.
  have hslice_bound : sliceL2sq ≤ 2 := by
    have heq : sliceL2sq = (avg (fun S : Slice n r => f S ^ 2) - (avg f)^2) + (avg f)^2 := by ring
    calc sliceL2sq = (avg (fun S : Slice n r => f S ^ 2) - (avg f)^2) + (avg f)^2 := heq
      _ ≤ 1 + 1 := add_le_add hVar hMean
      _ = 2 := by norm_num
  calc MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f)
      ≤ cubeL2sq := hvar_le_l2
    _ ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * sliceL2sq := hcube_le
    _ ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2 := by
        apply mul_le_mul_of_nonneg_left hslice_bound
        apply add_nonneg (by norm_num)
        apply div_nonneg
        · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)
        · apply mul_nonneg
          · exact mul_nonneg (le_of_lt hp_pos) (le_of_lt (sub_pos.mpr hp_lt_one))
          · exact Nat.cast_nonneg n

/-- The derivative-squared bound (the outline is in the section header). For `f` on the `r`-slice
of degree at most `d`, with `p = r/n ∈ (0, 1/2]`, `n ≥ d²/(p(1-p))`, `Var[f] ≤ 1`,
`(E f)² ≤ 1`, and a p-like `ℓ` with `0 < ℓ < n`, the harmonic extension `P` satisfies
  `avg_S avgOn_{i ∉ S} (∂ᵢ P(1_S))²
    ≤ plikeScalarFactor n p d · d/((n-ℓ) p(1-p)) · (1 + 4d²/(p(1-p)n)) · 2`,
where `S` ranges over the `ℓ`-slice. -/
lemma harmonicExtension_derivative_sq_avg_bound {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hℓn : ℓ < n) (hℓ_pos : 0 < ℓ)
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hℓ_plike : isPLikeSlice n ℓ p)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    avg (fun S : Slice n ℓ =>
      avgOn (S.1ᶜ : Finset (Fin n))
            (fun i => (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2)) ≤
      plikeScalarFactor n p d * (d : ℝ) / ((n - ℓ : ℕ) * (p * (1 - p))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
  classical
  -- The steps follow the outline in the section header above.
  -- Step 1: exchange the averages (`avg_compl_swap`).
  let g : Slice n ℓ → Fin n → ℝ :=
    fun S i => (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2
  have hswap := avg_compl_swap hℓn g
  suffices h : (1 : ℝ) / (n - ℓ) * ∑ i : Fin n, avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0) ≤
      plikeScalarFactor n p d * (d : ℝ) / ((n - ℓ : ℕ) * (p * (1 - p))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) by
    calc avg (fun S : Slice n ℓ =>
          avgOn (S.1ᶜ : Finset (Fin n))
                (fun i => (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2))
        = avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => g S i)) := rfl
      _ = (1 : ℝ) / (n - ℓ) * ∑ i : Fin n,
            avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0) := by convert hswap
      _ ≤ plikeScalarFactor n p d * (d : ℝ) / ((n - ℓ : ℕ) * (p * (1 - p))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := h
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num : (1 : ℝ) / 2 < 1)
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnℓ_pos : 0 < n - ℓ := Nat.sub_pos_of_lt hℓn
  have hnℓ_posR : (0 : ℝ) < (n - ℓ : ℕ) := by exact_mod_cast hnℓ_pos

  -- `p = r/n` with `0 < p < 1` gives `0 < r < n`.
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr0'
    simp [hp] at hp_pos
  have hr_lt : r < n := by
    have : (r : ℝ) / n < 1 := by
      simpa [hp] using hp_lt_one
    exact Nat.cast_lt.1 ((div_lt_one hn_posR).1 this)

  -- Drop the indicator `i ∉ S` using nonnegativity.
  have hg_nonneg : ∀ S : Slice n ℓ, ∀ i : Fin n, 0 ≤ g S i := fun S i =>
    sq_nonneg (discreteDerivative (harmonicExtension f) i (sliceIndicator S))
  have hSlice_nonempty : Nonempty (Slice n ℓ) := by
    have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
    exact ⟨⟨(Finset.univ : Finset (Fin ℓ)).map (Fin.castLEEmb hℓ_le),
      by simp [Finset.card_map]⟩⟩
  have hdrop (i : Fin n) :
      avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0) ≤
        avg (fun S : Slice n ℓ => g S i) := by
    have hpoint : ∀ S : Slice n ℓ, (if i ∉ S.1 then g S i else 0) ≤ g S i := by
      intro S
      by_cases hi : i ∉ S.1
      · simp [hi]
      · simp only [hi, ite_false]
        exact hg_nonneg S i
    exact avg_le_avg_of_forall_le hpoint

  have hsum_drop :
      (1 : ℝ) / (n - ℓ) * ∑ i : Fin n, avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0)
        ≤ (1 : ℝ) / (n - ℓ) * ∑ i : Fin n, avg (fun S : Slice n ℓ => g S i) := by
    have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
    have hcoef_nonneg : 0 ≤ (1 : ℝ) / (n - ℓ) := by
      apply div_nonneg (by norm_num)
      have h : (0 : ℝ) < (n - ℓ : ℕ) := Nat.cast_pos.mpr hnℓ_pos
      have hsub : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓ_le
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hcoef_nonneg
    exact Finset.sum_le_sum (fun i _ => hdrop i)

  -- Steps 2 and 3: express `(∂ᵢ P)²` through `derivativeSliceRestriction f i` and apply the p-like
  -- L² invariance `l2_invariance_plike_slices` to each coordinate derivative.
  have hderiv_ident (i : Fin n) :
      (fun S : Slice n ℓ => g S i) =
        (fun S : Slice n ℓ =>
          (harmonicExtension (derivativeSliceRestriction (n := n) (r := r) f i)
              (sliceIndicator S)) ^ 2) := by
    funext S
    have heq :=
      harmonicExtension_derivativeSliceRestriction (n := n) (r := r) (hrn := hrn) f i
    simp [g, discreteDerivativeFn_eq_discreteDerivative, heq, discreteDerivative]

  have hdeg_deriv (i : Fin n) :
      ∀ s : ℕ, d < s → degreeProj s (derivativeSliceRestriction (n := n) (r := r) f i) = 0 := by
    classical
    -- Normalize the `DecidableEq` instance to `instDecidableEqFin`, as in the degree-projection
    -- lemmas.
    have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
      exact Subsingleton.elim _ _
    subst hinst
    intro s hs
    -- Same argument as in `Invariance.FKMW.derivative_l2_slice_cube_comparable`.
    have hpoly_deg := harmonicExtension_hasDegreeAtMost (n := n) (r := r) f d hd hdeg
    let q := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)
    have hq_deg : q.hasDegreeAtMost d := hpoly_deg
    let qderiv := discreteDerivativePoly (n := n) q i
    have hqderiv_deg : qderiv.hasDegreeAtMost d :=
      discreteDerivativePoly_hasDegreeAtMost (p := q) d hq_deg i
    have h_restrict_eq :
        derivativeSliceRestriction (n := n) (r := r) f i = restrictSlice (n := n) (r := r) qderiv := by
      funext S
      simp only [derivativeSliceRestriction, discreteDerivativeFn, restrictSlice, qderiv,
        LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [discreteDerivativePoly_eval]
      have hf_multi : IsMultilinearFn (harmonicExtension (n := n) (r := r) f) :=
        (harmonicExtension_spec (n := n) (r := r) f).multilinear
      have hq_eval : ∀ x, q.eval x = harmonicExtension f x :=
        fun x => toMultilinearPoly_eval_eq_of_multilinear hf_multi x
      simp only [hq_eval]
      rfl
    have hmem := restrictSlice_mem_polyFilt_of_hasDegreeAtMost (n := n) (r := r) qderiv d hqderiv_deg
    rw [h_restrict_eq]
    exact degreeProj_eq_zero_of_mem_polyFilt_of_gt (n := n) (r := r) hr_pos hr_lt
      (restrictSlice (n := n) (r := r) qderiv) hmem hs

  have h_each (i : Fin n) :
      avg (fun S : Slice n ℓ => g S i) ≤
        plikeScalarFactor n p d *
          cubeL2Sq n p (fun x : Fin n → Bool =>
            discreteDerivativeFn (n := n) (harmonicExtension (n := n) (r := r) f) i
              (fun k => if x k then 1 else 0)) := by
    have hLHS :
        avg (fun S : Slice n ℓ => g S i) =
          harmonicExtensionL2OnSlice (n := n) (r := r) (ℓ := ℓ)
            (derivativeSliceRestriction (n := n) (r := r) f i) := by
      simp [harmonicExtensionL2OnSlice, hderiv_ident i]
    have h_inv :=
      l2_invariance_plike_slices (n := n) (r := r) (ℓ := ℓ)
        (g := derivativeSliceRestriction (n := n) (r := r) f i)
        (d := d) (hd := by simpa [harmonicExtensionDegree] using hd)
        (hdeg := hdeg_deriv i)
        (p := p) (hp := by simpa using hp) hp_pos hp_le_half hℓ_plike hn_large hℓ_pos hℓn
    -- The cube side, via uniqueness of harmonic extensions.
    have heq :=
      harmonicExtension_derivativeSliceRestriction (n := n) (r := r) (hrn := hrn) f i
    simpa [hLHS, heq] using h_inv

  have hsum_each :
      (1 : ℝ) / (n - ℓ) * ∑ i : Fin n, avg (fun S : Slice n ℓ => g S i)
        ≤ (1 : ℝ) / (n - ℓ) *
            ∑ i : Fin n, plikeScalarFactor n p d *
              cubeL2Sq n p (fun x : Fin n → Bool =>
                discreteDerivativeFn (n := n) (harmonicExtension (n := n) (r := r) f) i
                  (fun k => if x k then 1 else 0)) := by
    have hcoef_nonneg : 0 ≤ (1 : ℝ) / (n - ℓ) := by
      have : (0 : ℝ) < n - ℓ := by
        rw [← Nat.cast_sub (Nat.le_of_lt hℓn)]
        exact hnℓ_posR
      exact div_nonneg (by norm_num) (le_of_lt this)
    refine mul_le_mul_of_nonneg_left ?_ hcoef_nonneg
    exact Finset.sum_le_sum (fun i _ => h_each i)

  have h_pre :
      (1 : ℝ) / (n - ℓ) * ∑ i : Fin n, avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0) ≤
        (1 : ℝ) / (n - ℓ) *
            ∑ i : Fin n, plikeScalarFactor n p d *
              cubeL2Sq n p (fun x : Fin n → Bool =>
                discreteDerivativeFn (n := n) (harmonicExtension (n := n) (r := r) f) i
                  (fun k => if x k then 1 else 0)) := by
    exact le_trans hsum_drop hsum_each

  -- Cube averages of squared derivatives are influences
  -- (`cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool`).
  have hderiv_eq : ∀ i : Fin n, (fun x : Fin n → Bool =>
      discreteDerivativeFn (harmonicExtension f) i (fun k => if x k then 1 else 0)) =
      discreteDerivativeBool (harmonicExtensionBool f) i := by
    intro i
    funext x
    have hbool : (fun k => if x k then (1 : ℝ) else 0) = boolToReal x := rfl
    rw [hbool, discreteDerivativeFn_boolToReal_eq]
    rfl
  have hL2_eq_infl : ∀ i : Fin n, cubeL2Sq n p (fun x : Fin n → Bool =>
      discreteDerivativeFn (harmonicExtension f) i (fun k => if x k then 1 else 0)) =
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
    intro i
    rw [hderiv_eq i]
    exact cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n p hp_pos hp_lt_one
      (harmonicExtensionBool f) i
  have h_pre' :
      (1 : ℝ) / (n - ℓ) * ∑ i : Fin n, avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0) ≤
        (1 : ℝ) / (n - ℓ) *
            ∑ i : Fin n, plikeScalarFactor n p d *
              MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
    have hrw : (∑ i : Fin n, plikeScalarFactor n p d *
          cubeL2Sq n p (fun x : Fin n → Bool =>
            discreteDerivativeFn (harmonicExtension f) i (fun k => if x k then 1 else 0))) =
        (∑ i : Fin n, plikeScalarFactor n p d *
          MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i) := by
      congr 1
      ext i
      rw [hL2_eq_infl i]
    rw [hrw] at h_pre
    exact h_pre
  -- Step 4: cube Poincaré bound, then Step 5: the variance bound.
  have hdeg_bool : ∀ S : Finset (Fin n), d < S.card →
      MultilinearPoly.cubeFourierCoeff n p (harmonicExtensionBool f) S = 0 :=
    harmonicExtensionBool_cubeFourierCoeff_zero_of_gt_deg f d hd hdeg p hp_pos hp_lt_one
  have hPoincare := sum_cubeInfluence_le_degree_mul_var p hp_pos hp_lt_one
    (harmonicExtensionBool f) hdeg_bool
  have hcubeVar_bound : MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) ≤
      (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2 :=
    cubeVarBool_harmonicExtensionBool_le f d hd hdeg p hp hp_pos hp_lt_one hn_large hVar hMean
  have hfactor :
      (1 : ℝ) / (n - ℓ) *
        ∑ i : Fin n, plikeScalarFactor n p d * MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i =
      (plikeScalarFactor n p d / (n - ℓ)) *
        ∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
    have hconst : ∑ i : Fin n, plikeScalarFactor n p d *
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i =
        plikeScalarFactor n p d * ∑ i : Fin n,
          MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
      rw [Finset.mul_sum]
    rw [hconst]
    ring
  have hnℓ_cast : (n - ℓ : ℕ) = (n : ℝ) - (ℓ : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hℓn)]
  have hnℓ_posR' : (0 : ℝ) < (n - ℓ : ℕ) := by exact_mod_cast hnℓ_pos
  have hnℓ_posR_sub : (0 : ℝ) < (n : ℝ) - (ℓ : ℝ) := by rw [← hnℓ_cast]; exact hnℓ_posR'
  calc (1 : ℝ) / (n - ℓ) * ∑ i : Fin n,
        avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0)
      ≤ (1 : ℝ) / (n - ℓ) *
          ∑ i : Fin n, plikeScalarFactor n p d *
            MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := h_pre'
    _ = (plikeScalarFactor n p d / (n - ℓ)) *
          ∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := hfactor
    _ ≤ (plikeScalarFactor n p d / (n - ℓ)) *
          ((d : ℝ) / (p * (1 - p)) * MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f)) := by
        apply mul_le_mul_of_nonneg_left hPoincare
        apply div_nonneg (plikeScalarFactor_nonneg n p d hp_pos hp_lt_one)
        exact le_of_lt hnℓ_posR_sub
    _ ≤ (plikeScalarFactor n p d / (n - ℓ)) *
          ((d : ℝ) / (p * (1 - p)) * ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
        apply mul_le_mul_of_nonneg_left _ _
        · apply mul_le_mul_of_nonneg_left hcubeVar_bound
          exact div_nonneg (Nat.cast_nonneg d) (le_of_lt hp1p_pos)
        · apply div_nonneg (plikeScalarFactor_nonneg n p d hp_pos hp_lt_one)
          exact le_of_lt hnℓ_posR_sub
    _ = plikeScalarFactor n p d * (d : ℝ) / ((n - ℓ : ℕ) * (p * (1 - p))) *
          ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
        have hp1_ne : (1 : ℝ) - p ≠ 0 := ne_of_gt (sub_pos.mpr hp_lt_one)
        have hp_ne : p ≠ 0 := ne_of_gt hp_pos
        field_simp [ne_of_gt hnℓ_posR', hp_ne, hp1_ne]
        rw [hnℓ_cast]
        ring

/-- The L² bound along the coupling of adjacent slices. Let `P` be the harmonic extension of `f`
(degree at most `d`, `p = r/n ≤ 1/2`, `n ≥ d²/(p(1-p))`, `Var[f] ≤ 1`, `(E f)² ≤ 1`) and let `ℓ`
be p-like with `0 < ℓ < n`. With `X` uniform on the `ℓ`-slice, `i` uniform on `[n] \ X` and
`Y = X ∪ {i}`,
  `E[(P(1_X) - P(1_Y))²] ≤ plikeScalarFactor n p d · d/((n-ℓ) p(1-p)) · (1 + 4d²/(p(1-p)n)) · 2`.

The left side is `avg_S avgOn_{i ∈ Sᶜ} (P(1_S) - P(1_{S ∪ {i}}))²`; it equals the average squared
derivative, so the bound is `harmonicExtension_derivative_sq_avg_bound`. For fixed `p` and
p-like `ℓ` the right side is `O(d/n)`. -/
lemma harmonicExtension_coupling_l2_bound {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hℓn : ℓ < n) (hℓ_pos : 0 < ℓ)
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hℓ_plike : isPLikeSlice n ℓ p)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    -- For each `S`, the average over `i ∉ S` of `(P(S) - P(S ∪ {i}))²`.
    avg (fun S : Slice n ℓ =>
      avgOn (S.1ᶜ : Finset (Fin n))
            (fun i => (harmonicExtension f (sliceIndicator S) -
                       harmonicExtension f (sliceIndicatorInsert S i))^2)) ≤
      plikeScalarFactor n p d * (d : ℝ) / ((n - ℓ : ℕ) * (p * (1 - p))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
  -- The coupling differences are derivatives (`coupling_diff_sq_eq_derivative_sq`).
  have h_eq : ∀ S : Slice n ℓ,
      avgOn (S.1ᶜ : Finset (Fin n))
            (fun i => (harmonicExtension f (sliceIndicator S) -
                       harmonicExtension f (sliceIndicatorInsert S i))^2) =
      avgOn (S.1ᶜ : Finset (Fin n))
            (fun i => (discreteDerivative (harmonicExtension f) i (sliceIndicator S))^2) := by
    intro S
    apply avgOn_congr'
    intro i hi
    rw [Finset.mem_compl] at hi
    exact coupling_diff_sq_eq_derivative_sq f S i hi
  simp_rw [h_eq]
  exact harmonicExtension_derivative_sq_avg_bound (n := n) (r := r) (ℓ := ℓ)
    (hrn := hrn) (hℓn := hℓn) (hℓ_pos := hℓ_pos) (hn_pos := hn_pos)
    (f := f) (d := d) hd hdeg (p := p) hp hp_pos hp_le_half hn_large hℓ_plike hVar hMean

/-! ### Main similar slices lemma -/

/-- **Similar-slices lemma** (Lemma 5.5 of Filmus–Kindler–Mossel–Wimmer). Let `f` on the
`r`-slice have degree at most `d` (and `d ≤ min(r, n-r)`), with `p = r/n ∈ (0, 1/2]`,
`n ≥ d²/(p(1-p))`, `Var[f] ≤ 1` and `(E f)² ≤ 1`, and let `P` be its harmonic extension. For
`0 < ℓ < n` with `ℓ` p-like and a `C`-Lipschitz `ψ` (`C > 0`),
  `|E_{ν_ℓ}[ψ(P)] - E_{ν_{ℓ+1}}[ψ(P)]|
    ≤ C · √(plikeScalarFactor n p d · d/((n-ℓ) p(1-p)) · (1 + 4d²/(p(1-p)n)) · 2)`,
where `P` is evaluated at the indicator vector of each slice element. For fixed `p` the right
side is `C · O(√(d/n))`, the paper's bound.

Proof: the coupling `X ~ ν_ℓ`, `Y = X ∪ {i}` with `i` uniform outside `X` has `Y ~ ν_{ℓ+1}`
(`coupling_marginal_avg`). Then
  `|E ψ(P(X)) - E ψ(P(Y))| ≤ C · E|P(X) - P(Y)| ≤ C · √(E (P(X) - P(Y))²)`
by the triangle inequality, the Lipschitz bound and Cauchy–Schwarz (`avg_avgOn_abs_le_sqrt`),
and the last expectation is bounded by `harmonicExtension_coupling_l2_bound`.
-/
theorem similar_slices_expectation_close {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hℓn : ℓ < n) (hℓ_pos : 0 < ℓ) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hℓ_plike : isPLikeSlice n ℓ p)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    |avg (fun S : Slice n ℓ => ψ (harmonicExtension f (sliceIndicator S))) -
     avg (fun S : Slice n (ℓ + 1) => ψ (harmonicExtension f (sliceIndicator S)))| ≤
      C * Real.sqrt ((plikeScalarFactor n p d * d / ((n - ℓ) * (p * (1 - p)))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  -- Outline: rewrite the `(ℓ+1)`-slice average through the coupling (`coupling_marginal_avg`), then
  -- `|avg_S avgOn_{i∉S} (ψ(P(S)) - ψ(P(S∪{i})))| ≤ C · avg_S avgOn_{i∉S} |P(S) - P(S∪{i})|`
  --   `≤ C · √(avg_S avgOn_{i∉S} (P(S) - P(S∪{i}))²)`,
  -- and bound the last average by `harmonicExtension_coupling_l2_bound`.
  classical
  -- Normalize the `DecidableEq` instance to match lemmas stated with `instDecidableEqFin`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hSlice_ℓ : Nonempty (Slice n ℓ) := by
    have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
    exact ⟨⟨(Finset.univ : Finset (Fin ℓ)).map (Fin.castLEEmb hℓ_le), by simp [Finset.card_map]⟩⟩
  have hSlice_ℓ1 : Nonempty (Slice n (ℓ + 1)) := by
    have hℓ1_le : ℓ + 1 ≤ n := hℓn
    exact ⟨⟨(Finset.univ : Finset (Fin (ℓ + 1))).map (Fin.castLEEmb hℓ1_le), by simp [Finset.card_map]⟩⟩
  -- Lipschitz bound for `ψ`.
  have hLip : ∀ a b : ℝ, |ψ a - ψ b| ≤ C * |a - b| := by
    intro a b
    have := hψ.dist_le_mul a b
    simp only [Real.dist_eq] at this
    exact this
  -- The L² coupling bound.
  have hL2_bound := harmonicExtension_coupling_l2_bound hrn hℓn hℓ_pos hn_pos f d hd hdeg p hp
    hp_pos hp_le_half hn_large hℓ_plike hVar hMean
  -- The `(ℓ+1)`-slice average as a coupling average.
  have hcoupling := coupling_marginal_avg (n := n) (ℓ := ℓ) hℓn
    (fun T : Slice n (ℓ + 1) => ψ (harmonicExtension (n := n) (r := r) f (sliceIndicator T)))
  have hslice_eq : ∀ S : Slice n ℓ, ∀ i : Fin n, ∀ hi : i ∉ S.1,
      harmonicExtension (n := n) (r := r) f (sliceIndicatorInsert S i) =
      harmonicExtension (n := n) (r := r) f (sliceIndicator (sliceInsert S i hi)) := by
    intro S i hi
    rw [sliceInsert_indicator_eq]
  rw [hcoupling]
  -- `diffψ S i = ψ(P(S)) - ψ(P(S ∪ {i}))` for `i ∉ S`, and `diffP` the same for `P`.
  let diffψ : Slice n ℓ → Fin n → ℝ := fun S i =>
    if hi : i ∉ S.1 then
      ψ (harmonicExtension f (sliceIndicator S)) -
      ψ (harmonicExtension f (sliceIndicator (sliceInsert S i hi)))
    else 0
  let diffP : Slice n ℓ → Fin n → ℝ := fun S i =>
    if hi : i ∉ S.1 then
      harmonicExtension f (sliceIndicator S) -
      harmonicExtension f (sliceIndicator (sliceInsert S i hi))
    else 0
  -- The difference of averages is the average of `diffψ`.
  have h_diff_form : avg (fun S : Slice n ℓ => ψ (harmonicExtension f (sliceIndicator S))) -
      avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
        if hi : i ∉ S.1 then ψ (harmonicExtension f (sliceIndicator (sliceInsert S i hi))) else 0)) =
      avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (diffψ S)) := by
    have h_const : ∀ S : Slice n ℓ,
        ψ (harmonicExtension f (sliceIndicator S)) =
        avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
          if hi : i ∉ S.1 then ψ (harmonicExtension f (sliceIndicator S)) else 0) := by
      intro S
      unfold avgOn
      have hne : ¬(S.1ᶜ : Finset (Fin n)).card = 0 := by
        rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
      rw [dite_eq_right hne]
      have h_sum : ∑ i ∈ (S.1ᶜ : Finset (Fin n)),
          (if hi : i ∉ S.1 then ψ (harmonicExtension f (sliceIndicator S)) else 0) =
          ∑ i ∈ (S.1ᶜ : Finset (Fin n)), ψ (harmonicExtension f (sliceIndicator S)) := by
        apply Finset.sum_congr rfl
        intro i hi; rw [Finset.mem_compl] at hi
        rw [dite_eq_left hi]
      rw [h_sum, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.1ᶜ : Finset (Fin n)).card = n - ℓ := by
        rw [Finset.card_compl, Fintype.card_fin, S.2]
      field_simp [hcard, hne]
    have hlhs : avg (fun S : Slice n ℓ => ψ (harmonicExtension f (sliceIndicator S))) =
        avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
          if hi : i ∉ S.1 then ψ (harmonicExtension f (sliceIndicator S)) else 0)) := by
      congr 1; funext S; exact h_const S
    rw [hlhs]
    have havg_sub : ∀ (f g : Slice n ℓ → ℝ), avg f - avg g = avg (fun x => f x - g x) := by
      intro f g; unfold avg; rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [havg_sub]
    congr 1
    funext S
    unfold avgOn
    have hne : ¬(S.1ᶜ : Finset (Fin n)).card = 0 := by
      rw [Finset.card_compl, Fintype.card_fin, S.2]; omega
    simp only [dite_eq_right hne, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi; rw [Finset.mem_compl] at hi
    simp only [diffψ, dite_eq_left hi]
  -- Triangle inequality.
  have h_triangle := abs_avg_avgOn_le (fun S => (S.1ᶜ : Finset (Fin n))) diffψ
  -- Lipschitz bound.
  have h_lip_pointwise : ∀ S : Slice n ℓ, ∀ i : Fin n,
      |diffψ S i| ≤ C * |diffP S i| := by
    intro S i
    simp only [diffψ, diffP]
    by_cases hi : i ∉ S.1
    · rw [dite_eq_left hi, dite_eq_left hi]
      exact hLip _ _
    · rw [dite_eq_right hi, dite_eq_right hi]
      simp only [abs_zero, mul_zero, le_refl]
  have h_lip_avgOn : ∀ S : Slice n ℓ,
      avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffψ S i|) ≤
      C * avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffP S i|) := by
    intro S
    rw [← avgOn_const_mul]
    exact avgOn_mono _ _ _ (fun i _ => h_lip_pointwise S i)
  have h_lip_avg : avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffψ S i|)) ≤
      C * avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffP S i|)) := by
    calc avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffψ S i|))
        ≤ avg (fun S => C * avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffP S i|)) := by
            apply avg_le_avg_of_mono; intro S _; exact h_lip_avgOn S
      _ = C * avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffP S i|)) := by
            unfold avg; rw [← Finset.mul_sum]; ring
  -- Cauchy–Schwarz.
  have h_jensen := avg_avgOn_abs_le_sqrt (fun S => (S.1ᶜ : Finset (Fin n))) diffP
  -- `diffP²` is the coupling difference squared in `hL2_bound`.
  have h_sq_eq : avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => (diffP S i)^2)) =
      avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
        (harmonicExtension f (sliceIndicator S) -
         harmonicExtension f (sliceIndicatorInsert S i))^2)) := by
    congr 1; funext S
    apply avgOn_congr'; intro i hi
    rw [Finset.mem_compl] at hi
    simp only [diffP]
    rw [dite_eq_left hi, ← sliceInsert_indicator_eq S i hi]
  have hgoal_eq : |avg (fun S : Slice n ℓ => ψ (harmonicExtension f (sliceIndicator S))) -
      avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
        if hi : i ∉ S.1 then ψ (harmonicExtension f (sliceIndicator (sliceInsert S i hi))) else 0))| =
      |avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (diffψ S))| := by congr 1
  have hfinal : |avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (diffψ S))| ≤
      C * Real.sqrt (plikeScalarFactor n p d * (d : ℝ) / (((n : ℝ) - ℓ) * (p * (1 - p))) *
          ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) :=
    calc |avg (fun S : Slice n ℓ => avgOn (S.1ᶜ : Finset (Fin n)) (diffψ S))|
        ≤ avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffψ S i|)) := h_triangle
      _ ≤ C * avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => |diffP S i|)) := h_lip_avg
      _ ≤ C * Real.sqrt (avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i => (diffP S i)^2))) := by
            apply mul_le_mul_of_nonneg_left h_jensen (le_of_lt hC_pos)
      _ = C * Real.sqrt (avg (fun S => avgOn (S.1ᶜ : Finset (Fin n)) (fun i =>
            (harmonicExtension f (sliceIndicator S) -
             harmonicExtension f (sliceIndicatorInsert S i))^2))) := by rw [h_sq_eq]
      _ ≤ C * Real.sqrt (plikeScalarFactor n p d * (d : ℝ) / (((n : ℝ) - ℓ) * (p * (1 - p))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
            apply Real.sqrt_le_sqrt
            have hcast : (n - ℓ : ℕ) = ((n : ℝ) - ℓ) := by
              rw [Nat.cast_sub (Nat.le_of_lt hℓn)]
            simp only [← hcast]
            exact hL2_bound
  -- `convert` matches the `DecidableEq (Fin n)` instances, which agree after `subst hinst`.
  convert le_trans (le_of_eq hgoal_eq) hfinal using 4


end Invariance.FKMW
