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
import Invariance.FKMW.SimilarSlices.Coupling
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Probability Slice Boolean

open BigOperators Boolean.MultilinearPoly Real Boolean.MultilinearPoly Slice.Fourier Boolean.MultilinearPoly

variable {n : ℕ}

/-! # Character norms on p-like slices

Part of the proof of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer (invariance of the L² norm of a
low-degree harmonic function across p-like distributions). For a cube Fourier character `χ_S`
with `|S| = d` and a p-like slice size `ℓ`, the average of `χ_S²` over the `ℓ`-slice is
`1 ± characterNormCombinedError n ℓ d p` (`characterNorm_plike_combined_bound`). The file also
proves two averaging identities on a slice used for derivatives: exchanging the average over
slices `S` with the average over coordinates `i ∉ S` (`avg_compl_swap`), and a rescaling of the
average over slices not containing a fixed `i` (`avg_cond_not_mem`).
-/

/-! ### Character norm comparison for p-like distributions

Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer states that for a harmonic polynomial `f` of degree
`d`, the L² norm is comparable across any two p-like distributions:
  ‖f‖²_{π₁} = ‖f‖²_{π₂} · (1 ± O_p(d/√n)).
The distributions include the uniform distribution `ν_ℓ` on an `ℓ`-slice with `ℓ` p-like, and
the biased cube `μ_p` with Bernoulli(p) coordinates.

For harmonic polynomials the L² norm decomposes over Fourier characters, so it suffices that
each character has norm close to `1` under every p-like distribution. Here
`cubeCharacter n p S` is the cube character `ω_S(x) = ∏_{i∈S} (x_i - p)/√(p(1-p))`, and
`avg_cubeCharacter_sq_slice_near_one` bounds `E_{ν_r}[ω_S²] - 1` on the slice with `r/n` equal
to the character's parameter, with error `cubeCharacterSqSliceErrorTerm n r d`. -/

/-- The average of `χ_S²` over the `ℓ`-slice, where `χ_S = cubeCharacter n p S` is the cube
character with parameter `p`. On the `p`-biased cube this average is `1`; for p-like `ℓ` it is
close to `1` (`characterNorm_plike_combined_bound`). -/
noncomputable def characterNormOnSlice (n ℓ : ℕ) (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun T : Slice n ℓ => (cubeCharacter n p S (fun i => i ∈ T.1)) ^ 2)

/-- The quantity `4 d² / (p(1-p) n)`, the order of the character-norm error on p-like slices
(Filmus–Kindler–Mossel–Wimmer, Corollary 4.4). The bounds in this file use
`characterNormCombinedError` instead. -/
noncomputable def characterNormErrorTerm (n d : ℕ) (p : ℝ) : ℝ :=
  4 * (d : ℝ)^2 / (p * (1 - p) * n)

/-- The error bound `cubeCharacterSqSliceErrorTerm n ℓ d + 32 d √(p(1-p)/n) 3^d` for the character
norm on a p-like `ℓ`-slice: the first term is the error on the slice with density `q = ℓ/n`, the
second the cost of changing the character parameter from `q` to `p`. -/
noncomputable def characterNormCombinedError (n ℓ d : ℕ) (p : ℝ) : ℝ :=
  cubeCharacterSqSliceErrorTerm n ℓ d +
    (32 : ℝ) * d * Real.sqrt (p * (1 - p) / n) * (3 : ℝ) ^ d

/-- For a character `χ_S` with `|S| = d` and a p-like slice size `ℓ`,
`|E_{ν_ℓ}[χ_S²] - 1| ≤ characterNormCombinedError n ℓ d p`, assuming `p` and `ℓ/n` lie in
`[1/4, 3/4]`, `d² ≤ min(ℓ, n - ℓ)`, `d²/n ≤ 1/2` and `0 < d`.

The proof applies `characterNorm_plike_from_exact`, whose error is
`cubeCharacterSqSliceErrorTerm n ℓ d + 32 d |p - ℓ/n| 3^d`, and bounds `|p - ℓ/n|` by
`√(p(1-p)/n)` using that `ℓ` is p-like. -/
lemma characterNorm_plike_combined_bound {n ℓ d : ℕ}
    (hn_pos : 0 < n) (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n) (_hd_pos : 0 < d) (hd_le : d ≤ ℓ)
    (hd' : d ≤ n - ℓ) (hnℓ : 0 < n - ℓ)
    (hd_sq_ℓ : d ^ 2 ≤ ℓ) (hd_sq_nℓ : d ^ 2 ≤ n - ℓ) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hp_lb : 1/4 ≤ p) (hp_ub : p ≤ 3/4)
    (hq_lb : 1/4 ≤ (ℓ : ℝ) / n) (hq_ub : (ℓ : ℝ) / n ≤ 3/4)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (S : Finset (Fin n)) (hS : S.card = d) :
    |characterNormOnSlice n ℓ p S - 1| ≤ characterNormCombinedError n ℓ d p := by
  unfold characterNormOnSlice characterNormCombinedError
  have hpData : BernoulliPData p := ⟨hp_pos, hp_lt_one⟩
  have hbound := @characterNorm_plike_from_exact n ℓ d (instDecidableEqFin n) hn_pos hℓ_pos hℓn
    hd_le hd' hnℓ hd_sq_ℓ hd_sq_nℓ hd_sq_n hε_small p hpData hp_lb hp_ub
    hq_lb hq_ub S hS
  -- The p-like condition gives |p - ℓ/n| ≤ √(p(1-p)/n)
  have hpq_bound : |p - (ℓ : ℝ) / n| ≤ Real.sqrt (p * (1 - p) / n) := by
    unfold isPLikeSlice at hℓ_plike
    rw [abs_sub_comm] at hℓ_plike
    exact hℓ_plike
  -- Combine the exact bound with `|p - q| ≤ √(p(1-p)/n)`.
  have hstep2 : cubeCharacterSqSliceErrorTerm n ℓ d + (32 : ℝ) * d * |p - (ℓ : ℝ) / n| * (3 : ℝ) ^ d
      ≤ cubeCharacterSqSliceErrorTerm n ℓ d + (32 : ℝ) * d * Real.sqrt (p * (1 - p) / n) * (3 : ℝ) ^ d := by
    have h1 : (32 : ℝ) * d * |p - (ℓ : ℝ) / n| * (3 : ℝ) ^ d
        ≤ (32 : ℝ) * d * Real.sqrt (p * (1 - p) / n) * (3 : ℝ) ^ d := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) _)
      apply mul_le_mul_of_nonneg_left hpq_bound
      apply mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (Nat.cast_nonneg _)
    linarith
  exact le_trans hbound hstep2

/-- The same bound as `characterNorm_plike_combined_bound`:
`|E_{ν_ℓ}[χ_S²] - 1| ≤ characterNormCombinedError n ℓ d p` for p-like `ℓ`. -/
lemma characterNorm_plike_near_one {n ℓ d : ℕ}
    (hn_pos : 0 < n) (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n) (hd_pos : 0 < d) (hd_le : d ≤ ℓ)
    (hd' : d ≤ n - ℓ) (hnℓ : 0 < n - ℓ)
    (hd_sq_ℓ : d ^ 2 ≤ ℓ) (hd_sq_nℓ : d ^ 2 ≤ n - ℓ) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hp_lb : 1/4 ≤ p) (hp_ub : p ≤ 3/4)
    (hq_lb : 1/4 ≤ (ℓ : ℝ) / n) (hq_ub : (ℓ : ℝ) / n ≤ 3/4)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (S : Finset (Fin n)) (hS : S.card = d) :
    |characterNormOnSlice n ℓ p S - 1| ≤ characterNormCombinedError n ℓ d p :=
  characterNorm_plike_combined_bound hn_pos hℓ_pos hℓn hd_pos hd_le hd' hnℓ
    hd_sq_ℓ hd_sq_nℓ hd_sq_n hε_small p hp_pos hp_lt_one hp_lb hp_ub hq_lb hq_ub hℓ_plike S hS

/-- Upper half of `characterNorm_plike_near_one`:
`E_{ν_ℓ}[χ_S²] ≤ 1 + characterNormCombinedError n ℓ d p`. -/
lemma characterNorm_plike_le_one_add_error {n ℓ d : ℕ}
    (hn_pos : 0 < n) (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n) (hd_pos : 0 < d) (hd_le : d ≤ ℓ)
    (hd' : d ≤ n - ℓ) (hnℓ : 0 < n - ℓ)
    (hd_sq_ℓ : d ^ 2 ≤ ℓ) (hd_sq_nℓ : d ^ 2 ≤ n - ℓ) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hp_lb : 1/4 ≤ p) (hp_ub : p ≤ 3/4)
    (hq_lb : 1/4 ≤ (ℓ : ℝ) / n) (hq_ub : (ℓ : ℝ) / n ≤ 3/4)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (S : Finset (Fin n)) (hS : S.card = d) :
    characterNormOnSlice n ℓ p S ≤ 1 + characterNormCombinedError n ℓ d p := by
  have h := characterNorm_plike_near_one hn_pos hℓ_pos hℓn hd_pos hd_le hd' hnℓ
    hd_sq_ℓ hd_sq_nℓ hd_sq_n hε_small p hp_pos hp_lt_one hp_lb hp_ub hq_lb hq_ub hℓ_plike S hS
  have h' := (abs_sub_le_iff.mp h).1
  linarith

/-- Lower half of `characterNorm_plike_near_one`:
`1 - characterNormCombinedError n ℓ d p ≤ E_{ν_ℓ}[χ_S²]`. -/
lemma one_sub_error_le_characterNorm_plike {n ℓ d : ℕ}
    (hn_pos : 0 < n) (hℓ_pos : 0 < ℓ) (hℓn : ℓ ≤ n) (hd_pos : 0 < d) (hd_le : d ≤ ℓ)
    (hd' : d ≤ n - ℓ) (hnℓ : 0 < n - ℓ)
    (hd_sq_ℓ : d ^ 2 ≤ ℓ) (hd_sq_nℓ : d ^ 2 ≤ n - ℓ) (hd_sq_n : d ^ 2 ≤ n)
    (hε_small : (d : ℝ) ^ 2 / n ≤ 1/2)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hp_lb : 1/4 ≤ p) (hp_ub : p ≤ 3/4)
    (hq_lb : 1/4 ≤ (ℓ : ℝ) / n) (hq_ub : (ℓ : ℝ) / n ≤ 3/4)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (S : Finset (Fin n)) (hS : S.card = d) :
    1 - characterNormCombinedError n ℓ d p ≤ characterNormOnSlice n ℓ p S := by
  have h := characterNorm_plike_near_one hn_pos hℓ_pos hℓn hd_pos hd_le hd' hnℓ
    hd_sq_ℓ hd_sq_nℓ hd_sq_n hε_small p hp_pos hp_lt_one hp_lb hp_ub hq_lb hq_ub hℓ_plike S hS
  have h' := (abs_sub_le_iff.mp h).2
  linarith

/-! ### Averaging swap for derivatives -/

/-- Exchange of averages on the `ℓ`-slice, for `ℓ < n`: for `g(S, i)`,
  `avg_S avg_{i ∉ S} g(S, i) = (1/(n-ℓ)) · ∑_i avg_S [1_{i ∉ S} · g(S, i)]`.
The factor is `1/(n-ℓ)` because the inner average on the left is over the `n - ℓ` elements
of `Sᶜ`, while each average on the right is over all slices. -/
lemma avg_compl_swap {ℓ : ℕ} (hℓn : ℓ < n) (g : Slice n ℓ → Fin n → ℝ) :
    avg (fun S : Slice n ℓ =>
        avgOn (S.1ᶜ : Finset (Fin n)) (fun i => g S i)) =
      (1 : ℝ) / (n - ℓ) * ∑ i : Fin n,
        avg (fun S : Slice n ℓ => if i ∉ S.1 then g S i else 0) := by
  -- Both sides equal `1/((n-ℓ)·C(n,ℓ)) · ∑_S ∑_{i∉S} g(S,i)`, after exchanging the sums
  -- `∑_S ∑_{i∉S} = ∑_i ∑_{S : i∉S}`.
  have hnℓ_pos : 0 < n - ℓ := Nat.sub_pos_of_lt hℓn
  have hnℓ_ne : ((n - ℓ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hnℓ_pos)
  -- avgOn with complement cardinality
  have hcompl_card : ∀ S : Slice n ℓ, (S.1ᶜ : Finset (Fin n)).card = n - ℓ := by
    intro S
    rw [Finset.card_compl, Fintype.card_fin, S.2]
  -- For the LHS, avgOn S.1ᶜ has nonzero cardinality n-ℓ > 0
  have hcompl_card_ne : ∀ S : Slice n ℓ, (S.1ᶜ : Finset (Fin n)).card ≠ 0 := by
    intro S
    rw [hcompl_card S]
    exact Nat.pos_iff_ne_zero.mp hnℓ_pos
  -- Cast conversion: (n - ℓ : ℕ) as ℝ equals (n : ℝ) - (ℓ : ℝ)
  have hcast_sub : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) :=
    Nat.cast_sub (Nat.le_of_lt hℓn)
  -- Simplify avgOn using the constant complement cardinality
  have havgOn_eq : ∀ S : Slice n ℓ, avgOn (S.1ᶜ : Finset (Fin n)) (fun i => g S i) =
      (∑ i ∈ (S.1ᶜ : Finset (Fin n)), g S i) / ((n : ℝ) - ℓ) := by
    intro S
    simp only [avgOn]
    rw [dite_eq_right (hcompl_card_ne S), hcompl_card S, hcast_sub]
  -- The Fubini swap: ∑_S ∑_{i ∉ S} = ∑_i ∑_{S : i ∉ S}
  have hsum_swap : ∑ S : Slice n ℓ, ∑ i ∈ (S.1ᶜ : Finset (Fin n)), g S i =
                   ∑ i : Fin n, ∑ S : Slice n ℓ, if i ∉ S.1 then g S i else 0 := by
    rw [Finset.sum_comm]
    congr 1
    ext i
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
  simp only [avg, avgOn]
  have hLHS_eq : ∑ S : Slice n ℓ, (if h : (S.1ᶜ : Finset (Fin n)).card = 0 then 0
      else (∑ i ∈ (S.1ᶜ : Finset (Fin n)), g S i) / ((S.1ᶜ : Finset (Fin n)).card : ℝ)) =
      ∑ S : Slice n ℓ, (∑ i ∈ (S.1ᶜ : Finset (Fin n)), g S i) / ((n : ℝ) - ℓ) := by
    congr 1
    ext S
    rw [dite_eq_right (hcompl_card_ne S), hcompl_card S, hcast_sub]
  rw [hLHS_eq]
  -- Factor out 1/(n-ℓ) from the sum
  rw [← Finset.sum_div]
  rw [hsum_swap]
  have hℓ_le : ℓ ≤ n := Nat.le_of_lt hℓn
  have hcard_pos : 0 < Fintype.card (Slice n ℓ) := card_slice_pos hℓ_le
  have hcard_ne : (Fintype.card (Slice n ℓ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos)
  have hnℓ_ne' : ((n : ℝ) - ℓ) ≠ 0 := by rw [← hcast_sub]; exact hnℓ_ne
  rw [div_div]
  conv_rhs =>
    arg 2
    rw [← Finset.sum_div]
  field_simp [hnℓ_ne', hcard_ne]
  try ring

/-- For `0 < ℓ < n` and a fixed coordinate `i`, the average of `1_{i ∉ S} g(S)` over the
`ℓ`-slice equals `(n-ℓ)/n` times the average of `1_{i ∉ S} g(S) · n/(n-ℓ)`. -/
lemma avg_cond_not_mem {ℓ : ℕ} (hℓn : ℓ < n) (hℓ_pos : 0 < ℓ) (i : Fin n) (g : Slice n ℓ → ℝ) :
    avg (fun S : Slice n ℓ => if i ∉ S.1 then g S else 0) =
      ((n - ℓ : ℕ) : ℝ) / (n : ℝ) *
        avg (fun S : Slice n ℓ => if i ∉ S.1 then g S * (n : ℝ) / ((n - ℓ : ℕ) : ℝ) else 0) := by
  -- The inner avg has factor n/(n-ℓ) that cancels with the outer (n-ℓ)/n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_trans hℓ_pos hℓn)
  have hnℓ_pos : 0 < n - ℓ := Nat.sub_pos_of_lt hℓn
  have hnℓ_posR : (0 : ℝ) < (n - ℓ : ℕ) := Nat.cast_pos.mpr hnℓ_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnℓ_ne : ((n - ℓ : ℕ) : ℝ) ≠ 0 := ne_of_gt hnℓ_posR
  -- Rewrite the inner function: if b then c * x else 0 = c * (if b then x else 0)
  have hfun_eq : (fun S : Slice n ℓ => if i ∉ S.1 then g S * (n : ℝ) / ((n - ℓ : ℕ) : ℝ) else 0) =
      (fun S => (n : ℝ) / ((n - ℓ : ℕ) : ℝ) * (if i ∉ S.1 then g S else 0)) := by
    funext S
    split_ifs with h
    · ring
    · ring
  rw [hfun_eq, avg_const_mul]
  rw [← mul_assoc]
  -- Cancel (n-ℓ)/n * n/(n-ℓ) = 1
  have hcancel : ((n - ℓ : ℕ) : ℝ) / (n : ℝ) * ((n : ℝ) / ((n - ℓ : ℕ) : ℝ)) = 1 := by
    field_simp
  rw [hcancel, one_mul]


end Invariance.FKMW
