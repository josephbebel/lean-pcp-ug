import Invariance.FKMW.CubeGaussian.Bridge
import Invariance.FKMW.SimilarSlices.Cube.Hypercontractive24
import Invariance.FKMW.SimilarSlices.Cube.Hypercontractive24LowDegree
import Invariance.FKMW.SimilarSlices.Cube.MeanHalf
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer

/-!
# Third moments of `polySplitB` and the Lindeberg error term

In the Lindeberg replacement proof of the cube→Gaussian invariance principle, the coordinates of
the standardized `p`-biased cube are replaced by Gaussians one at a time. A *stage* `s` is the
hybrid vector `replaceOn X Y s`, Gaussian on the coordinates in `s` and Boolean elsewhere, and
`polySplitB q k` is the coefficient of `x_k` in the multilinear polynomial `q`. The error of the
replacement is bounded by the *Lindeberg tail*
`∑ₖ (M/6) · polySplitBThirdMomentSup f p k · (1/√(p(1-p)) + 3)`, where
`polySplitBThirdMomentSup f p k` is the maximum over stages `s ∌ k` of the third absolute moment
`polySplitBStageThirdMoment f p k s` of `polySplitB` evaluated at stage `s`.

This file bounds these maxima, and then the tail sum, in terms of cube influences
`cubeInfluenceBool` of the Boolean harmonic extension of `f`. The hypotheses are either
`StageDomination` (every stage third moment is at most the cube third moment of the discrete
derivative `harmonicBoolDeriv f k`), or a stage bound stated directly in terms of cube influence,
together with a uniform bound `τ` on cube influences or an affine bound
`cubeInfluenceBool ≤ a · sliceInfluence + b` from slice influences. At `p = 1/2`, when the
derivatives have Fourier degree at most `d`, the cube `2 → 4` hypercontractive inequality gives
the constant `9^d`, and the tail is at most `(M/6) · 5 · n · √(9^d τ³)`.

The file also relates the `p = 1/2` cube Fourier coefficients `cubeFourierCoeff` to the Walsh
coefficients `Cube.fhat` (they differ by the sign `(-1)^|S|`), and deduces that
`harmonicBoolDeriv f k` has no Walsh coefficients above level `d` when `f` has slice degree at most
`d` (with `d ≤ harmonicExtensionDegree f`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace CubeGaussian
open Boolean Slice

variable {n r : ℕ}

/-- The discrete derivative in coordinate `k` of the Boolean harmonic extension of `f`. -/
noncomputable def harmonicBoolDeriv (f : Slice n r → ℝ) (k : Fin n) :
    (Fin n → Bool) → ℝ :=
  discreteDerivativeBool (harmonicExtensionBool (n := n) (r := r) f) k

lemma cubeCharacter_half_factor_eq_neg_sgn (b : Bool) :
    (((if b then (1 : ℝ) else 0) - (1 / 2 : ℝ))
      / Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
      = -Cube.sgn b := by
  cases b <;> norm_num [Cube.sgn]

lemma cubeCharacter_half_eq_sign_mul_chi (S : Finset (Fin n)) (x : Fin n → Bool) :
    MultilinearPoly.cubeCharacter n (1 / 2 : ℝ) S x
      = (-1 : ℝ) ^ S.card * Cube.χ S x := by
  unfold MultilinearPoly.cubeCharacter Cube.χ
  simp_rw [cubeCharacter_half_factor_eq_neg_sgn]
  rw [show (∏ i ∈ S, -Cube.sgn (x i)) = ∏ i ∈ S, ((-1 : ℝ) * Cube.sgn (x i)) by
    refine Finset.prod_congr rfl ?_
    intro i hi
    ring]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const]

lemma cubeFourierCoeff_half_eq_sign_mul_fhat
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ) g S
      = (-1 : ℝ) ^ S.card * Cube.fhat g S := by
  change cubeMeanP n (1 / 2 : ℝ)
      (fun x => g x * MultilinearPoly.cubeCharacter n (1 / 2 : ℝ) S x)
    = (-1 : ℝ) ^ S.card * Cube.fhat g S
  rw [Invariance.FKMW.SimilarSlices.cubeMeanP_half_eq_Cube_avg (n := n)
    (g := fun x => g x * MultilinearPoly.cubeCharacter n (1 / 2 : ℝ) S x)]
  rw [Cube.fhat, Cube.ip, Cube.avg]
  have hfun :
      (fun x : Fin n → Bool => g x * MultilinearPoly.cubeCharacter n (1 / 2 : ℝ) S x) =
      (fun x : Fin n → Bool => (-1 : ℝ) ^ S.card * (g x * Cube.χ S x)) := by
    funext x
    rw [cubeCharacter_half_eq_sign_mul_chi (n := n) (S := S) (x := x)]
    ring
  rw [hfun]
  let c0 : ℝ := (1 / Fintype.card (Cube.Ω (Fin n)) : ℝ)
  calc
    c0 * ∑ x : Fin n → Bool, (-1 : ℝ) ^ S.card * (g x * Cube.χ S x)
        = c0 * (((-1 : ℝ) ^ S.card) * ∑ x : Fin n → Bool, g x * Cube.χ S x) := by
            congr 1
            rw [Finset.mul_sum]
    _ = (-1 : ℝ) ^ S.card * (c0 * ∑ x : Fin n → Bool, g x * Cube.χ S x) := by
            ring
    _ = (-1 : ℝ) ^ S.card * Cube.fhat g S := by
            dsimp [c0]
            simp [Cube.fhat, Cube.ip, Cube.avg]

lemma fhat_eq_zero_of_cubeFourierCoeff_half_eq_zero
    (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (hcoeff : MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ) g S = 0) :
    Cube.fhat g S = 0 := by
  have hsign_ne : ((-1 : ℝ) ^ S.card) ≠ 0 := by
    exact pow_ne_zero _ (by norm_num)
  have hrel := cubeFourierCoeff_half_eq_sign_mul_fhat (n := n) (g := g) (S := S)
  rw [hrel] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left hsign_ne

lemma harmonicBoolDeriv_cubeFourierCoeff_half_zero_of_gt_deg
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (k : Fin n) (S : Finset (Fin n)) (hS : d < S.card) :
    MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ)
      (harmonicBoolDeriv (n := n) (r := r) f k) S = 0 := by
  have hdeg_bool :
      ∀ T : Finset (Fin n), d < T.card →
        MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ) (harmonicExtensionBool f) T = 0 :=
    harmonicExtensionBool_cubeFourierCoeff_zero_of_gt_deg
      (n := n) (r := r) (f := f) (d := d) hd hdeg (1 / 2 : ℝ) (by norm_num) (by norm_num)
  rw [harmonicBoolDeriv]
  rw [cubeFourierCoeff_discreteDerivativeBool (n := n) (p := (1 / 2 : ℝ))
    (hp_pos := by norm_num) (hp_lt_one := by norm_num)]
  by_cases hkS : k ∈ S
  · simp [hkS]
  · have hIns : d < (insert k S).card := by
      simpa [hkS] using lt_trans hS (Nat.lt_succ_self S.card)
    have hcoeff0 :
        MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ) (harmonicExtensionBool f) (insert k S) = 0 :=
      hdeg_bool (insert k S) hIns
    have hcoeff0' :
        MultilinearPoly.cubeFourierCoeff n (2⁻¹ : ℝ) (harmonicExtensionBool f) (insert k S) = 0 := by
      simpa [one_div] using hcoeff0
    have hgoal :
        (if k ∈ S then (0 : ℝ)
          else
            MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ) (harmonicExtensionBool f) (insert k S) /
              Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) = 0 := by
      simpa [hkS, one_div] using
        (Or.inl hcoeff0' :
          MultilinearPoly.cubeFourierCoeff n (2⁻¹ : ℝ) (harmonicExtensionBool f) (insert k S) = 0
            ∨ Real.sqrt (1 - (2⁻¹ : ℝ)) = 0)
    simpa using hgoal

lemma harmonicBoolDeriv_fhat_zero_of_gt_deg
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (k : Fin n) (S : Finset (Fin n)) (hS : d < S.card) :
    Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0 := by
  exact fhat_eq_zero_of_cubeFourierCoeff_half_eq_zero (n := n)
    (g := harmonicBoolDeriv (n := n) (r := r) f k) (S := S)
    (harmonicBoolDeriv_cubeFourierCoeff_half_zero_of_gt_deg
      (n := n) (r := r) (f := f) (d := d) hd hdeg k S hS)

lemma harmonicBoolDeriv_fhat_degree_cutoff_of_slice_degree
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∀ k : Fin n, ∀ S : Finset (Fin n),
      d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0 := by
  intro k S hS
  exact harmonicBoolDeriv_fhat_zero_of_gt_deg
    (n := n) (r := r) (f := f) (d := d) hd hdeg k S hS

/-- The stage-`s` third moment for coordinate `k`: `∫ |polySplitB q k (replaceOn X Y s)|³`, where
`q` is the multilinear polynomial of the harmonic extension of `f` with the coefficient of each
monomial `S` multiplied by `√(p(1-p))^|S|`. -/
noncomputable def polySplitBStageThirdMoment
    (f : Slice n r → ℝ) (p : ℝ) (k : Fin n) (s : Finset (Fin n)) : ℝ :=
  ∫ ω,
    (|Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
    ∂(μΩ (n := n) p)

/-- The third absolute moment `∫ |harmonicBoolDeriv f k|³` under the `p`-biased cube measure. -/
noncomputable def harmonicBoolDerivThirdMoment
    (f : Slice n r → ℝ) (p : ℝ) (k : Fin n) : ℝ :=
  ∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)

/-- Every stage third moment is dominated by the cube derivative moment: for all `k` and all
`s ∌ k`, `polySplitBStageThirdMoment f p k s ≤ harmonicBoolDerivThirdMoment f p k`. The results
of this file take it as a hypothesis; it is not proved here. -/
def StageDomination (f : Slice n r → ℝ) (p : ℝ) : Prop :=
  ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
    polySplitBStageThirdMoment (n := n) (r := r) f p k s
      ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k

/-- If every stage term for coordinate `k` is at most `B`, then
`polySplitBThirdMomentSup f p k ≤ B`. -/
lemma polySplitBThirdMomentSup_le_of_stage_uniform_bound
    (f : Slice n r → ℝ) (p : ℝ) (k : Fin n) (B : ℝ)
    (h_stage :
      ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f p k s ≤ B) :
    polySplitBThirdMomentSup (n := n) (r := r) f p k ≤ B := by
  classical
  unfold polySplitBThirdMomentSup
  have hle :
      ∀ s ∈ (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)),
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤ B := by
    intro s hs
    have hk : k ∉ s := by
      exact (Finset.mem_filter.mp hs).2
    simpa [polySplitBStageThirdMoment] using h_stage s hk
  exact Finset.sup'_le
    (by
      refine ⟨(∅ : Finset (Fin n)), ?_⟩
      simp)
    (fun s =>
      ∫ ω,
        (|Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
        ∂(μΩ (n := n) p))
    hle

/-- If every stage-`s` `polySplitB` third moment is dominated by the same cube derivative
third moment, then the supremum `polySplitBThirdMomentSup` is bounded by that cube moment. -/
lemma polySplitBThirdMomentSup_le_of_stage_domination
    (f : Slice n r → ℝ) (p : ℝ) (k : Fin n)
    (h_stage_dom :
      ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p))) :
    polySplitBThirdMomentSup (n := n) (r := r) f p k
      ≤ (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)) := by
  classical
  unfold polySplitBThirdMomentSup
  have hle :
      ∀ s ∈ (Finset.univ.powerset.filter (fun s : Finset (Fin n) => k ∉ s)),
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)) := by
    intro s hs
    have hk : k ∉ s := by
      simpa using (Finset.mem_filter.mp hs).2
    exact h_stage_dom s hk
  exact Finset.sup'_le
    (by
      refine ⟨(∅ : Finset (Fin n)), ?_⟩
      simp)
    (fun s =>
      ∫ ω,
        (|Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
        ∂(μΩ (n := n) p))
    hle

/-- For `0 < p < 1`, stage domination at coordinate `k` and the cube `2 → 3` moment comparison give
`polySplitBThirdMomentSup f p k ≤ √((p(1-p))^(-n) · cubeInfluenceBool(…)³)`. -/
lemma polySplitBThirdMomentSup_le_of_stage_domination_and_cubeInfluence
    (f : Slice n r → ℝ) (p : ℝ) (k : Fin n)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h_stage_dom :
      ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p))) :
    polySplitBThirdMomentSup (n := n) (r := r) f p k
      ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  have h0 :
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)) :=
    polySplitBThirdMomentSup_le_of_stage_domination (n := n) (r := r) (f := f) (p := p) (k := k)
      h_stage_dom
  have h23 :
      (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p))
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) :=
    Invariance.FKMW.SimilarSlices.integral_cubeBool_abs_pow_three_le_const_mul_cubeL2Sq_three_halves
      (n := n) (p := p) hp0 hp1 (harmonicBoolDeriv (n := n) (r := r) f k)
  have hInfl :
      cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)
        =
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold harmonicBoolDeriv
    simpa using
      cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n p hp0 hp1
        (harmonicExtensionBool (n := n) (r := r) f) k
  calc
    polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)) := h0
    _ ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := h23
    _ = Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
          simp [hInfl]

/-- At `p = 1/2`: if the stage terms at coordinate `k` are dominated by the cube derivative third
moment and `harmonicBoolDeriv f k` has no Walsh coefficients above level `d`, then
`polySplitBThirdMomentSup f (1/2) k ≤ √(9^d · cubeInfluenceBool(…)³)`. The factor `9^d` comes
from the cube `2 → 4` hypercontractive inequality for functions of degree at most `d`. -/
lemma polySplitBThirdMomentSup_le_of_stage_domination_and_cubeInfluence_half_lowDegree
    (f : Slice n r → ℝ) (k : Fin n) (d : ℕ)
    (h_stage_dom :
      ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))))
    (hdeg_deriv :
      ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0) :
    polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
      ≤ Real.sqrt (((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  have h0 :
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))) :=
    polySplitBThirdMomentSup_le_of_stage_domination
      (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ)) (k := k) h_stage_dom
  have h23 :
      (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
          ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ)))
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) :=
    Invariance.FKMW.SimilarSlices.integral_cubeBool_half_abs_pow_three_le_sqrt_nine_pow_mul_cubeL2Sq_cubed_of_fhat_degree_le
      (n := n) (g := harmonicBoolDeriv (n := n) (r := r) f k) (d := d) hdeg_deriv
  have hInfl :
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)
        = MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold harmonicBoolDeriv
    simpa using
      cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n (1 / 2 : ℝ) (by norm_num) (by norm_num)
        (harmonicExtensionBool (n := n) (r := r) f) k
  calc
    polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))) := h0
    _ ≤ Real.sqrt (((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := h23
    _ = Real.sqrt (((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
          have hpow3 :
              (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3
                =
              (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3 := by
            rw [hInfl]
          rw [hpow3]

/-- At `p = 1/2`: under stage domination for every coordinate, Walsh degree at most `d` for every
derivative, and `cubeInfluenceBool ≤ τ` for every coordinate, each
`polySplitBThirdMomentSup f (1/2) k ≤ √(9^d τ³)`. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  intro k
  have hbase :
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact polySplitBThirdMomentSup_le_of_stage_domination_and_cubeInfluence_half_lowDegree
      (n := n) (r := r) (f := f) (k := k) (d := d) (h_stage_dom := h_stage_dom k)
      (hdeg_deriv := hdeg_deriv k)
  have hcube_nonneg :
      0 ≤ MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold MultilinearPoly.cubeInfluenceBool
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
          (if k ∈ S then
            (Boolean.MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) S) ^ 2
          else 0) := by
      exact Finset.sum_nonneg (fun S _ => by split_ifs <;> positivity)
    exact mul_nonneg (by positivity) hsum_nonneg
  have hpow :
      (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3 ≤ τ ^ 3 := by
    exact pow_le_pow_left₀ hcube_nonneg (h_infl_le k) 3
  have hmul :
      ((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3
        ≤
      ((9 : ℝ) ^ d) * τ ^ 3 := by
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsqrt :
      Real.sqrt (((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)
        ≤
      Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact Real.sqrt_le_sqrt hmul
  exact hbase.trans hsqrt

/-- Under the hypotheses of
`polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_half_lowDegree`, the coordinate sum
of `polySplitBThirdMomentSup` is at most `n · √(9^d τ³)`. -/
lemma sum_polySplitBThirdMomentSup_le_uniform_of_stage_domination_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k)
      ≤ (n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  have hpoint :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
          ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ)
      h_stage_dom hdeg_deriv h_infl_le
  calc
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k)
        ≤ ∑ _k : Fin n, Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
          exact Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
          simp [Finset.sum_const, Fintype.card_fin, mul_comm]

/-- Under the same hypotheses, each stage term satisfies
`polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d τ³)` for `k ∉ s`. -/
lemma polySplitBStageThirdMoment_le_uniform_of_stage_domination_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ)
    (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) :
    polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
      ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  have hsup :
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact
      (polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_half_lowDegree
        (n := n) (r := r) (f := f) (d := d) (τ := τ)
        h_stage_dom hdeg_deriv h_infl_le) k
  calc
    polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k :=
          le_polySplitBThirdMomentSup (n := n) (r := r) (f := f)
            (p := (1 / 2 : ℝ)) (s := s) (k := k) hk
    _ ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := hsup

/-- At `p = 1/2`, `StageDomination` and Walsh degree at most `d` for every derivative give, at every
stage `s ∌ k`, `polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d · cubeInfluenceBool(…)³)`. -/
lemma stage_cubeInfluence_bound_of_stageDomination_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ)
    (hStage : StageDomination (n := n) (r := r) f (1 / 2 : ℝ))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  intro k s hk
  have hsupk :
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact polySplitBThirdMomentSup_le_of_stage_domination_and_cubeInfluence_half_lowDegree
      (n := n) (r := r) (f := f) (k := k) (d := d)
      (h_stage_dom := hStage k) (hdeg_deriv := hdeg_deriv k)
  calc
    polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k :=
          le_polySplitBThirdMomentSup (n := n) (r := r) (f := f)
            (p := (1 / 2 : ℝ)) (s := s) (k := k) hk
    _ ≤ Real.sqrt (((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := hsupk

/-- The bound of `stage_cubeInfluence_bound_of_stageDomination_half_lowDegree` with the cube
influence written as `cubeL2Sq (harmonicBoolDeriv f k)`
(`cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool`). -/
lemma stage_cubeL2_bound_of_stageDomination_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ)
    (hStage : StageDomination (n := n) (r := r) f (1 / 2 : ℝ))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := by
  intro k s hk
  have hStageCube :
      polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) :=
    stage_cubeInfluence_bound_of_stageDomination_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) hStage hdeg_deriv k s hk
  have hInfl :
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)
        = MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold harmonicBoolDeriv
    simpa using
      cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n (1 / 2 : ℝ)
        (by norm_num) (by norm_num) (harmonicExtensionBool (n := n) (r := r) f) k
  calc
    polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := hStageCube
    _ = Real.sqrt (((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := by
          rw [hInfl]

/-- At `p = 1/2`, stage bounds `polySplitBStageThirdMoment f (1/2) k s ≤
√(9^d · cubeL2Sq (harmonicBoolDeriv f k)³)` for all `k` and `s ∌ k` give the same bounds with
`cubeInfluenceBool(…)` in place of `cubeL2Sq (harmonicBoolDeriv f k)`; the two are equal. -/
lemma stage_cubeInfluence_bound_half_lowDegree_of_stage_cubeL2_bound
    (f : Slice n r → ℝ) (d : ℕ)
    (h_stage_cubeL2 :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3)) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  intro k s hk
  have hInfl :
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)
        = MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold harmonicBoolDeriv
    simpa using
      cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n (1 / 2 : ℝ)
        (by norm_num) (by norm_num) (harmonicExtensionBool (n := n) (r := r) f) k
  calc
    polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) :=
      h_stage_cubeL2 k s hk
    _ = Real.sqrt (((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
          rw [hInfl]

/-- Each stage term with `k ∉ s` is at most `polySplitBThirdMomentSup f p k`. -/
lemma polySplitBStageThirdMoment_le_sup
    (f : Slice n r → ℝ) (p : ℝ) (k : Fin n) (s : Finset (Fin n)) (hk : k ∉ s) :
    polySplitBStageThirdMoment (n := n) (r := r) f p k s
      ≤ polySplitBThirdMomentSup (n := n) (r := r) f p k := by
  exact le_polySplitBThirdMomentSup (n := n) (r := r) (f := f) (p := p) s k hk

/-- If `polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`, then
`StageDomination f p` holds. -/
lemma stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
    (f : Slice n r → ℝ) (p : ℝ)
    (hSup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k) :
    StageDomination (n := n) (r := r) f p := by
  intro k s hk
  calc
    polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤ polySplitBThirdMomentSup (n := n) (r := r) f p k :=
          polySplitBStageThirdMoment_le_sup (n := n) (r := r) (f := f) (p := p) (k := k) (s := s) hk
    _ ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k := hSup k

/-- `StageDomination f p` implies
`polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`. -/
lemma polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment_of_stageDomination
    (f : Slice n r → ℝ) (p : ℝ)
    (hStage : StageDomination (n := n) (r := r) f p) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k := by
  intro k
  exact polySplitBThirdMomentSup_le_of_stage_domination
    (n := n) (r := r) (f := f) (p := p) (k := k) (h_stage_dom := hStage k)

/-- `StageDomination f p` holds iff
`polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`. -/
lemma stageDomination_iff_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
    (f : Slice n r → ℝ) (p : ℝ) :
    StageDomination (n := n) (r := r) f p
      ↔
    (∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k) := by
  constructor
  · intro hStage
    exact polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment_of_stageDomination
      (n := n) (r := r) (f := f) (p := p) hStage
  · intro hSup
    exact stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) hSup

/-- For `0 < p < 1`, `StageDomination` and the cube `2 → 3` moment comparison give, at every stage
`s ∌ k`, `polySplitBStageThirdMoment f p k s ≤ √((p(1-p))^(-n) · cubeInfluenceBool(…)³)`. -/
lemma stage_cubeInfluence_bound_of_stageDomination
    (f : Slice n r → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hStage : StageDomination (n := n) (r := r) f p) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  intro k s hk
  have hstage :
      polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k :=
    hStage k s hk
  have h23 :
      harmonicBoolDerivThirdMoment (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := by
    simpa [harmonicBoolDerivThirdMoment] using
      (Invariance.FKMW.SimilarSlices.integral_cubeBool_abs_pow_three_le_const_mul_cubeL2Sq_three_halves
        (n := n) (p := p) hp0 hp1 (harmonicBoolDeriv (n := n) (r := r) f k))
  have hInfl :
      cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)
        = MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold harmonicBoolDeriv
    simpa using
      cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n p hp0 hp1
        (harmonicExtensionBool (n := n) (r := r) f) k
  calc
    polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k := hstage
    _ ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (cubeL2Sq n p (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := h23
    _ = Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
          simp [hInfl]

/-- The bound of `stage_cubeInfluence_bound_of_stageDomination`, from the equivalent hypothesis
`polySplitBThirdMomentSup ≤ harmonicBoolDerivThirdMoment` for every coordinate. -/
lemma stage_cubeInfluence_bound_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
    (f : Slice n r → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hSup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  have hStage : StageDomination (n := n) (r := r) f p := by
    exact stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) hSup
  exact stage_cubeInfluence_bound_of_stageDomination
    (n := n) (r := r) (f := f) (p := p) hp0 hp1 hStage

/-- For `0 < p < 1`, stage domination at coordinate `k` and `cubeInfluenceBool(…) k ≤ τ` give
`polySplitBThirdMomentSup f p k ≤ √((p(1-p))^(-n) τ³)`. -/
lemma polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le
    (f : Slice n r → ℝ) (p τ : ℝ) (k : Fin n)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h_stage_dom :
      ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)))
    (h_infl_le :
      MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    polySplitBThirdMomentSup (n := n) (r := r) f p k
      ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
  have hbase :
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) :=
    polySplitBThirdMomentSup_le_of_stage_domination_and_cubeInfluence
      (n := n) (r := r) (f := f) (p := p) (k := k) hp0 hp1 h_stage_dom
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hp1_pos
  have hpow_pos : 0 < (p * (1 - p)) ^ n := by exact pow_pos hpq_pos _
  have hconst_nonneg : 0 ≤ ((p * (1 - p)) ^ n)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt hpow_pos)
  have hcube_nonneg :
      0 ≤ MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold MultilinearPoly.cubeInfluenceBool
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
          (if k ∈ S then
            (Boolean.MultilinearPoly.cubeFourierCoeff n p
              (harmonicExtensionBool (n := n) (r := r) f) S) ^ 2
          else 0) := by
      exact Finset.sum_nonneg (fun S _ => by split_ifs <;> positivity)
    have hden_pos : 0 < p * (1 - p) := hpq_pos
    exact mul_nonneg (by positivity) hsum_nonneg
  have hpow :
      (MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3 ≤ τ ^ 3 := by
    exact pow_le_pow_left₀ hcube_nonneg h_infl_le 3
  have hmul :
      ((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3
        ≤
      ((p * (1 - p)) ^ n)⁻¹ * τ ^ 3 :=
    mul_le_mul_of_nonneg_left hpow hconst_nonneg
  have hsqrt :
      Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)
        ≤
      Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := Real.sqrt_le_sqrt hmul
  exact hbase.trans hsqrt

/-- The bound of `polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le` at
every coordinate, under the hypotheses for every coordinate. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_and_cubeInfluence_le
    (f : Slice n r → ℝ) (p τ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
  intro k
  exact polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le
    (n := n) (r := r) (f := f) (p := p) (τ := τ) (k := k)
    hp0 hp1 (h_stage_dom k) (h_infl_le k)

/-- For `0 < p < 1`: if every stage term satisfies
`polySplitBStageThirdMoment f p k s ≤ √((p(1-p))^(-n) · cubeInfluenceBool(…)³)` and every cube
influence is at most `τ`, then `polySplitBThirdMomentSup f p k ≤ √((p(1-p))^(-n) τ³)` for all
`k`. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound
    (f : Slice n r → ℝ) (p τ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
  intro k
  have hbase :
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact polySplitBThirdMomentSup_le_of_stage_uniform_bound
      (n := n) (r := r) (f := f) (p := p) (k := k)
      (B := Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
      (h_stage := h_stage_cube k)
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hp1_pos
  have hpow_pos : 0 < (p * (1 - p)) ^ n := by
    exact pow_pos hpq_pos n
  have hconst_nonneg : 0 ≤ ((p * (1 - p)) ^ n)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt hpow_pos)
  have hcube_nonneg :
      0 ≤ MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold MultilinearPoly.cubeInfluenceBool
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
          (if k ∈ S then
            (Boolean.MultilinearPoly.cubeFourierCoeff n p
              (harmonicExtensionBool (n := n) (r := r) f) S) ^ 2
          else 0) := by
      exact Finset.sum_nonneg (fun S _ => by split_ifs <;> positivity)
    exact mul_nonneg (by positivity) hsum_nonneg
  have hpow :
      (MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3 ≤ τ ^ 3 := by
    exact pow_le_pow_left₀ hcube_nonneg (h_infl_le k) 3
  have hmul :
      ((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3
        ≤
      ((p * (1 - p)) ^ n)⁻¹ * τ ^ 3 :=
    mul_le_mul_of_nonneg_left hpow hconst_nonneg
  have hsqrt :
      Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)
        ≤
      Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := Real.sqrt_le_sqrt hmul
  exact hbase.trans hsqrt

/-- The uniform bound `polySplitBThirdMomentSup f p k ≤ √((p(1-p))^(-n) τ³)` from
`polySplitBThirdMomentSup ≤ harmonicBoolDerivThirdMoment` and `cubeInfluenceBool ≤ τ` for every
coordinate. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_harmonicBoolDerivThirdMoment_and_cubeInfluence_le
    (f : Slice n r → ℝ) (p τ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hSup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
  have hStage : StageDomination (n := n) (r := r) f p := by
    exact stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) hSup
  exact polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_and_cubeInfluence_le
    (n := n) (r := r) (f := f) (p := p) (τ := τ)
    hp0 hp1 hStage h_infl_le

/-- For `0 < p < 1` and `a, b, τ ≥ 0`: stage domination, the affine comparison
`cubeInfluenceBool ≤ a · sliceInfluence + b`, and slice influences at most `τ` give
`polySplitBThirdMomentSup f p k ≤ √((p(1-p))^(-n) (aτ + b)³)` for every `k`. This is how small
slice influences control the Lindeberg error. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_and_sliceInfluence_transfer
    (f : Slice n r → ℝ) (p τ a b : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hτ_nonneg : 0 ≤ τ)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)))
    (h_cube_from_slice :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b)
    (h_slice_infl :
      ∀ k : Fin n, sliceInfluence (n := n) (r := r) f k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * (a * τ + b) ^ 3) := by
  have hτ'nonneg : 0 ≤ a * τ + b := by
    exact add_nonneg (mul_nonneg ha_nonneg hτ_nonneg) hb_nonneg
  intro k
  have h_infl_le :
      MultilinearPoly.cubeInfluenceBool n p
        (harmonicExtensionBool (n := n) (r := r) f) k ≤ a * τ + b := by
    calc
      MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b := h_cube_from_slice k
      _ ≤ a * τ + b := by
            gcongr
            exact h_slice_infl k
  exact polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le
    (n := n) (r := r) (f := f) (p := p) (τ := a * τ + b) (k := k)
    hp0 hp1 (h_stage_dom k) h_infl_le

/-- The bound of
`polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_and_sliceInfluence_transfer`, from
the equivalent hypothesis `polySplitBThirdMomentSup ≤ harmonicBoolDerivThirdMoment`. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_harmonicBoolDerivThirdMoment_and_sliceInfluence_transfer
    (f : Slice n r → ℝ) (p τ a b : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hτ_nonneg : 0 ≤ τ)
    (hSup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ harmonicBoolDerivThirdMoment (n := n) (r := r) f p k)
    (h_cube_from_slice :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b)
    (h_slice_infl :
      ∀ k : Fin n, sliceInfluence (n := n) (r := r) f k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * (a * τ + b) ^ 3) := by
  have hStage : StageDomination (n := n) (r := r) f p := by
    exact stageDomination_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
      (n := n) (r := r) (f := f) (p := p) hSup
  exact polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_and_sliceInfluence_transfer
    (n := n) (r := r) (f := f) (p := p) (τ := τ) (a := a) (b := b)
    hp0 hp1 ha_nonneg hb_nonneg hτ_nonneg hStage h_cube_from_slice h_slice_infl

/-- For `0 < p < 1` and `a, b, τ ≥ 0`: if every stage term is at most
`√((p(1-p))^(-n) · cubeInfluenceBool(…)³)`, `cubeInfluenceBool ≤ a · sliceInfluence + b`, and
slice influences are at most `τ`, then `polySplitBThirdMomentSup f p k ≤ √((p(1-p))^(-n) (aτ + b)³)`
for every `k`. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_and_sliceInfluence_transfer
    (f : Slice n r → ℝ) (p τ a b : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hτ_nonneg : 0 ≤ τ)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
    (h_cube_from_slice :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b)
    (h_slice_infl :
      ∀ k : Fin n, sliceInfluence (n := n) (r := r) f k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * (a * τ + b) ^ 3) := by
  have hτ'nonneg : 0 ≤ a * τ + b := by
    exact add_nonneg (mul_nonneg ha_nonneg hτ_nonneg) hb_nonneg
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ a * τ + b := by
    intro k
    calc
      MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k
          ≤ a * sliceInfluence (n := n) (r := r) f k + b := h_cube_from_slice k
      _ ≤ a * τ + b := by
            gcongr
            exact h_slice_infl k
  exact polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound
    (n := n) (r := r) (f := f) (p := p) (τ := a * τ + b)
    hp0 hp1 h_stage_cube h_infl_le

/-- For `0 < p < 1`, stage domination and `cubeInfluenceBool ≤ τ` for every coordinate give
`∑ₖ polySplitBThirdMomentSup f p k ≤ n · √((p(1-p))^(-n) τ³)`. -/
lemma sum_polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le
    (f : Slice n r → ℝ) (p τ : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k)
      ≤ (n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
  classical
  have hpoint :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
    intro k
    exact polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le
      (n := n) (r := r) (f := f) (p := p) (τ := τ) (k := k)
      hp0 hp1 (h_stage_dom k) (h_infl_le k)
  calc
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k)
        ≤ ∑ _k : Fin n, Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
          exact Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
          simp [Fintype.card_fin, Finset.card_univ, mul_comm]

/-- If `polySplitBThirdMomentSup` is uniformly bounded by `B`, then its coordinate sum is bounded
by `(n : ℝ) * B`. -/
lemma sum_polySplitBThirdMomentSup_le_of_uniform_bound
    (f : Slice n r → ℝ) (p B : ℝ)
    (hB : ∀ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k ≤ B) :
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k) ≤ (n : ℝ) * B := by
  calc
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k)
        ≤ ∑ _k : Fin n, B := by
          exact Finset.sum_le_sum (fun k _ => hB k)
    _ = (n : ℝ) * B := by
          simp [Fintype.card_fin, Finset.card_univ, mul_comm]

/-- The Lindeberg tail bound for `0 < p < 1` and `M ≥ 0`: under stage domination and
`cubeInfluenceBool ≤ τ` for every coordinate,
`∑ₖ (M/6) · polySplitBThirdMomentSup f p k · (1/√(p(1-p)) + 3)` is at most
`(M/6) · (1/√(p(1-p)) + 3) · n · √((p(1-p))^(-n) τ³)`. -/
lemma lindeberg_tail_sum_le_of_stage_domination_and_cubeInfluence_le
    (f : Slice n r → ℝ) (p τ M : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hM_nonneg : 0 ≤ M)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p)))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n p) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) p))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ) ∂(CubeMeasure.cubeBool n p)))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
        ((1 / Real.sqrt (p * (1 - p))) + 3))
      ≤
    (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
      ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) := by
  have hsum :=
    sum_polySplitBThirdMomentSup_le_uniform_of_stage_domination_and_cubeInfluence_le
      (n := n) (r := r) (f := f) (p := p) (τ := τ)
      hp0 hp1 h_stage_dom h_infl_le
  have hpref_nonneg : 0 ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
    have hpq_pos : 0 < p * (1 - p) := mul_pos hp0 hp1_pos
    have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hpq_pos
    have hconst_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p))) + 3 := by
      have h_inv_nonneg : 0 ≤ 1 / Real.sqrt (p * (1 - p)) := by positivity
      linarith
    have hM6_nonneg : 0 ≤ M / 6 := by
      have : 0 ≤ (6 : ℝ) := by norm_num
      exact div_nonneg hM_nonneg this
    exact mul_nonneg hM6_nonneg hconst_nonneg
  calc
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
        ((1 / Real.sqrt (p * (1 - p))) + 3))
        =
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
        (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k) := by
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
          ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum hpref_nonneg
    _ = (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3)) := by ring

/-- For `M ≥ 0`, if `polySplitBThirdMomentSup f p k ≤ B` for every `k`, then the Lindeberg tail
`∑ₖ (M/6) · polySplitBThirdMomentSup f p k · (1/√(p(1-p)) + 3)` is at most
`(M/6) · (1/√(p(1-p)) + 3) · n · B`. -/
lemma lindeberg_tail_sum_le_of_polySplitBThirdMomentSup_uniform
    (f : Slice n r → ℝ) (p M B : ℝ)
    (hM_nonneg : 0 ≤ M)
    (h_polySplitB_sup :
      ∀ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k ≤ B) :
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
        ((1 / Real.sqrt (p * (1 - p))) + 3))
      ≤
    (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * ((n : ℝ) * B) := by
  have hsum :
      (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k)
        ≤ (n : ℝ) * B :=
    sum_polySplitBThirdMomentSup_le_of_uniform_bound
      (n := n) (r := r) (f := f) (p := p) (B := B) h_polySplitB_sup
  have hpref_nonneg : 0 ≤ (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) := by
    have hconst_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p))) + 3 := by
      have h_inv_nonneg : 0 ≤ 1 / Real.sqrt (p * (1 - p)) := by positivity
      linarith
    have hM6_nonneg : 0 ≤ M / 6 := by
      exact div_nonneg hM_nonneg (by positivity : (0 : ℝ) ≤ 6)
    exact mul_nonneg hM6_nonneg hconst_nonneg
  calc
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f p k) *
        ((1 / Real.sqrt (p * (1 - p))) + 3))
        =
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3)) *
        (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f p k) := by
          simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3)) * ((n : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum hpref_nonneg
    _ = (M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) * ((n : ℝ) * B) := by ring

/-- The Lindeberg tail bound at `p = 1/2`, for `M ≥ 0`: under stage domination, Walsh degree at
most `d` for every derivative, and `cubeInfluenceBool ≤ τ` for every coordinate, the tail is at most
`(M/6) · (1/√(1/4) + 3) · n · √(9^d τ³)`. -/
lemma lindeberg_tail_sum_le_of_stage_domination_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ M : ℝ)
    (hM_nonneg : 0 ≤ M)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k) *
        ((1 / Real.sqrt (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))) + 3))
      ≤
    (M / 6) * ((1 / Real.sqrt (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))) + 3) *
      ((n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)) := by
  have h_sup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
          ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact polySplitBThirdMomentSup_le_uniform_all_of_stage_domination_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ)
      h_stage_dom hdeg_deriv h_infl_le
  exact lindeberg_tail_sum_le_of_polySplitBThirdMomentSup_uniform
    (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ)) (M := M)
    (B := Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)) hM_nonneg h_sup

/-- `lindeberg_tail_sum_le_of_stage_domination_half_lowDegree` with `1/√((1/2)(1-1/2)) + 3 = 5`:
the tail is at most `(M/6) · 5 · n · √(9^d τ³)`. -/
lemma lindeberg_tail_sum_le_of_stage_domination_half_lowDegree_closed
    (f : Slice n r → ℝ) (d : ℕ) (τ M : ℝ)
    (hM_nonneg : 0 ≤ M)
    (h_stage_dom :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        (∫ ω,
            (|Lindeberg.polySplitB
                (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                  (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
                (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (3 : ℕ))
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ x, |harmonicBoolDeriv (n := n) (r := r) f k x| ^ (3 : ℕ)
            ∂(CubeMeasure.cubeBool n (1 / 2 : ℝ))))
    (hdeg_deriv :
      ∀ k : Fin n, ∀ S : Finset (Fin n),
        d < S.card → Cube.fhat (harmonicBoolDeriv (n := n) (r := r) f k) S = 0)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k) * 5)
      ≤
    (M / 6) * 5 * ((n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)) := by
  have hmain :=
    lindeberg_tail_sum_le_of_stage_domination_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ) (M := M)
      hM_nonneg h_stage_dom hdeg_deriv h_infl_le
  have hfive :
      ((Real.sqrt (1 - (2⁻¹ : ℝ)))⁻¹ * Real.sqrt 2 + 3) = 5 := by
    norm_num
  simpa [hfive] using hmain

/-- At `p = 1/2`: if every stage term satisfies
`polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d · cubeInfluenceBool(…)³)` and every cube
influence is at most `τ`, then `polySplitBThirdMomentSup f (1/2) k ≤ √(9^d τ³)` for
all `k`. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  intro k
  have hsupk :
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) *
            (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact polySplitBThirdMomentSup_le_of_stage_uniform_bound
      (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ)) (k := k)
      (B := Real.sqrt (((9 : ℝ) ^ d) *
        (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
      (h_stage := h_stage_cube k)
  have hcube_nonneg :
      0 ≤ MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k := by
    unfold MultilinearPoly.cubeInfluenceBool
    have hsum_nonneg :
        0 ≤ ∑ S : Finset (Fin n),
          (if k ∈ S then
            (Boolean.MultilinearPoly.cubeFourierCoeff n (1 / 2 : ℝ)
              (harmonicExtensionBool (n := n) (r := r) f) S) ^ 2
          else 0) := by
      exact Finset.sum_nonneg (fun S _ => by split_ifs <;> positivity)
    exact mul_nonneg (by positivity) hsum_nonneg
  have hpow :
      (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3 ≤ τ ^ 3 := by
    exact pow_le_pow_left₀ hcube_nonneg (h_infl_le k) 3
  have hmul :
      ((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3
        ≤
      ((9 : ℝ) ^ d) * τ ^ 3 := by
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsqrt :
      Real.sqrt (((9 : ℝ) ^ d) *
          (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
            (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)
        ≤
      Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact Real.sqrt_le_sqrt hmul
  exact hsupk.trans hsqrt

/-- The bound of
`polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree`, from stage
bounds stated with `cubeL2Sq (harmonicBoolDeriv f k)` in place of the cube influence. -/
lemma polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeL2_bound_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (h_stage_cubeL2 :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  have h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact stage_cubeInfluence_bound_half_lowDegree_of_stage_cubeL2_bound
      (n := n) (r := r) (f := f) (d := d) h_stage_cubeL2
  exact polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree
    (n := n) (r := r) (f := f) (d := d) (τ := τ)
    h_stage_cube h_infl_le

/-- Under the hypotheses of
`polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree`,
`∑ₖ polySplitBThirdMomentSup f (1/2) k ≤ n · √(9^d τ³)`. -/
lemma sum_polySplitBThirdMomentSup_le_uniform_of_stage_cubeInfluence_bound_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k)
      ≤ (n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  have hpoint :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
          ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ)
      h_stage_cube h_infl_le
  calc
    (∑ k : Fin n, polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k)
        ≤ ∑ _k : Fin n, Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
          exact Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
          simp [Finset.sum_const, Fintype.card_fin, mul_comm]

/-- The Lindeberg tail bound at `p = 1/2`, for `M ≥ 0`, from stage bounds
`polySplitBStageThirdMoment f (1/2) k s ≤ √(9^d · cubeInfluenceBool(…)³)` and
`cubeInfluenceBool ≤ τ`: the tail is at most `(M/6) · (1/√(1/4) + 3) · n · √(9^d τ³)`. -/
lemma lindeberg_tail_sum_le_of_stage_cubeInfluence_bound_half_lowDegree
    (f : Slice n r → ℝ) (d : ℕ) (τ M : ℝ)
    (hM_nonneg : 0 ≤ M)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k) *
        ((1 / Real.sqrt (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))) + 3))
      ≤
    (M / 6) * ((1 / Real.sqrt (((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))) + 3) *
      ((n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)) := by
  have h_sup :
      ∀ k : Fin n,
        polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
          ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
    exact polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ)
      h_stage_cube h_infl_le
  exact lindeberg_tail_sum_le_of_polySplitBThirdMomentSup_uniform
    (n := n) (r := r) (f := f) (p := (1 / 2 : ℝ)) (M := M)
    (B := Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)) hM_nonneg h_sup

/-- `lindeberg_tail_sum_le_of_stage_cubeInfluence_bound_half_lowDegree` with
`1/√((1/2)(1-1/2)) + 3 = 5`: the tail is at most `(M/6) · 5 · n · √(9^d τ³)`. -/
lemma lindeberg_tail_sum_le_of_stage_cubeInfluence_bound_half_lowDegree_closed
    (f : Slice n r → ℝ) (d : ℕ) (τ M : ℝ)
    (hM_nonneg : 0 ≤ M)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3))
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    (∑ k : Fin n,
      (M / 6) * (polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k) * 5)
      ≤
    (M / 6) * 5 * ((n : ℝ) * Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3)) := by
  have hmain :=
    lindeberg_tail_sum_le_of_stage_cubeInfluence_bound_half_lowDegree
      (n := n) (r := r) (f := f) (d := d) (τ := τ) (M := M)
      hM_nonneg h_stage_cube h_infl_le
  have hfive :
      ((Real.sqrt (1 - (2⁻¹ : ℝ)))⁻¹ * Real.sqrt 2 + 3) = 5 := by
    norm_num
  simpa [hfive] using hmain

end CubeGaussian

end Invariance.FKMW
