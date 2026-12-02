import Invariance.FKMW.PolySplit.CubeL2FromFourth
import Invariance.FKMW.PolySplit.Fourth.BoundHalf
import Invariance.FKMW.PolySplit.IntegrabilityHalf
import Invariance.FKMW.PolySplit.SquareBridgeHalf
open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean Slice

variable {n r : ℕ}

/-!
# Third moments of `polySplitB` along the Lindeberg hybrids, `p = 1/2`

The balanced case of `Invariance.FKMW.PolySplit.ThirdMomentGeneralP`: at every Lindeberg hybrid `s`
(coordinates in `s` Gaussian, the others standardized unbiased bits) with `k ∉ s`, the third
absolute moment of `polySplitB` at coordinate `k` is at most
`√(9^d · cubeL2Sq(harmonicBoolDeriv f k)³)` when `f` has degree at most `d`
(`stage_cubeL2_bound_half_lowDegree`). The proof combines
1) the fourth-moment bound `∫ |u|⁴ ≤ 9^d · cubeL2Sq(harmonicBoolDeriv f k)²`,
2) the second-moment identity `∫ |u|² = (1/4) · cubeL2Sq(harmonicBoolDeriv f k)`, and
3) Cauchy–Schwarz: `(∫ |u|³)² ≤ (∫ |u|²)(∫ |u|⁴)`.

The final lemma turns this into a bound uniform over hybrids under a cube-influence bound `τ`.
-/

/-- At every hybrid `s`, the second moment of `polySplitB` at coordinate `k` (for `p = 1/2`) is at
most `cubeL2Sq(harmonicBoolDeriv f k)`; it equals a quarter of it. -/
lemma stage_polySplitB_abs_pow_two_le_cubeL2Sq_harmonicBoolDeriv_half
    (f : Slice n r → ℝ) (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
      |Lindeberg.polySplitB
        (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
        (fun i => LindebergTelescope.replaceOn
          (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ)))
      ≤
    cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
  have hId :=
    integral_polySplitB_abs_pow_two_replaceOn_half_eq_quarter_cubeL2_harmonicBoolDeriv
      (n := n) (r := r) (f := f) (k := k) (s := s)
  have hnonneg :
      0 ≤ cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
    unfold cubeL2Sq
    have : 0 ≤ ∑ x : Fin n → Bool,
        (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) *
          MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x := by
      refine Finset.sum_nonneg ?_
      intro x hx
      have hw : 0 ≤ MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x :=
        cubeWeight_nonneg n (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
      have hs : 0 ≤ (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by positivity
      exact mul_nonneg hs hw
    exact this
  -- Use the identity `I2 = (1/4) * cubeL2Sq` and the trivial bound `(1/4)*A ≤ A`.
  have hquarter : (1 / 4 : ℝ) * cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)
      ≤ cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
    nlinarith [hnonneg]
  calc
    (∫ ω : Ω n,
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i => LindebergTelescope.replaceOn
            (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (1 / 4 : ℝ) *
        cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := hId
    _ ≤ cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := hquarter

/-- For `f` of degree at most `d` and `p = 1/2`, at every hybrid `s` the fourth moment of
`polySplitB` at coordinate `k` is at most `9^d · cubeL2Sq(harmonicBoolDeriv f k)²`. -/
lemma stage_polySplitB_abs_pow_four_le_pow9_degree_mul_cubeL2Sq_sq_harmonicBoolDeriv_half_lowDegree
    [inst : DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |Lindeberg.polySplitB
          (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
            (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
          (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      ≤
    ((9 : ℝ) ^ d) *
      (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
  classical
  have hinst : inst = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- The fourth-moment bound with the cube `L²` term of the polynomial evaluated on bits.
  have hbase :=
    stage_polySplitB_abs_pow_four_le_pow9_degree_mul_cubeL2Sq_sq
      (n := n) (r := r) (d := d) (f := f) (hd := hd) (hdeg := hdeg) (k := k) (s := s)
  -- Convert the cube-L2 term to `harmonicBoolDeriv` (it introduces a `1/4` factor),
  -- then drop that factor for a weaker but cleaner inequality.
  have hcube :
      cubeL2Sq n (1 / 2 : ℝ)
          (evalOnStdBoolHalf (n := n)
            (discreteDerivativePoly
              (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k))
        =
      (1 / 4 : ℝ) *
        cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
    simpa using
      cubeL2Sq_evalOnStdBoolHalf_discreteDerivative_scaled_harmonicExtension_eq_quarter_harmonicBoolDeriv
        (n := n) (r := r) (f := f) (k := k)
  have hnonneg :
      0 ≤ cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
    unfold cubeL2Sq
    have : 0 ≤ ∑ x : Fin n → Bool,
        (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) *
          MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x := by
      refine Finset.sum_nonneg ?_
      intro x hx
      have hw : 0 ≤ MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x :=
        cubeWeight_nonneg n (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
      have hs : 0 ≤ (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by positivity
      exact mul_nonneg hs hw
    exact this
  have hdrop :
      (cubeL2Sq n (1 / 2 : ℝ)
          (evalOnStdBoolHalf (n := n)
            (discreteDerivativePoly
              (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k))) ^ (2 : ℕ)
        ≤
      (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
    -- `((1/4) * A)^2 ≤ A^2` for `A ≥ 0`.
    rw [hcube]
    nlinarith [hnonneg]
  exact le_trans hbase (by
    refine mul_le_mul_of_nonneg_left hdrop ?_
    positivity)

/-- For `f` of degree at most `d` and `p = 1/2`, at every hybrid `s` with `k ∉ s` the third absolute
moment of `polySplitB` at coordinate `k` is at most
`√(9^d · cubeL2Sq(harmonicBoolDeriv f k)³)`. -/
lemma stage_cubeL2_bound_half_lowDegree
    [inst : DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
        ≤
      Real.sqrt (((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ)
            (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
  have hinst : inst = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  intro k s hk
  have h_stage_pack := polySplitB_stage_meas_abs2_abs4_half (n := n) (r := r) (f := f)
  have h_stage_meas := h_stage_pack.1
  have h_stage_abs2_int := h_stage_pack.2.1
  have h_stage_abs4_int := h_stage_pack.2.2
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let B : Ω n → ℝ := fun ω =>
    Lindeberg.polySplitB
      (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
        (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
      (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
  have h23_sq :
      ((∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
        ≤
      (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
        (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    exact integral_abs_pow_three_sq_le_mul_integral_abs_pow_two_integral_abs_pow_four
      (μ := μΩ (n := n) (1 / 2 : ℝ))
      (u := B)
      (h_stage_meas k s hk) (h_stage_abs2_int k s hk) (h_stage_abs4_int k s hk)
  have hI4 :
      (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) := by
    have hbase :
        (∫ ω : Ω n,
            |Lindeberg.polySplitB
              (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
                (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
              (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ) :=
      stage_polySplitB_abs_pow_four_le_pow9_degree_mul_cubeL2Sq_sq_harmonicBoolDeriv_half_lowDegree
        (n := n) (r := r) (f := f) (d := d) hd hdeg k s
    simpa [B] using hbase
  have hI2 :
      (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) := by
    have hbase :
        (∫ ω : Ω n,
          |Lindeberg.polySplitB
            (MultilinearPoly.scaleByCard (Real.sqrt ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
              (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f))) k
            (fun i => LindebergTelescope.replaceOn
              (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤ cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k) :=
      stage_polySplitB_abs_pow_two_le_cubeL2Sq_harmonicBoolDeriv_half
        (n := n) (r := r) (f := f) (k := k) (s := s)
    simpa [B] using hbase
  have hsq :
      ((∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
        ≤
      ((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
    calc
      ((∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ))
          ≤
        (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
          (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := h23_sq
      _ ≤
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) *
          (((9 : ℝ) ^ d) *
            (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
            have hnonneg :
                0 ≤ (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
              refine MeasureTheory.integral_nonneg ?_
              intro ω
              positivity
            have hstep : (∫ ω : Ω n, |B ω| ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
                (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  ≤
                (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) *
                  (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
              exact mul_le_mul_of_nonneg_right hI2 hnonneg
            have hstep2 : (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) *
                  (∫ ω : Ω n, |B ω| ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                    ≤
                (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) *
                  (((9 : ℝ) ^ d) *
                    (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (2 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left hI4 (by
                -- cubeL2Sq is nonnegative
                unfold cubeL2Sq
                have : 0 ≤ ∑ x : Fin n → Bool,
                    (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) *
                      MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x := by
                  refine Finset.sum_nonneg ?_
                  intro x hx
                  have hw : 0 ≤ MultilinearPoly.cubeWeight n (1 / 2 : ℝ) x :=
                    cubeWeight_nonneg n (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) x
                  have hs : 0 ≤ (harmonicBoolDeriv (n := n) (r := r) f k x) ^ (2 : ℕ) := by
                    positivity
                  exact mul_nonneg hs hw
                exact this)
            exact le_trans hstep hstep2
      _ =
        ((9 : ℝ) ^ d) *
          (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ) := by
            ring
  have hnonneg :
      0 ≤ (∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hroot :
      (∫ ω : Ω n, |B ω| ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
        ≤
      Real.sqrt (((9 : ℝ) ^ d) *
        (cubeL2Sq n (1 / 2 : ℝ) (harmonicBoolDeriv (n := n) (r := r) f k)) ^ (3 : ℕ)) := by
    exact Real.le_sqrt_of_sq_le (by simpa [pow_two] using hsq)
  simpa [polySplitBStageThirdMoment, B] using hroot

/-- **Uniform third-moment bound for `p = 1/2`.** If `f` has degree at most `d` and every cube
influence of its Boolean harmonic extension is at most `τ`, then for every coordinate `k` the
maximum over hybrids `polySplitBThirdMomentSup f (1/2) k` is at most `√(9^d · τ³)`. Unlike the
forms in `Invariance.FKMW.Influence.CoarseTransfer`, no `StageDomination` hypothesis is needed. -/
lemma lowDegree_lowInfluence_implies_polySplitBThirdMomentSup_half
    [inst : DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (d : ℕ) (τ : ℝ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ) :
    ∀ k : Fin n,
      polySplitBThirdMomentSup (n := n) (r := r) f (1 / 2 : ℝ) k
        ≤ Real.sqrt (((9 : ℝ) ^ d) * τ ^ 3) := by
  classical
  have hinst' : inst = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst'
  have h_stage_cubeL2 :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        polySplitBStageThirdMoment (n := n) (r := r) f (1 / 2 : ℝ) k s
          ≤ Real.sqrt (((9 : ℝ) ^ d) *
              (cubeL2Sq n (1 / 2 : ℝ)
                (harmonicBoolDeriv (n := n) (r := r) f k)) ^ 3) := by
    exact stage_cubeL2_bound_half_lowDegree (n := n) (r := r) (f := f) (d := d) hd hdeg
  exact polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeL2_bound_half_lowDegree
    (n := n) (r := r) (f := f) (d := d) (τ := τ) h_stage_cubeL2 h_infl_le

end CubeGaussian

end

end Invariance.FKMW
