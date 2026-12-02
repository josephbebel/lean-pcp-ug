import Slice.Johnson.LayerEnergy
import Slice.Fourier.EdegDimension
import Slice.Fourier.DegreeOne.CoeffRep
import Probability.Average.Lemmas

/-!
# Energy beyond the coordinate profile

The profile term is precisely the energy of the degree-one projection.
Subtracting it leaves the energy carried by degrees at least two.
-/

namespace Slice

open scoped BigOperators
open Fourier SpectralUtils

variable {n r : ℕ}

/-- Remove the mean and the centered coordinate projection. -/
noncomputable def profileResidual (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => f S - degree1Projection f S - mean f

theorem degreeProj_one_eq_zero_of_centered_orthogonal (hr : 0 < r) (hrn : r < n)
    (g : Slice n r → ℝ) (horth : ∀ i, l2Inner g (centeredCoordIndicator i) = 0) :
    degreeProj 1 g = 0 := by
  have hmin : 1 ≤ min r (n - r) := le_min (by omega) (by omega)
  have hdeg : 1 ≤ maxDeg n r := hmin
  have hmem := degreeProj_mem_Edeg hr hrn 1 hdeg g
  rw [Edeg_one_eq_degreeSubspace_spectral n r hr hrn hmin] at hmem
  obtain ⟨c, hc⟩ := degreeSubspace_one_coeff_rep n r (degreeProj 1 g) hmem
  have hzero : l2Inner g (degreeProj 1 g) = 0 := by
    rw [hc]
    unfold l2Inner Probability.avg
    simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (g _) (c _), mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Finset.sum_div, mul_div_assoc]
    change ∑ i, c i * l2Inner g (centeredCoordIndicator i) = 0
    simp only [horth, mul_zero, Finset.sum_const_zero]
  rw [l2Inner_degreeProj_right hr hrn 1 hdeg g g] at hzero
  exact funext ((l2NormSq_eq_zero_iff hrn.le _).mp hzero)

/-- The Gram-matrix projection onto centered coordinates is the degree-one
projection from the Johnson spectrum. -/
theorem degreeProj_one_eq_coordinateProjection (hr : 1 < r) (hrn : r < n)
    (f : Slice n r → ℝ) : degreeProj 1 f = degree1Projection f := by
  have hr0 : 0 < r := by omega
  have hmin : 1 ≤ min r (n - r) := le_min (by omega) (by omega)
  have hmem : degree1Projection f ∈ Edeg n r 1 := by
    rw [Edeg_one_eq_degreeSubspace_spectral n r hr0 hrn hmin, degreeSubspace_one_eq]
    obtain ⟨c, hc⟩ := degree1_in_span f
    rw [show degree1Projection f = ∑ i, c i • centeredCoordIndicator i by
      funext S
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc S]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  have hfixed := (degreeProj_as_projection hr0 hrn hmin f).2 _ hmem
  have hzero : degreeProj 1 (f - degree1Projection f) = 0 :=
    degreeProj_one_eq_zero_of_centered_orthogonal hr0 hrn _ (proj_orth hr hrn f)
  rw [show degreeProj 1 (f - degree1Projection f) =
    degreeProj 1 f - degreeProj 1 (degree1Projection f) from map_sub _ _ _,
    hfixed, sub_eq_zero] at hzero
  exact hzero

theorem degreeProj_zero_profileResidual (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    degreeProj 0 (profileResidual f) = 0 := by
  rw [degreeProj_zero_eq_avg hr hrn]
  have : Nonempty (Slice n r) := Fintype.card_pos_iff.mp (card_slice_pos hrn.le)
  unfold profileResidual
  rw [Probability.avg_sub, Probability.avg_sub, Probability.avg_const]
  change (fun _ : Slice n r => mean f - mean (degree1Projection f) - mean f) = 0
  rw [degree1_orthogonal_to_constants hr hrn.le f, sub_zero, sub_self]
  rfl

theorem degreeProj_one_profileResidual (hr : 1 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    degreeProj 1 (profileResidual f) = 0 := by
  apply degreeProj_one_eq_zero_of_centered_orthogonal (by omega) hrn
  intro i
  have h := proj_orth hr hrn f i
  change l2Inner (fun S => (f S - degree1Projection f S) - mean f) (centeredCoordIndicator i) = 0
  rw [l2Inner_sub_left, h]
  have hconst : l2Inner (fun _ : Slice n r => mean f) (centeredCoordIndicator i) = 0 := by
    unfold l2Inner Probability.avg
    rw [← Finset.mul_sum, mul_div_assoc]
    change mean f * mean (centeredCoordIndicator i) = 0
    rw [mean_centeredCoordIndicator (by omega : 0 < r) hrn.le, mul_zero]
  rw [hconst, sub_zero]

/-- The deficit in the profile lower bound is the energy of the residual. -/
theorem energy_eq_profile_add_residual (hr : 1 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    energy f = ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * profileVariance f +
      energy (profileResidual f) := by
  have hres : energy (fun S => f S - degree1Projection f S) = energy (profileResidual f) := by
    unfold profileResidual
    simp only [sub_eq_add_neg]
    exact (energy_add_const (by omega : 0 < r) hrn
      (fun S => f S + -(degree1Projection f S)) (-mean f)).symm
  have hcoeff :
      ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) *
        ((n : ℝ) ^ 2 * (n - r : ℝ) / ((r : ℝ) * (n - 1 : ℝ))) = spectralGap n r := by
    have hn : (n : ℝ) ≠ 0 := n_cast_ne_zero (by omega)
    have hr' : (r : ℝ) ≠ 0 := m_cast_ne_zero (by omega)
    have hnr : (0 : ℝ) < n - r := n_sub_m_cast_pos hrn
    have h1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      linarith
    unfold spectralGap
    field_simp [hn, hr', hnr.ne', h1]
  rw [energy_degree_decomposition hr hrn f,
    energy_of_span_centeredCoord hr hrn _ (degree1_in_span f), hres,
    profileVariance_eq_l2norm_degree1 hr hrn f, ← mul_assoc, hcoeff]

/-- The deficit controls the squared L² distance to mean plus degree one, with the
degree-two eigenvalue gap. -/
theorem profile_residual_bound (hr : 1 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    (2 * ((n : ℝ) - 1) / ((r : ℝ) * (n - r : ℝ))) * l2NormSq (profileResidual f) ≤
      energy f - ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * profileVariance f := by
  have h := layerGap_mul_l2NormSq_le_energy (by omega : 0 < r) hrn 2 (profileResidual f)
    (fun s hs => by
      interval_cases s
      · exact degreeProj_zero_profileResidual (by omega) hrn f
      · exact degreeProj_one_profileResidual hr hrn f)
  rw [show 1 - lambdaDeg n r 2 = 2 * ((n : ℝ) - 1) / ((r : ℝ) * (n - r : ℝ)) by
    unfold lambdaDeg
    push_cast
    ring] at h
  rw [energy_eq_profile_add_residual hr hrn f, add_sub_cancel_left]
  exact h

/-- Equality in the profile inequality holds exactly for affine coordinate functions. -/
theorem energy_eq_profile_iff (hr : 1 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    energy f = ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * profileVariance f ↔
      ∃ c : Fin n → ℝ, ∀ S, f S = mean f + ∑ i, c i * centeredCoordIndicator i S := by
  constructor
  · intro h
    have hbound := profile_residual_bound hr hrn f
    rw [h, sub_self] at hbound
    have hgap : 0 < 2 * ((n : ℝ) - 1) / ((r : ℝ) * (n - r : ℝ)) := by
      have hnr : (0 : ℝ) < n - r := n_sub_m_cast_pos hrn
      have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hrp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      positivity
    have hzero := (l2NormSq_eq_zero_iff hrn.le _).mp
      ((nonpos_of_mul_nonpos_right hbound hgap).antisymm (l2NormSq_nonneg _))
    obtain ⟨c, hc⟩ := degree1_in_span f
    refine ⟨c, fun S => ?_⟩
    have hs := hzero S
    unfold profileResidual at hs
    rw [← hc S]
    linarith
  · exact profileEquality_degree1 hr hrn f

/-- The degree-two coefficient in the residual bound is attained whenever
the degree-two eigenspace exists. -/
theorem exists_profile_residual_bound_eq (hrn : r < n) (hdeg : 2 ≤ maxDeg n r) :
    ∃ f : Slice n r → ℝ, f ≠ 0 ∧ profileResidual f = f ∧
      (1 - lambdaDeg n r 2) * l2NormSq (profileResidual f) =
        energy f - ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * profileVariance f := by
  have hr : 1 < r := lt_of_lt_of_le (by decide) (hdeg.trans (min_le_left _ _))
  have hr0 : 0 < r := by omega
  obtain ⟨f, hne, hzero, henergy⟩ := exists_energy_eq_layerGap_mul_l2NormSq hr0 hrn 2 hdeg
  have hproj : degree1Projection f = 0 := by
    rw [← degreeProj_one_eq_coordinateProjection hr hrn, hzero 1 (by decide)]
  have hf0 := hzero 0 (by decide)
  rw [degreeProj_zero_eq_avg hr0 hrn] at hf0
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp (card_slice_pos hrn.le)
  have hmean : mean f = 0 := congrFun hf0 S
  have hres : profileResidual f = f := by
    funext T
    simp only [profileResidual, hmean, hproj, Pi.zero_apply, sub_zero]
  refine ⟨f, hne, hres, ?_⟩
  rw [energy_eq_profile_add_residual hr hrn, add_sub_cancel_left, hres, henergy]

end Slice
