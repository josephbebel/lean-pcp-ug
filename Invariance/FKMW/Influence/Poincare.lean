import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import ForMathlib.Data.Nat.DescFactorialRatio
import Boolean.Cube.BernoulliParam
import ForMathlib.Data.Nat.ChooseDescFactorial
import ForMathlib.Algebra.Order.WeightedDeviation
import Slice.Harmonic.CharacterNorm.Weights
import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Boolean.Cube.MonomialCoeff
import Boolean.Cube.Influence
import Invariance.FKMW.Influence.YoungCoeffBridge
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.CubeGaussian.Smooth
import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup
import Invariance.FKMW.CubeGaussian.Telescoped
import Invariance.FKMW.CubeGaussian.Main
import Invariance.FKMW.Smooth.SliceRaw
import Invariance.FKMW.Lipschitz.Centering
import Invariance.FKMW.Lipschitz.ToSmooth
import Invariance.FKMW.Lipschitz.Mollify
import Invariance.FKMW.Truncation.Lipschitz
import Invariance.FKMW.Truncation.LipschitzError
import Boolean.Cube.JuntaCoeff
import Invariance.FKMW.PolySplit.ThirdMomentBridge
import Invariance.FKMW.PolySplit.CubeL2FromFourthCore
import Invariance.FKMW.PolySplit.Fourth.BoundHalf
import Invariance.FKMW.PolySplit.IntegrabilityHalf
import Invariance.FKMW.PolySplit.SquareBridgeHalf
import Invariance.FKMW.PolySplit.ThirdMomentHalf
import Invariance.FKMW.PolySplit.ThirdMomentGeneralP
import Invariance.FKMW.Cutoff.SliceMixture
import Invariance.FKMW.Cutoff.Bump
import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.Cutoff.MixtureBound
import Invariance.FKMW.Cutoff.RatioBound
import Invariance.FKMW.Cutoff.Mass.LowerBound
import Invariance.FKMW.Cutoff.Mass.Positivity
import Invariance.FKMW.Wiring
open Finset

namespace Invariance.FKMW
open Probability Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-!
# Poincaré inequalities on the slice

The two Poincaré inequalities for the slice used by Filmus, Kindler, Mossel and Wimmer
(Section 3.2, citing Lemma 5.6 of Filmus, *An orthogonal basis for functions over a slice of the
Boolean hypercube*): `Var[f] ≤ Inf^s[f]` for every `f`, and
`Inf^s[f] ≤ 4d · Var[f]` when all Johnson degrees of `f` above `d` vanish. Both follow from the
spectral decomposition of the total slice influence.
-/

/-! ### Poincaré Inequality and Influence Bounds -/

/-- **Poincaré inequality for the slice** (lower bound). For `0 < r < n` and every `f` on the
slice `Ω(n, r)`, `Var[f] ≤ Inf^s[f]`, where `Inf^s[f] = ∑ᵢ Inf^s_i[f]` is the total slice influence.

Reference: Filmus–Kindler–Mossel–Wimmer, Section 3.2, citing Lemma 5.6 of Filmus. -/
lemma poincare_slice_lower {n r : ℕ} (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    avg (fun S => f S ^ 2) - (avg f)^2 ≤ ∑ i : Fin n, sliceInfluence f i := by
  -- `slice_parseval`: `avg(f²) = (avg f)² + ∑_{1 ≤ d ≤ min r (n-r)} ‖f^{=d}‖²`.
  have h_parseval := slice_parseval hr hrn f

  -- `total_slice_influence_spectral`: `∑ᵢ Inf^s_i[f] = ∑_d 4λ_d ‖f^{=d}‖²` with
  -- `λ_d = d(1 - (d-1)/n)`.
  have h_spectral := total_slice_influence_spectral hr hrn f

  -- Since `λ_0 = 0` and `λ_d ≥ 1` for `d ≥ 1` (`eigenval_ge_one`), compare term by term.

  rw [h_parseval]
  simp only [add_sub_cancel_left]

  rw [h_spectral]


  -- Convert Icc 1 (min r (n-r)) to range (min r (n-r) + 1) minus {0}
  have h_range_eq : Finset.Icc 1 (min r (n - r)) =
      Finset.range (min r (n - r) + 1) \ {0} := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
    omega

  rw [h_range_eq]

  -- The `d = 0` term on the right vanishes.
  have h_mem0 : 0 ∈ Finset.range (min r (n - r) + 1) := Finset.mem_range.mpr (by omega)
  have h_split :
      (∑ x ∈ Finset.range (min r (n - r) + 1),
          (4 : ℝ) * ((x : ℝ) * (1 - (x - 1) / n)) * avg (fun S => (degreeProj x f S)^2)) =
        (∑ x ∈ Finset.range (min r (n - r) + 1) \ {0},
          (4 : ℝ) * ((x : ℝ) * (1 - (x - 1) / n)) * avg (fun S => (degreeProj x f S)^2)) +
          (4 : ℝ) * ((0 : ℝ) * (1 - ((0 : ℕ) - 1) / n)) * avg (fun S => (degreeProj 0 f S)^2) := by
    simp
  rw [h_split]
  have h0 :
      (4 : ℝ) * ((0 : ℝ) * (1 - ((0 : ℕ) - 1) / n)) * avg (fun S => (degreeProj 0 f S)^2) = 0 := by
    simp
  rw [h0, add_zero]

  apply Finset.sum_le_sum
  intro d hd
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hd

  have hd_pos : 1 ≤ d := by omega
  have hd_le_n : d ≤ n := by
    have : d < min r (n - r) + 1 := hd.1
    have h1 : min r (n - r) ≤ n - r := Nat.min_le_right r (n - r)
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
    have h2 : n - r < n := Nat.sub_lt hn_pos hr
    omega

  have h_eigenval_ge : (1 : ℝ) ≤ (d : ℝ) * (1 - (d - 1) / n) :=
    eigenval_ge_one d hd_pos hd_le_n
  have h_eigenval_ge' : (1 : ℝ) ≤ (4 : ℝ) * ((d : ℝ) * (1 - (d - 1) / n)) := by
    nlinarith [h_eigenval_ge]

  have h_proj_nonneg : 0 ≤ avg (fun S => (degreeProj d f S)^2) := by
    have : Nonempty (Slice n r) := by
      refine ⟨⟨Finset.image (Fin.castLE (le_of_lt hrn)) (Finset.univ : Finset (Fin r)), ?_⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective (le_of_lt hrn))]
      simp only [Finset.card_univ, Fintype.card_fin]
    apply avg_nonneg
    intro S
    exact sq_nonneg _

  calc avg (fun S => (degreeProj d f S)^2)
      = 1 * avg (fun S => (degreeProj d f S)^2) := by ring
    _ ≤ (4 : ℝ) * ((d : ℝ) * (1 - (d - 1) / n)) * avg (fun S => (degreeProj d f S)^2) := by
        apply mul_le_mul_of_nonneg_right h_eigenval_ge' h_proj_nonneg

/-- **Poincaré inequality for the slice** (upper bound). For `0 < r < n` and `f` on the slice
`Ω(n, r)` whose Johnson degree components above `d` vanish, `Inf^s[f] ≤ 4d · Var[f]`.

Reference: Filmus–Kindler–Mossel–Wimmer, Section 3.2, citing Lemma 5.6 of Filmus. -/
lemma poincare_slice_upper {n r : ℕ}
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∑ i : Fin n, sliceInfluence f i ≤ (4 : ℝ) * d * (avg (fun S => f S ^ 2) - (avg f)^2) := by
  -- By `total_slice_influence_spectral`, `Inf^s[f] = ∑_{s ≥ 1} 4s(1 - (s-1)/n) ‖f^{=s}‖²`; each
  -- term is at most `4d ‖f^{=s}‖²` when `s ≤ d` and is zero when `s > d`.
  classical
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (le_of_lt hrn)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn_pos)
  -- The spectral identity for the total influence.
  have h_spectral := total_slice_influence_spectral (n := n) (r := r) hr hrn f
  -- The variance via `slice_parseval`.
  have h_parseval := slice_parseval (n := n) (r := r) hr hrn f
  have h_var :
      avg (fun S => f S ^ 2) - (avg f)^2 =
        ∑ s ∈ Finset.Icc 1 (min r (n - r)), avg (fun S => (degreeProj s f S)^2) := by
    have := congrArg (fun x => x - (avg f)^2) h_parseval
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this

  -- Convert the spectral RHS to a sum over `Icc 1 _` (dropping the `s=0` term which is 0).
  set M : ℕ := min r (n - r) with hM
  have h_mem0 : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have h_range_sdiff : Finset.range (M + 1) \ {0} = Finset.Icc 1 M := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
    omega

  rw [h_spectral]
  -- Split off the `s=0` term.
  have h_split :
      (∑ x ∈ Finset.range (M + 1),
          (4 : ℝ) * ((x : ℝ) * (1 - (x - 1) / n)) * avg (fun S => (degreeProj x f S)^2)) =
        (∑ x ∈ Finset.range (M + 1) \ {0},
          (4 : ℝ) * ((x : ℝ) * (1 - (x - 1) / n)) * avg (fun S => (degreeProj x f S)^2)) +
          (4 : ℝ) * ((0 : ℝ) * (1 - ((0 : ℕ) - 1) / n)) * avg (fun S => (degreeProj 0 f S)^2) := by
    simp
  rw [h_split]
  have h0 :
      (4 : ℝ) * ((0 : ℝ) * (1 - ((0 : ℕ) - 1) / n)) * avg (fun S => (degreeProj 0 f S)^2) = 0 := by
    simp
  rw [h0, add_zero]
  rw [h_range_sdiff]

  rw [h_var]
  rw [Finset.mul_sum]

  -- Pointwise inequality: each degree term contributes at most `4*d` times its variance component.
  apply Finset.sum_le_sum
  intro s hs
  have hs_pos : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  have hs_le_M : s ≤ M := (Finset.mem_Icc.mp hs).2
  have hs_le_d_or : s ≤ d ∨ d < s := le_or_gt s d
  have havg_nonneg : 0 ≤ avg (fun S => (degreeProj s f S)^2) := by
    have : Nonempty (Slice n r) := by
      refine ⟨⟨Finset.image (Fin.castLE (le_of_lt hrn)) (Finset.univ : Finset (Fin r)), ?_⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective (le_of_lt hrn))]
      simp only [Finset.card_univ, Fintype.card_fin]
    refine avg_nonneg ?_
    intro S
    exact sq_nonneg _

  cases hs_le_d_or with
  | inl hs_le_d =>
    -- Use `s(1-(s-1)/n) ≤ s ≤ d`.
    have hs_le_n : s ≤ n := by
      -- `s ≤ min r (n-r) ≤ n-r < n`.
      have hs_lt : s < M + 1 := by omega
      have hM_le : M ≤ n - r := Nat.min_le_right r (n - r)
      have hnr_lt : n - r < n := Nat.sub_lt hn_pos hr
      omega
    have h_factor_le_one : (1 - (s - 1) / (n : ℝ)) ≤ 1 := by
      have h_div_nonneg : (0 : ℝ) ≤ ((s : ℝ) - 1) / (n : ℝ) := by
        have hs_ge_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        have hnum_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := sub_nonneg.mpr hs_ge_one
        exact div_nonneg hnum_nonneg (by exact_mod_cast (Nat.zero_le n))
      -- `1 - x ≤ 1` when `0 ≤ x`.
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, div_eq_mul_inv, mul_assoc] using
        (sub_le_self (1 : ℝ) h_div_nonneg)
    have hs_mul_le : (s : ℝ) * (1 - (s - 1) / (n : ℝ)) ≤ (s : ℝ) := by
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Nat.zero_le s)
      calc
        (s : ℝ) * (1 - (s - 1) / (n : ℝ))
            ≤ (s : ℝ) * 1 := by
                exact mul_le_mul_of_nonneg_left h_factor_le_one hs_nonneg
        _ = (s : ℝ) := by ring
    have hs_le_d_real : (s : ℝ) ≤ d := by exact_mod_cast hs_le_d
    have hs_mul_le_d : (s : ℝ) * (1 - (s - 1) / (n : ℝ)) ≤ d := le_trans hs_mul_le hs_le_d_real
    -- Multiply by `4` and by the nonnegative variance component.
    calc
      (4 : ℝ) * ((s : ℝ) * (1 - (s - 1) / n)) * avg (fun S => (degreeProj s f S)^2)
          ≤ (4 : ℝ) * (d : ℝ) * avg (fun S => (degreeProj s f S)^2) := by
              have h4 : (0 : ℝ) ≤ (4 : ℝ) := by norm_num
              have := mul_le_mul_of_nonneg_left hs_mul_le_d h4
              nlinarith [this, havg_nonneg]
  | inr hd_lt_s =>
    -- Above the degree bound: the projection is zero by hypothesis.
    have hproj : degreeProj s f = 0 := hdeg s hd_lt_s
    simp only [avg, Slice, hproj, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Fintype.card_finset_len, Fintype.card_fin, zero_div, mul_zero, le_refl]




end Invariance.FKMW
