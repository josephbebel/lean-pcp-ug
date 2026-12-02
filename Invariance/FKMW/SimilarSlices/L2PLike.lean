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
import Invariance.FKMW.SimilarSlices.CharacterNorm
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Probability Slice Boolean

open BigOperators Real Slice.Fourier

variable {n : ℕ}

/-! # L² invariance for p-like slice sizes

Part of the proof of Lemma 5.2 of Filmus–Kindler–Mossel–Wimmer. For a function `g` on the
`r`-slice with `p = r/n`, the second moment of its harmonic extension `P` over an `ℓ`-slice with
`ℓ` p-like is at most `plikeScalarFactor n p d` times its second moment on the `p`-biased cube
(`l2_invariance_plike_slices`). The `ℓ`-slice second moment decomposes over the degree
components of `g` (`exists_harmonicExtensionL2OnSlice_eq_sum_degreeProj_l2NormSq_mul`), and the
comparison is first proved for a single degree component (`ℓSlice_scalar_le_one_add_error`).
-/

/-! ### L² invariance for p-like slice sizes -/

/-- The second moment `avg_{S} P(1_S)²` of the harmonic extension `P` of `g : Slice n r → ℝ`
over the `ℓ`-slice, i.e. `E_{ν_ℓ}[P²]`. -/
noncomputable def harmonicExtensionL2OnSlice {n r ℓ : ℕ} (g : Slice n r → ℝ) : ℝ :=
  avg (fun S : Slice n ℓ => (harmonicExtension g (sliceIndicator S))^2)

/-- `sliceIndicator S` is the indicator vector `indicatorVecFinset S.1`. -/
lemma sliceIndicator_eq_indicatorVecFinset {n ℓ : ℕ} (S : Slice n ℓ) :
    sliceIndicator S = indicatorVecFinset S.1 := by
  funext i
  simp [sliceIndicator, indicatorVecFinset]

/-- `harmonicExtensionL2OnSlice` agrees with `harmonicExtensionL2OnSliceSize`. -/
lemma harmonicExtensionL2OnSlice_eq_harmonicExtensionL2OnSliceSize {n r ℓ : ℕ}
    (g : Slice n r → ℝ) :
    harmonicExtensionL2OnSlice (n := n) (r := r) (ℓ := ℓ) g =
      harmonicExtensionL2OnSliceSize n r ℓ g := by
  unfold harmonicExtensionL2OnSlice harmonicExtensionL2OnSliceSize
  simp [sliceIndicator_eq_indicatorVecFinset]

/-- For `0 < r < n` and `ℓ ≤ n` there are scalars `c s` with
`E_{ν_ℓ}[P²] = ∑_{s ≤ maxDeg n r} c s · ‖degreeProj s f‖²` for every `f` on the `r`-slice, where
`P` is the harmonic extension of `f`. -/
lemma exists_harmonicExtensionL2OnSlice_eq_sum_degreeProj_l2NormSq_mul
    {n r ℓ : ℕ} [DecidableEq (Fin n)] [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) :
    ∃ c : ℕ → ℝ, ∀ f : Slice n r → ℝ,
      harmonicExtensionL2OnSlice (n := n) (r := r) (ℓ := ℓ) f =
        ∑ s ∈ Finset.range (maxDeg n r + 1), (c s) * l2NormSq (n := n) (m := r) (degreeProj s f) := by
  rcases
      exists_harmonicExtensionL2OnSliceSize_eq_sum_degreeProj_l2NormSq_mul
        (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro f
  -- Switch from `sliceIndicator` to `indicatorVecFinset` on the ℓ-slice.
  simpa [harmonicExtensionL2OnSlice_eq_harmonicExtensionL2OnSliceSize] using (hc f)

/-! ### Degree decomposition of the `ℓ`-slice second moment

The `ℓ`-slice second moment of `P = harmonicExtension g` decomposes by degree:
  `E_{ν_ℓ}[P²] = ∑_s c_ℓ(s) · l2NormSq(degreeProj s g)`
for scalars `c_ℓ(s)` depending only on `ℓ` and `s`; for p-like `ℓ`, `c_ℓ(s) ≈ 1`. This holds
because the bilinear form
  `B_ℓ(f, h) := avg_{T : Slice n ℓ} [harmonicExtension f (1_T) · harmonicExtension h (1_T)]`
is invariant under permutations of the coordinates, hence diagonal in the degree decomposition. -/

/-- Second-moment comparison for a single degree component. If `degreeProj d f = f`,
`‖f‖² ≠ 0`, `0 < r < n`, `ℓ` is p-like with `0 < ℓ < n`, `d ≤ min(ℓ, n - ℓ)` and
`n ≥ d²/(p(1-p))`, then
  `E_{ν_ℓ}[P²] ≤ plikeScalarFactor n p d · E_{μ_p}[P²]`
for the harmonic extension `P` of `f`.

Both sides are multiples of `‖f‖²`: the cube side by the diagonalization constant
`degreeDiagConst n r p d`, the slice side by `sliceL2Scalar`, and the scalars are compared by
`sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice`. -/
lemma ℓSlice_scalar_le_one_add_error {n r ℓ d : ℕ}
    (hr : 0 < r) (hrn : r < n) (hℓn : ℓ ≤ n) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (hd_le : d ≤ ℓ) (hd' : d ≤ n - ℓ)
    (hn_large : (n : ℝ) ≥ d^2 / (p * (1 - p)))
    (f : Slice n r → ℝ)
    (hf_deg : degreeProj d f = f)
    (hf_nz : l2NormSq f ≠ 0) :
    harmonicExtensionL2OnSlice (n := n) (r := r) (ℓ := ℓ) f ≤
      plikeScalarFactor n p d *
        cubeL2Sq n p (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) := by
  classical
  have hrn_le : r ≤ n := le_of_lt hrn
  have hn_pos : 0 < n := Nat.lt_trans hr hrn
  have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  -- `d ≤ maxDeg n r` follows from `degreeProj d f = f` and `‖f‖² ≠ 0`.
  have hd_max : d ≤ maxDeg n r := by
    by_contra h
    have hd_gt : maxDeg n r < d := lt_of_not_ge h
    have hproj0 : degreeProj (m := n) (k := r) d f = 0 :=
      _root_.Slice.SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg (n := n) (r := r) hr hrn d hd_gt f
    have hf0 : f = 0 := hf_deg.symm.trans hproj0
    have : l2NormSq (n := n) (m := r) f = 0 := by simp [hf0, l2NormSq, l2Inner, Probability.avg]
    exact hf_nz this
  have hd_deg : d ≤ min r (n - r) := by simpa [maxDeg] using hd_max
  -- Show `(2d)² ≤ n`.
  have hd_sq_n : (2 * d) ^ 2 ≤ n := by
    -- `d ≤ n` since `d ≤ min r (n-r)`.
    have hd_le_n : d ≤ n := le_trans (le_trans hd_deg (Nat.min_le_left _ _)) hrn_le
    have hd_le_nr : d ≤ n - r := le_trans hd_deg (Nat.min_le_right _ _)
    have hr_pos : 0 < r := hr
    have hn_ge_2 : 2 ≤ n := by
      -- `1 < n` since `0 < r < n`.
      omega
    -- The case `d = 0` is immediate.
    by_cases hd0 : d = 0
    · subst hd0; simp
    · -- For `d > 0`, first `2*d ≤ n`, then `(2*d)^2 ≤ n` from `hn_large`.
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hd_le_n2 : 2 * d ≤ n := by
        -- `d ≤ r` and `d ≤ n - r` (from `d ≤ min r (n-r)`) give `2*d ≤ n`.
        have hd_le_r : d ≤ r := le_trans hd_deg (Nat.min_le_left _ _)
        have hd_le_nr : d ≤ n - r := le_trans hd_deg (Nat.min_le_right _ _)
        have hsum : d + d ≤ r + (n - r) := Nat.add_le_add hd_le_r hd_le_nr
        have hsum' : d + d ≤ n := by
          simpa [Nat.add_sub_cancel' hrn_le] using hsum
        simpa [Nat.two_mul] using hsum'
      -- Use `(2*d)^2 ≤ n` from `hn_large` and `p*(1-p) ≤ 1/4`.
      have hp1p_le : p * (1 - p) ≤ (1 / 4 : ℝ) := by
        have hsq : 0 ≤ (p - (1 / 2 : ℝ)) ^ 2 := sq_nonneg (p - (1 / 2 : ℝ))
        nlinarith
      have h4_le : (4 : ℝ) ≤ 1 / (p * (1 - p)) := by
        have h := one_div_le_one_div_of_le hp1p_pos hp1p_le
        simp only [one_div_one_div] at h
        simp only [one_div] at h ⊢
        linarith
      have hn_ge_4d2 : (4 : ℝ) * (d ^ 2 : ℝ) ≤ n := by
        have := mul_le_mul_of_nonneg_right h4_le (by positivity : (0 : ℝ) ≤ (d ^ 2 : ℝ))
        calc (4 : ℝ) * (d ^ 2 : ℝ) ≤ (d ^ 2 : ℝ) / (p * (1 - p)) := by
               simp only [div_eq_mul_inv] at this ⊢
               ring_nf at this ⊢
               exact this
           _ ≤ n := hn_large
      have : ((2 * d) ^ 2 : ℝ) ≤ n := by
        have h2d : ((2 * d) ^ 2 : ℕ) = 4 * d ^ 2 := by ring
        calc ((2 * d) ^ 2 : ℝ) = (4 * d ^ 2 : ℕ) := by norm_cast
           _ = 4 * (d ^ 2 : ℝ) := by push_cast; ring
           _ ≤ n := hn_ge_4d2
      exact_mod_cast this
  have hdx :
      (d : ℝ) * (Real.sqrt (p * (1 - p) / n) / (p * (1 - p))) ≤ 1 := by
    -- `hdx_of_hn_large` (in `Invariance.FKMW.SimilarSlices.StepC`).
    have hn_large' : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)) := by simpa using hn_large
    simpa using hdx_of_hn_large (n := n) (d := d) (p := p) hn_posR hp_pos hp_lt_one hn_large'

  -- `f` lies in the degree-`d` eigenspace `Edeg d`.
  have hfE : f ∈ _root_.Slice.Fourier.Edeg n r d := by
    -- `degreeProj d f` always lies in `Edeg d`, and `hf_deg` identifies it with `f`.
    have hmem :
        degreeProj (m := n) (k := r) d f ∈ _root_.Slice.Fourier.Edeg n r d :=
      _root_.Slice.SpectralUtils.degreeProj_mem_Edeg (n := n) (r := r) hr hrn d hd_max f
    rw [← hf_deg]
    exact hmem

  have hne_r : Nonempty (Slice n r) :=
    ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr hrn⟩⟩
  have hne_ℓ : Nonempty (Slice n ℓ) :=
    ⟨⟨baseSet n ℓ, _root_.Slice.Fourier.baseSet_card n ℓ hℓ_pos hℓ_lt⟩⟩

  have hQ :
      harmonicExtensionL2OnSliceSize n r ℓ f =
        sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn d * l2NormSq (n := n) (m := r) f := by
    simpa using
      harmonicExtensionL2OnSliceSize_eq_sliceL2Scalar_mul_l2NormSq_of_mem_Edeg
        (n := n) (r := r) (ℓ := ℓ) (s := d) hr hrn hℓn hd_max f hfE

  have hG :
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) =
        degreeDiagConst n r p d * l2NormSq (n := n) (m := r) f := by
    -- The cube second moment via the diagonalization constant on `Edeg d`.
    have hdecomp :=
      gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
        (n := n) (r := r) (hr := hr) (hrn := hrn) p hp_pos hp_lt_one f
    -- Only the degree-`d` term of the sum survives.
    have hd_mem : d ∈ Finset.range (maxDeg n r + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hd_max)
    have hproj_self : degreeProj (m := n) (k := r) d f = f :=
      degreeProj_eq_self_of_mem_Edeg (n := n) (r := r) (d := d) hr hrn hd_max f hfE
    have hproj_zero :
        ∀ t : ℕ, t ∈ Finset.range (maxDeg n r + 1) → t ≠ d →
          degreeProj (m := n) (k := r) t f = 0 := by
      intro t ht htd
      have ht_le : t ≤ maxDeg n r := Nat.le_of_lt_succ (Finset.mem_range.1 ht)
      exact
        degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := t) (d := d)
          hr hrn ht_le hd_max htd f hfE
    rw [hdecomp]
    refine (Finset.sum_eq_single d ?_ ?_).trans ?_
    · intro t ht htd
      have hproj : degreeProj (m := n) (k := r) t f = 0 := hproj_zero t ht htd
      simp [hproj, l2NormSq, l2Inner, Probability.avg]
    · intro hd_not
      exact False.elim (hd_not hd_mem)
    · simp [hproj_self, l2NormSq, l2Inner, Probability.avg]

  -- Compare the slice and cube scalars on degree `d`.
  have hscalar :
      sliceL2Scalar (n := n) (r := r) (ℓ := ℓ) hr hrn hℓn d ≤
        plikeScalarFactor n p d * degreeDiagConst n r p d := by
    have hpData : BernoulliPData p := ⟨hp_pos, hp_lt_one⟩
    exact
      sliceL2Scalar_le_mul_degreeDiagConst_of_isPLikeSlice
        (n := n) (r := r) (ℓ := ℓ) (d := d) (hr := hr) (hrn := hrn) (hℓn := hℓn) (p := p)
        hn_pos hℓ_pos hℓ_lt hpData hℓ_plike hd_le hd' hd_deg hd_sq_n hdx

  -- Convert `harmonicExtensionL2OnSlice` to `harmonicExtensionL2OnSliceSize` and `cubeL2Sq` to
  -- `gaussianMeanP`.
  have hQ' : harmonicExtensionL2OnSlice (n := n) (r := r) (ℓ := ℓ) f =
      harmonicExtensionL2OnSliceSize n r ℓ f := by
    simp [harmonicExtensionL2OnSlice_eq_harmonicExtensionL2OnSliceSize]
  -- `cubeL2Sq = gaussianMeanP` for harmonic extensions.
  have hcube :
      cubeL2Sq n p (fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then 1 else 0)) =
        gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x) ^ 2) := by
    symm
    simp [cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP (n := n) (r := r) (f := f) (p := p) hp_pos hp_lt_one]
  rw [hQ', hcube, hQ, hG]
  -- Multiply the scalar inequality by `‖f‖² ≥ 0`.
  have hnorm_nonneg : 0 ≤ l2NormSq (n := n) (m := r) f := l2NormSq_nonneg (n := n) (r := r) f
  have := mul_le_mul_of_nonneg_right hscalar hnorm_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

/-- L² invariance for p-like slice sizes. Let `g` on the `r`-slice have degree at most `d`
(with `d ≤ min(r, n-r)`), `p = r/n ∈ (0, 1/2]`, `n ≥ d²/(p(1-p))`, and let `ℓ` be p-like with
`0 < ℓ < n`. Then the harmonic extension `P` of `g` satisfies
  `E_{ν_ℓ}[P²] ≤ plikeScalarFactor n p d · E_{μ_p}[P²]`.
Only this upper bound is needed for the derivative bound of Lemma 5.5. -/
lemma l2_invariance_plike_slices {n r ℓ : ℕ} [DecidableEq (Fin n)]
    (g : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree g)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s g = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (hℓ_plike : isPLikeSlice n ℓ p)
    (hn_large : (n : ℝ) ≥ d^2 / (p * (1 - p)))
    (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < n) :
    let ℓSliceL2sq := harmonicExtensionL2OnSlice (n := n) (r := r) (ℓ := ℓ) g
    let cubeL2sq := cubeL2Sq n p (fun x : Fin n → Bool =>
        harmonicExtension g (fun k => if x k then 1 else 0))
    ℓSliceL2sq ≤ plikeScalarFactor n p d * cubeL2sq := by
  intro ℓSliceL2sq cubeL2sq
  classical
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_lt_half (by norm_num)
  have hsize :
      harmonicExtensionL2OnSliceSize n r ℓ g ≤
        plikeScalarFactor n p d *
          gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) :=
    l2_invariance_plike_slices_size
      (n := n) (r := r) (ℓ := ℓ) (g := g) (d := d) hd hdeg
      (p := p) hp hp_pos hp_lt_half hℓ_plike hn_large hℓ_pos hℓ_lt
  have hℓeq : ℓSliceL2sq = harmonicExtensionL2OnSliceSize n r ℓ g := by
    simp [ℓSliceL2sq, harmonicExtensionL2OnSlice_eq_harmonicExtensionL2OnSliceSize]
  have hcubeeq :
      cubeL2sq = gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) g x) ^ 2) := by
    simp [cubeL2sq, cubeL2Sq_harmonicExtension_sq_eq_gaussianMeanP (n := n) (r := r) (f := g)
      (p := p) hp_pos hp_lt_one]
  simpa [hℓeq, hcubeeq, ℓSliceL2sq, cubeL2sq] using hsize


end Invariance.FKMW
