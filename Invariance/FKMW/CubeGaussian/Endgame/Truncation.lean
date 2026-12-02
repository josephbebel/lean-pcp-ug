import Invariance.FKMW.CubeGaussian.Endgame.Smooth
import Invariance.FKMW.Truncation.LipschitzError
import Invariance.FKMW.Cutoff.Mass.CubeLowerBound
import Invariance.FKMW.Truncation.Errors

/-!
# Truncation and mollification for the cube → Gaussian comparison

A Lipschitz test function `ψ` is centered at `0`, truncated at height `Mtr` and mollified; the
smooth cube → Gaussian bound
(`abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_uniformInfluence`) applies to the
mollified test, and the truncation and mollification errors are bounded on both the cube and the
Gaussian side (`abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice

open CubeGaussian
open LipschitzSmoothApprox1D

/-! ### Truncation and mollification for the cube → Gaussian comparison -/
/-- Truncation error on the cube: for `C`-Lipschitz `ψ` and `M > 0`, replacing `ψ - ψ(0)` by its
truncation at height `M` changes `E_{μ_p}[(ψ - ψ(0))(F)]` by at most `(C²/M) E_{μ_p}[F²]`, where `F`
is the Boolean harmonic extension of `f`. -/
lemma abs_cubeMeanP_centeredAtZero_sub_cubeMeanP_truncate_le
    {n r : ℕ}
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ)
    {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ)
    {M : ℝ} (hM : 0 < M) :
    |cubeMeanP n p (fun x : Fin n → Bool =>
          centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        cubeMeanP n p (fun x : Fin n → Bool =>
          LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x))|
      ≤ ((C : ℝ) ^ 2 / M) *
          cubeMeanP n p (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
  classical
  -- linearize the difference
  have hlin :
      cubeMeanP n p (fun x : Fin n → Bool =>
          centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        cubeMeanP n p (fun x : Fin n → Bool =>
          LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x))
        =
      cubeMeanP n p (fun x : Fin n → Bool =>
        centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
          LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x)) := by
    unfold cubeMeanP
    simp [Finset.sum_sub_distrib, sub_mul]
  have habs :
      |cubeMeanP n p (fun x : Fin n → Bool =>
            centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x))|
        =
      |cubeMeanP n p (fun x : Fin n → Bool =>
          centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x))| := by
    simp [hlin]
  rw [habs]
  -- bound `|E[h]|` by `E[|h|]`
  have h_abs :=
    Boolean.abs_cubeMeanP_le (n := n) (p := p) hp_pos hp_lt_one
      (fun x : Fin n → Bool =>
        centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
          LipschitzTruncation.truncate M (centeredAtZero ψ)
              (harmonicExtensionBool (n := n) (r := r) f x))
  refine le_trans h_abs ?_
  -- pointwise truncation bound, then sum monotonicity
  have hpoint :
      ∀ x : Fin n → Bool,
        |centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
            LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x)|
          ≤ ((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 := by
    intro x
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (LipschitzTruncation.abs_centeredAtZero_sub_truncate_le_sq
        (C := C) (ψ := ψ) hψ (M := M) hM
        (harmonicExtensionBool (n := n) (r := r) f x))
  -- compare cube means termwise using nonneg weights
  unfold cubeMeanP
  have hsum_le :
      (∑ x : Fin n → Bool,
            |centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
                LipschitzTruncation.truncate M (centeredAtZero ψ)
                  (harmonicExtensionBool (n := n) (r := r) f x)| *
              ∏ i : Fin n, if x i then p else (1 - p))
        ≤
      ∑ x : Fin n → Bool,
          (((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) *
              ∏ i : Fin n, if x i then p else (1 - p) := by
    refine Finset.sum_le_sum ?_
    intro x hx
    have hw_nonneg :
        0 ≤ ∏ i : Fin n, if x i then p else (1 - p) :=
      cubeWeight_nonneg (n := n) (p := p) hp_pos hp_lt_one x
    have := mul_le_mul_of_nonneg_right (hpoint x) hw_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have hpull :
      (∑ x : Fin n → Bool,
            (((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) *
              ∏ i : Fin n, if x i then p else (1 - p))
        =
      ((C : ℝ) ^ 2 / M) *
        (∑ x : Fin n → Bool,
              (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 *
                ∏ i : Fin n, if x i then p else (1 - p)) := by
    simp [Finset.mul_sum, mul_assoc]
  calc
    (∑ x : Fin n → Bool,
          |centeredAtZero ψ (harmonicExtensionBool (n := n) (r := r) f x) -
              LipschitzTruncation.truncate M (centeredAtZero ψ)
                (harmonicExtensionBool (n := n) (r := r) f x)| *
            ∏ i : Fin n, if x i then p else (1 - p))
        ≤
      ∑ x : Fin n → Bool,
          (((C : ℝ) ^ 2 / M) * (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) *
              ∏ i : Fin n, if x i then p else (1 - p) := hsum_le
    _ =
      ((C : ℝ) ^ 2 / M) *
        (∑ x : Fin n → Bool,
              (harmonicExtensionBool (n := n) (r := r) f x) ^ 2 *
                ∏ i : Fin n, if x i then p else (1 - p)) := hpull
    _ = ((C : ℝ) ^ 2 / M) *
          cubeMeanP n p (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
          simp [cubeMeanP]

/-- Centering a test function preserves the cube-minus-Gaussian expectation difference. -/
lemma cubeMeanP_sub_gaussianMeanP_centeredAtZero_eq
    {n : ℕ} (p : ℝ) (gCube : (Fin n → Bool) → ℝ) (gGauss : (Fin n → ℝ) → ℝ)
    (ψ : ℝ → ℝ)
    (h_int :
      MeasureTheory.Integrable
        (fun x : Fin n → ℝ => ψ (gGauss (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    cubeMeanP n p (fun x => ψ (gCube x)) -
        gaussianMeanP n p (fun x => ψ (gGauss x)) =
      cubeMeanP n p (fun x => centeredAtZero ψ (gCube x)) -
        gaussianMeanP n p (fun x => centeredAtZero ψ (gGauss x)) := by
  have hcube :
      cubeMeanP n p (fun x => centeredAtZero ψ (gCube x)) =
        cubeMeanP n p (fun x => ψ (gCube x)) - ψ 0 := by
    have hweight :
        (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p else (1 - p)) = 1 := by
      simpa [cubeMeanP] using (cubeMeanP_const_one (n := n) (p := p))
    unfold cubeMeanP centeredAtZero
    calc
      (∑ x : Fin n → Bool,
          (ψ (gCube x) - ψ 0) * ∏ i : Fin n, if x i then p else (1 - p)) =
          (∑ x : Fin n → Bool, ψ (gCube x) * ∏ i : Fin n, if x i then p else (1 - p)) -
            ψ 0 * (∑ x : Fin n → Bool, ∏ i : Fin n, if x i then p else (1 - p)) := by
        simp only [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ x : Fin n → Bool, ψ (gCube x) * ∏ i : Fin n, if x i then p else (1 - p)) - ψ 0 := by
        rw [hweight]
        ring
  have hgauss := gaussianMeanP_centeredAtZero_eq_sub_const
    (n := n) (p := p) (g := gGauss) (ψ := ψ) h_int
  rw [hcube, hgauss]
  ring

/-! ### Lipschitz cube → Gaussian comparison (truncate + mollify) -/

set_option maxHeartbeats 150000 in
/-- Truncate-and-mollify cube-versus-Gaussian bound from uniform cube influences. Let `f` have
degree at most `d` and let its harmonic extension `F` have all cube influences at most `τcube`.
For a `C`-Lipschitz `ψ`, every mollifier index `k` and truncation height `M > 0`,
`|E_{μ_p} ψ(F) - E_{𝒢_p} ψ(F)|` is at most
`M (I₃(k)/6) (1/√(p(1-p)) + 3) · n √(K(p)^{2d} τcube³) + 2C r_k + (C²/M)(E_{μ_p} F² + E_{𝒢_p} F²)`,
with `I₃(k)` the `L¹` norm of the third derivative of the mollifier kernel, `r_k` its radius and
`K(p) = replaceOnK p`. The three terms are the smooth bound for the mollified test, the
mollification error and the truncation error. -/
lemma abs_cubeMeanP_sub_gaussianMeanP_le_of_trunc_mollify_of_lowDegree_of_cubeInfluence
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (τcube : ℝ)
    (h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube)
    (ψ : ℝ → ℝ) (C : NNReal) (hψ : LipschitzWith C ψ)
    (k : ℕ) (Mtr : ℝ) (hMtr : 0 < Mtr) :
    |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
      ≤
      (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))))
        +
      (2 * (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
        +
      ((C : ℝ) ^ 2 / Mtr) *
        (cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
          gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ))) := by
  classical
  -- Center the test (constants cancel between cube and Gaussian means).
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  have hψ0 : LipschitzWith C ψ0 := LipschitzWith.centeredAtZeroFn (C := C) (ψ := ψ) hψ
  have hcenter :
      cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))
        =
      cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)) := by
    have h_int :
        MeasureTheory.Integrable
            (fun x : Fin n → ℝ =>
              ψ
                (harmonicExtension (n := n) (r := r) f
                  (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      simpa [Gaussian.gaussianPi] using
        (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
          (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := C) hψ)
    simpa [ψ0] using
      (cubeMeanP_sub_gaussianMeanP_centeredAtZero_eq
        (n := n) (p := p)
        (gCube := harmonicExtensionBool (n := n) (r := r) f)
        (gGauss := harmonicExtension (n := n) (r := r) f)
        (ψ := ψ) h_int)
  have htr_cube :
      |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x =>
            LipschitzTruncation.truncate Mtr ψ0 (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ ((C : ℝ) ^ 2 / Mtr) *
            cubeMeanP n p (fun x =>
              (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    -- apply the cube truncation lemma (centered version)
    simpa [ψ0] using
      (abs_cubeMeanP_centeredAtZero_sub_cubeMeanP_truncate_le (n := n) (r := r)
        (p := p) hp_pos hp_lt_one (f := f) (C := C) (ψ := ψ)
        (hψ := hψ) (M := Mtr) hMtr)
  have htr_gauss :
      |gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)) -
          gaussianMeanP n p (fun z =>
            LipschitzTruncation.truncate Mtr ψ0 (harmonicExtension (n := n) (r := r) f z))|
        ≤ ((C : ℝ) ^ 2 / Mtr) *
            gaussianMeanP n p (fun z =>
              (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := by
    classical
    simpa [ψ0] using
      (abs_gaussianMeanP_centeredAtZero_sub_gaussianMeanP_truncate_le (n := n) (r := r)
        (f := f) (p := p) (C := C) (ψ := ψ) (hψ := hψ) (M := Mtr) hMtr)
  -- Mollify the truncated centered test (after scaling to `[-1,1]`).
  let ψT : ℝ → ℝ := LipschitzTruncation.truncate Mtr ψ0
  have hψT : LipschitzWith C ψT := by
    simpa [ψT] using (LipschitzTruncation.LipschitzWith.truncate (C := C) (ψ := ψ0) hψ0 Mtr)
  let ψTn : ℝ → ℝ := fun t => ψT t / Mtr
  have hψTn_cont : Continuous ψTn := by
    have : Continuous ψT := hψT.continuous
    simpa [Pi.mul_def, ψTn, div_eq_mul_inv] using this.mul continuous_const
  have hψTn_bdd : ∀ t, |ψTn t| ≤ 1 := by
    intro t
    have htr : |ψT t| ≤ Mtr := by
      simpa [ψT] using LipschitzTruncation.abs_truncate_le Mtr (le_of_lt hMtr) ψ0 t
    have hMtr_ne : (Mtr : ℝ) ≠ 0 := (ne_of_gt hMtr)
    -- divide the bound by `Mtr > 0`
    have := (div_le_div_of_nonneg_right htr (le_of_lt hMtr))
    simpa [ψTn, abs_div, abs_of_pos hMtr, hMtr_ne] using this
  let ψsmN : ℝ → ℝ := LipschitzSmoothApprox1D.mollify k ψTn
  let ψsm : ℝ → ℝ := fun t => Mtr * ψsmN t
  -- Mollification error is `≤ C * rOut` after scaling back.
  have hmol_point :
      ∀ t : ℝ, |ψsm t - ψT t| ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    intro t
    have hMtr_ne : (Mtr : ℝ) ≠ 0 := (ne_of_gt hMtr)
    -- Lipschitz constant of `ψTn` is `C / Mtr`.
    have hψTn_lip : LipschitzWith ⟨(C : ℝ) / Mtr, by positivity⟩ ψTn := by
      refine LipschitzWith.of_dist_le_mul ?_
      intro x y
      have hbase := hψT.dist_le_mul x y
      have hbase' : |ψT x - ψT y| ≤ (C : ℝ) * |x - y| := by
        simpa [Real.dist_eq] using hbase
      have hdiv :
          |ψT x - ψT y| / Mtr ≤ (C : ℝ) * |x - y| / Mtr :=
        div_le_div_of_nonneg_right hbase' (le_of_lt hMtr)
      have hdiv' : |ψT x - ψT y| / Mtr ≤ ((C : ℝ) / Mtr) * |x - y| := by
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
      have hdist_left : dist (ψTn x) (ψTn y) = |ψT x - ψT y| / Mtr := by
        calc
          dist (ψTn x) (ψTn y) = |ψTn x - ψTn y| := by
            simp [Real.dist_eq]
          _ = |ψT x / Mtr - ψT y / Mtr| := by
            simp [ψTn]
          _ = |(ψT x - ψT y) / Mtr| := by
            simp [sub_div]
          _ = |ψT x - ψT y| / Mtr := by
            simp [abs_div, abs_of_pos hMtr]
      have hdist_right : ((C : ℝ) / Mtr) * |x - y| = ((C : ℝ) / Mtr) * dist x y := by
        simp [Real.dist_eq]
      have : dist (ψTn x) (ψTn y) ≤ ((C : ℝ) / Mtr) * dist x y := by
        simpa [hdist_left, hdist_right, Real.dist_eq] using hdiv'
      exact this
    have herr :=
      LipschitzSmoothApprox1D.abs_mollify_sub_le_of_lipschitzWith (f := ψTn) (C := ⟨(C : ℝ) / Mtr, by positivity⟩)
        hψTn_lip k t
    -- scale by `Mtr`
    have habs_scale : |ψsm t - ψT t| = Mtr * |ψsmN t - ψTn t| := by
      -- `ψT = Mtr * ψTn` and `ψsm = Mtr * ψsmN`
      have hψT_mul : ψT t = Mtr * ψTn t := by
        have : ψT t = Mtr * (ψT t / Mtr) := (mul_div_cancel₀ (a := ψT t) (b := Mtr) hMtr_ne).symm
        simpa [ψTn] using this
      have hψsm_mul : ψsm t = Mtr * ψsmN t := by simp [ψsm]
      have hfac : Mtr * ψsmN t - Mtr * ψTn t = Mtr * (ψsmN t - ψTn t) := by
        simpa using (mul_sub Mtr (ψsmN t) (ψTn t)).symm
      calc
        |ψsm t - ψT t| = |Mtr * ψsmN t - Mtr * ψTn t| := by
          simp [hψsm_mul, hψT_mul]
        _ = |Mtr * (ψsmN t - ψTn t)| := by
          simp [hfac]
        _ = Mtr * |ψsmN t - ψTn t| := by
          simp [abs_mul, abs_of_pos hMtr]
    have herr_mul :
        Mtr * |ψsmN t - ψTn t| ≤
          Mtr * ((C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut) := by
      have herr' :
          |ψsmN t - ψTn t| ≤ (C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
        exact herr
      exact mul_le_mul_of_nonneg_left herr' (le_of_lt hMtr)
    have hscale :
        Mtr * ((C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut) =
          (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
      field_simp [hMtr_ne]
    calc
      |ψsm t - ψT t| = Mtr * |ψsmN t - ψTn t| := habs_scale
      _ ≤ Mtr * ((C : ℝ) / Mtr * (LipschitzSmoothApprox1D.mollifierBump k).rOut) := herr_mul
      _ = (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := hscale
  -- Convert the pointwise mollification error into expectation errors on cube and Gaussian sides.
  have hmol_cube :
      |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    -- uniform pointwise bound
    refine CutoffMassCubeLowerBound.abs_cubeMeanP_sub_le_of_pointwise_sub_le
      (n := n) (p := p) hp_pos hp_lt_one
      (F := fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))
      (G := fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))
      (δ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) ?_
    intro x
    simpa [abs_sub_comm] using hmol_point (harmonicExtensionBool (n := n) (r := r) f x)
  have hmol_gauss :
      |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
          gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))|
        ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
      -- use the `gaussianMeanP` pointwise lemma
      -- integrability from boundedness by `Mtr`
      have hψsm_bdd : ∀ t, |ψsm t| ≤ Mtr := by
        intro t
        have h1 : |ψsmN t| ≤ 1 := by
          simpa [ψsmN] using abs_mollify_le_one_of_abs_le_one k hψTn_cont hψTn_bdd t
        have hmul : Mtr * |ψsmN t| ≤ Mtr * 1 :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hMtr)
        calc
          |ψsm t| = Mtr * |ψsmN t| := by simp [ψsm, abs_mul, abs_of_pos hMtr]
          _ ≤ Mtr * 1 := hmul
          _ = Mtr := by simp
      have hψT_bdd : ∀ t, |ψT t| ≤ Mtr := by
        intro t
        simpa [ψT] using LipschitzTruncation.abs_truncate_le Mtr (le_of_lt hMtr) ψ0 t
      have h_int_ψsm :
          MeasureTheory.Integrable
              (fun x : Fin n → ℝ =>
                ψsm (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
              (Gaussian.gaussianPi n) := by
        -- bounded function against a probability measure
        have hmeas : Measurable fun x : Fin n → ℝ =>
            ψsm (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) := by
          have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
            MultilinearPoly.harmonicExtension_continuous f
          have hcontAff :
              Continuous (fun x : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * x i) := by
            refine continuous_pi ?_
            intro i
            exact
              (continuous_const.add (continuous_const.mul (continuous_apply i)))
          have hmeasHE : Measurable fun x : Fin n → ℝ =>
              harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i) :=
            (hcontHE.comp hcontAff).measurable
          have hψsm_cont : Continuous ψsm := by
            have hloc :
                MeasureTheory.LocallyIntegrable ψTn (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
              simpa using
                (hψTn_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
            have hcd : ContDiff ℝ (⊤ : ℕ∞) ψsmN := by
              simpa [ψsmN] using
                (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψTn) hloc)
            have hψsmN_cont : Continuous ψsmN := hcd.continuous
            simpa [Pi.mul_def, ψsm] using (continuous_const.mul hψsmN_cont)
          exact hψsm_cont.measurable.comp hmeasHE
        have hbound : (∀ᵐ x ∂(Gaussian.gaussianPi n), ‖ψsm (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))‖ ≤ Mtr) := by
          refine Filter.Eventually.of_forall ?_
          intro x
          have := hψsm_bdd (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
          simpa [Real.norm_eq_abs] using this
        exact MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (c := (Mtr : ℝ)))
          (hmeas.aestronglyMeasurable) hbound
      have h_int_ψT :
          MeasureTheory.Integrable
              (fun x : Fin n → ℝ =>
                ψT (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
              (Gaussian.gaussianPi n) := by
        -- boundedness and measurability as above, with `ψT`
        have hmeas : Measurable fun x : Fin n → ℝ =>
            ψT (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i)) := by
          have hcontHE : Continuous (harmonicExtension (n := n) (r := r) f) :=
            MultilinearPoly.harmonicExtension_continuous f
          have hcontAff :
              Continuous (fun x : Fin n → ℝ => fun i => p + Real.sqrt (p * (1 - p)) * x i) := by
            refine continuous_pi ?_
            intro i
            exact
              (continuous_const.add (continuous_const.mul (continuous_apply i)))
          have hmeasHE : Measurable fun x : Fin n → ℝ =>
              harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i) :=
            (hcontHE.comp hcontAff).measurable
          have hψT_cont : Continuous ψT := hψT.continuous
          exact hψT_cont.measurable.comp hmeasHE
        have hbound :
            (∀ᵐ x ∂(Gaussian.gaussianPi n),
              ‖ψT (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))‖ ≤ Mtr) := by
          refine Filter.Eventually.of_forall ?_
          intro x
          have := hψT_bdd (harmonicExtension f (fun i => p + Real.sqrt (p * (1 - p)) * x i))
          simpa [Real.norm_eq_abs] using this
        exact MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (c := (Mtr : ℝ)))
          (hmeas.aestronglyMeasurable) hbound
      let F : (Fin n → ℝ) → ℝ :=
        fun z => ψsm (harmonicExtension (n := n) (r := r) f z)
      let G : (Fin n → ℝ) → ℝ :=
        fun z => ψT (harmonicExtension (n := n) (r := r) f z)
      have hpoint' :
          ∀ z : Fin n → ℝ, |F z - G z| ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
        intro z
        simpa [F, G, abs_sub_comm] using hmol_point (harmonicExtension (n := n) (r := r) f z)
      simpa [F, G] using
        (abs_gaussianMeanP_sub_le_of_pointwise_sub_le (n := n) (p := p)
          (f := F) (g := G)
          (δ := (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
          (hf := by simpa [F, Gaussian.gaussianPi] using h_int_ψsm)
          (hg := by simpa [G, Gaussian.gaussianPi] using h_int_ψT)
          (hfg := hpoint'))
  -- Smooth invariance bound for the normalized mollified test `ψsmN`.
  have hψsmN_cd : ContDiff ℝ 3 ψsmN := by
    have hloc : MeasureTheory.LocallyIntegrable ψTn (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
      simpa using (hψTn_cont.locallyIntegrable (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)))
    have hcd : ContDiff ℝ (⊤ : ℕ∞) ψsmN := by
      simpa [ψsmN] using (LipschitzSmoothApprox1D.mollify_contDiff (k := k) (f := ψTn) hloc)
    have h3 : ((3 : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
      (WithTop.coe_le_coe).2 (show (3 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
    exact hcd.of_le h3
  have hMψ :
      ∀ z,
        |iteratedDeriv 3 ψsmN z| ≤
          (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) := by
    intro z
    simpa [ψsmN] using
      (abs_iteratedDeriv_three_mollify_le (k := k) (f := ψTn) hψTn_cont hψTn_bdd z)
  have hA0 : ∀ t, |ψsmN t| ≤ (1 : ℝ) := by
    intro t
    simpa [ψsmN] using abs_mollify_le_one_of_abs_le_one k hψTn_cont hψTn_bdd t
  have hA1 : ∀ t, |deriv ψsmN t| ≤ (∫ u, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) u|) := by
    intro t
    simpa [ψsmN] using abs_deriv_mollify_le (k := k) (f := ψTn) hψTn_cont hψTn_bdd t
  have hA2 :
      ∀ t,
        |iteratedDeriv 2 ψsmN t| ≤ (∫ u, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) u|) := by
    intro t
    simpa [ψsmN] using abs_iteratedDeriv_two_mollify_le (k := k) (f := ψTn) hψTn_cont hψTn_bdd t
  have hsmoothN :
      |cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))|
        ≤
        ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) *
          ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) := by
    -- Apply `abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_uniformInfluence` to `ψsmN`
    -- with `A0 = 1`.
    simpa [one_mul, mul_assoc, mul_left_comm, mul_comm] using
      (abs_cubeMeanP_sub_gaussianMeanP_le_of_contDiff_lowDegree_uniformInfluence
        (n := n) (r := r) (f := f)
        (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (τcube := τcube) (h_infl_le := h_infl_le)
        (ψ := ψsmN)
        (hψ := hψsmN_cd)
        (M := (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|))
        (hM := hMψ)
        (A0 := (1 : ℝ))
        (A1 := (∫ u, |deriv (LipschitzSmoothApprox1D.mollifierKernel k) u|))
        (A2 := (∫ u, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel k) u|))
        (hψ_bdd := hA0) (hderiv_bdd := hA1) (hderiv2_bdd := hA2))
  have hsmooth :
      |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))|
        ≤
        (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) := by
    have hMtr_nonneg : 0 ≤ Mtr := le_of_lt hMtr
    -- pull out the constant `Mtr` from both expectations
    have hscale_cube :
        cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) =
          Mtr * cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) := by
      unfold cubeMeanP ψsm
      simp [Finset.mul_sum, mul_assoc]
    have hscale_gauss :
        gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) =
          Mtr * gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z)) := by
      unfold gaussianMeanP Gaussian.gaussianMean ψsm
      -- pull out the constant `Mtr` from the Gaussian integral
      simpa using
        (MeasureTheory.integral_const_mul (μ :=
            MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          Mtr
          (fun x : Fin n → ℝ =>
            ψsmN
              (harmonicExtension (n := n) (r := r) f
                (fun i => p + Real.sqrt (p * (1 - p)) * x i))))
    have :
        |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))|
          =
        Mtr * |cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))| := by
      have hfac :
          Mtr * cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
              Mtr * gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z)) =
            Mtr *
              (cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
                gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))) := by
        simpa using
          (mul_sub Mtr
              (cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)))
              (gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z)))).symm
      calc
        |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))|
            =
            |Mtr * cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
                Mtr * gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))| := by
            simp [hscale_cube, hscale_gauss]
        _ =
            |Mtr *
                (cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
                  gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z)))| := by
            simp [hfac]
        _ =
            Mtr *
              |cubeMeanP n p (fun x => ψsmN (harmonicExtensionBool (n := n) (r := r) f x)) -
                  gaussianMeanP n p (fun z => ψsmN (harmonicExtension (n := n) (r := r) f z))| := by
            simp [abs_mul, abs_of_nonneg hMtr_nonneg]
    rw [this]
    have := mul_le_mul_of_nonneg_left hsmoothN hMtr_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have htri :=
    abs_sub_le
      (cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)))
      (gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)))
      (cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
        gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)))
  -- Triangle inequality along cube `ψ0 → ψT → ψsm`, cube `ψsm` → Gaussian `ψsm`, and Gaussian
  -- `ψsm → ψT → ψ0`.
  have hchain :
      |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|
        ≤
        |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
            cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))| +
        |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
            cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))| +
        |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
        |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
            gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
        |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
            gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := by
    have h1 :=
      abs_sub_le
        (cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)))
        (cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)))
        (gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)))
    have h2 :=
      abs_sub_le
        (cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)))
        (cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)))
        (gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)))
    have h3 :=
      abs_sub_le
        (cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)))
        (gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)))
        (gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)))
    have h4 :=
      abs_sub_le
        (gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)))
        (gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)))
        (gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z)))
    have h34 :
        |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|
          ≤
          |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := by
      calc
        _ ≤
            |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
                gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
            |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
                gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := h3
        _ ≤
            |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
                gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
              (|gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
                  gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
                |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
                  gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|) := by
              gcongr
        _ = _ := by ring
    have h234 :
        |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|
          ≤
          |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
              cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := by
      calc
        _ ≤
            |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
                cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))| +
            |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
                gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := h2
        _ ≤
            |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
                cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))| +
              (|cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
                  gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
                |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
                  gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
                |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
                  gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|) := by
              gcongr
        _ = _ := by ring
    calc
      _ ≤
          |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
              cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := h1
      _ ≤
          |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
              cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
              cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := by
            simpa [add_assoc, add_left_comm, add_comm] using
              add_le_add_left h234
                (|cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
                    cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))|)
  -- Plug in bounds for each term.
  have hcube_trunc' :
      |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ ((C : ℝ) ^ 2 / Mtr) *
            cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) := by
    simpa [ψT, abs_sub_comm] using htr_cube
  have hcube_moll' :
      |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
          cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    simpa [ψT, abs_sub_comm] using hmol_cube
  have hgauss_moll' :
      |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
          gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))|
        ≤ (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut := by
    simpa [ψT] using hmol_gauss
  have hgauss_trunc' :
      |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
          gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|
        ≤ ((C : ℝ) ^ 2 / Mtr) *
            gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)) := by
    simpa [ψT, abs_sub_comm] using htr_gauss
  have hψ0_goal :
      |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
          gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|
        ≤
        (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))))
          +
        (2 * (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
          +
        ((C : ℝ) ^ 2 / Mtr) *
          (cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ))) := by
    refine le_trans hchain ?_
    have hleft := add_le_add hcube_trunc' hcube_moll'
    have hright := add_le_add hsmooth (add_le_add hgauss_moll' hgauss_trunc')
    have hsum := add_le_add hleft hright
    have hsum' :
        |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
            cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψT (harmonicExtensionBool (n := n) (r := r) f x)) -
              cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x))| +
          |cubeMeanP n p (fun x => ψsm (harmonicExtensionBool (n := n) (r := r) f x)) -
              gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψsm (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z))| +
          |gaussianMeanP n p (fun z => ψT (harmonicExtension (n := n) (r := r) f z)) -
              gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))|
          ≤
          ((C : ℝ) ^ 2 / Mtr *
                cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
              C * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
            (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
                  ((1 / Real.sqrt (p * (1 - p))) + 3) *
                  ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) +
                (C * (LipschitzSmoothApprox1D.mollifierBump k).rOut +
                  ((C : ℝ) ^ 2 / Mtr) *
                    gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)))) := by
      simpa [add_assoc, add_left_comm, add_comm] using hsum
    have hsum_rew :
        ((C : ℝ) ^ 2 / Mtr *
              cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            C * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
          (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
                ((1 / Real.sqrt (p * (1 - p))) + 3) *
                ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ))) +
              (C * (LipschitzSmoothApprox1D.mollifierBump k).rOut +
                ((C : ℝ) ^ 2 / Mtr) *
                  gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ)))) =
        (Mtr * ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) *
            ((n : ℝ) * Real.sqrt ((((replaceOnK p) ^ (2 : ℕ)) ^ d) * τcube ^ (3 : ℕ)))) +
        (2 * (C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) +
        ((C : ℝ) ^ 2 / Mtr) *
          (cubeMeanP n p (fun x => (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            gaussianMeanP n p (fun z => (harmonicExtension (n := n) (r := r) f z) ^ (2 : ℕ))) := by
      ring
    rw [← hsum_rew]
    exact hsum'
  -- Rewrite back to the original `ψ` using `hcenter`.
  have : |cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))|
        =
      |cubeMeanP n p (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) -
            gaussianMeanP n p (fun z => ψ0 (harmonicExtension (n := n) (r := r) f z))| := by
    simp [hcenter]
  simpa [this] using hψ0_goal

end

end

end

end Invariance.FKMW
