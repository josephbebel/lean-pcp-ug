import UniqueGames.EldanMoshkovitz.Concentration
import UniqueGames.EldanMoshkovitz.Radial.InverseEven
import UniqueGames.EldanMoshkovitz.ProjectedHermite.Polynomial
import UniqueGames.EldanMoshkovitz.ProjectedHermite.DoubleSlab
import UniqueGames.EldanMoshkovitz.ProjectedHermite.EquatorialCovariance
import UniqueGames.EldanMoshkovitz.Polynomial.PostLimitQuadraticError
import UniqueGames.EldanMoshkovitz.Sphere.GaussianPolynomialNorm
import UniqueGames.EldanMoshkovitz.Sphere.ZeroHomogeneous
import Gaussian.Measure.AbsoluteMoment
import Gaussian.IBP.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The analytic core of Theorem 6.1 of Eldan–Moshkovitz

Eldan–Moshkovitz, ECCC TR20-093, §6.2–6.3.  This file proves the bound
`Q_k(f) ≤ C_k ‖f‖₂² / n²` for every measurable `0`-homogeneous `f ∈ L²(γⁿ)` and combines it,
together with the lower-level leakage estimates, into the per-level second-moment bound on the
restriction defect that `UniqueGames.EldanMoshkovitz.ConcentrationFinal` turns into Theorems 6.1
and 1.8.

The steps, in order:

* the finite-`ε` combination of the three slab kernels `h₁`, `h₂`, `h₃` of Proposition 6.2.1, and
  their pointwise slab limits (Proposition 6.2.3);
* source-level majorants for the signed kernel and dominated convergence in ambient dimension
  at least three, and the separate geometric argument in dimension two;
* the slab-to-hyperplane coefficient limit, and Fatou's lemma, which give Proposition 6.2.1 for
  bounded continuous sources;
* the degree-zero Taylor remainder and the spectral transfer to the post-limit quadratic form;
* the uniform operator bound for the spherical defect, which extends the estimate to arbitrary
  `L²` sources by approximation;
* the sum over levels, adding the lower-leakage estimate, in every dimension `n ≥ 2`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Filter
open Gaussian.Hermite

noncomputable section

/-- A `0`-homogeneous `f ∈ L²(γⁿ)` is in `L²` of the uniform measure on the sphere. The
spherical spectral lemmas are stated against `sphereLaw`, while the source is in `L²` of the
Gaussian product law. -/
lemma test_memLp_sphere_of_memLp_gaussian_zeroHomogeneous
    {n : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi n)) (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f) :
    MemLp f 2 (sphereLaw n) := by
  have hcomp : f =ᵐ[_root_.gaussianPi n] (f ∘ normalizePi) := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) hn] with x hx
    exact (hhom.comp_normalizePi hx).symm
  have hcompLp : MemLp (f ∘ normalizePi) 2 (_root_.gaussianPi n) :=
    hf.ae_eq hcomp
  rw [sphereLaw]
  exact (memLp_map_measure_iff hfmeas.aestronglyMeasurable
    measurable_normalizePi.aemeasurable).2 hcompLp

lemma test_h3_integrated {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    ∫ θ, ∑ I : Fin k → Fin n,
        (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n) =
      ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) → (Fin k → Fin n) →
      (Fin k → Fin n) → ℝ := fun θ I J L =>
    (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
      ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ := fun J x =>
    f x * hermiteTensorEntry x J
  let T : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ x y =>
    (∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) * (f x * f y)
  have hsource (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    change Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) (multIdx J) x)
      (gaussianPi n)
    exact hf.integrable_mul
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (n := n) (multIdx J))
  have hcoef (I J L : Fin k → Fin n) :
      Integrable (fun θ => coeff θ I J L) (sphereLaw n) := by
    have hproj (a b : Fin n) :
        Measurable (fun θ : Fin n → ℝ => projPerpMatrix θ a b) :=
      (measurable_matrix_entry a b).comp measurable_projPerpMatrix
    have hmeas : Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
      dsimp [coeff]
      exact (Finset.measurable_prod _ (fun r _ => hproj (J r) (I r))).mul
        (Finset.measurable_prod _ (fun r _ => hproj (L r) (I r)))
    refine integrable_of_ae_bound (C := (2 : ℝ) ^ (2 * k)) hmeas ?_
    have hentry (θ : Fin n → ℝ) (a b : Fin n) (hθ : ∀ i, |θ i| ≤ 1) :
        ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
      rw [projPerpMatrix_apply]
      calc
        ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
            ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ :=
          norm_sub_le _ _
        _ ≤ 1 + (‖θ a‖ * ‖θ b‖) := by
          gcongr
          · by_cases hab : a = b <;> simp [hab]
          · rw [norm_mul]
        _ ≤ 1 + 1 * 1 := by
          gcongr
          · simpa [Real.norm_eq_abs] using hθ a
          · simpa [Real.norm_eq_abs] using hθ b
        _ = 2 := by norm_num
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hentry θ (K r) (I r) hθ)
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hterm1 (I J L : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L *
            (source L z.1.2 * source J z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hleft : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          coeff z.1 I J L * source L z.2)
        ((sphereLaw n).prod (gaussianPi n)) :=
      (hcoef I J L).mul_prod (hsource L)
    have hall := hleft.mul_prod (hsource J)
    convert hall using 1
    funext z
    ring
  have hterm2 (I J L : Fin k → Fin n) :
      Integrable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          coeff z.2.2 I J L *
            (source L z.1 * source J z.2.1))
        ((gaussianPi n).prod ((gaussianPi n).prod (sphereLaw n))) := by
    have hright : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          source J z.1 * coeff z.2 I J L)
        ((gaussianPi n).prod (sphereLaw n)) :=
      (hsource J).mul_prod (hcoef I J L)
    have hall := (hsource L).mul_prod hright
    convert hall using 1
    funext z
    ring
  have hT1sum :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.1.1 I J L *
              (source L z.1.2 * source J z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    apply integrable_finsetSum
    intro I hI
    apply integrable_finsetSum
    intro J hJ
    apply integrable_finsetSum
    intro L hL
    exact hterm1 I J L
  have hT1 : Integrable
      (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        T z.1.1 z.1.2 z.2)
      (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    convert hT1sum using 1
    funext z
    dsimp [T, coeff, source]
    simp only [applyTensor, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro L hL
    ring
  have hT2sum :
      Integrable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.2.2 I J L *
              (source L z.1 * source J z.2.1))
        ((gaussianPi n).prod ((gaussianPi n).prod (sphereLaw n))) := by
    apply integrable_finsetSum
    intro I hI
    apply integrable_finsetSum
    intro J hJ
    apply integrable_finsetSum
    intro L hL
    exact hterm2 I J L
  have hT2 : Integrable
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        T z.2.2 z.1 z.2.1)
      ((gaussianPi n).prod ((gaussianPi n).prod (sphereLaw n))) := by
    convert hT2sum using 1
    funext z
    dsimp [T, coeff, source]
    simp only [applyTensor, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro L hL
    ring
  have hpoint (θ : Fin n → ℝ) :
      ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2 =
        ∫ x, ∫ y, T θ x y ∂(gaussianPi n) ∂(gaussianPi n) := by
    simpa [T] using
      (sum_sq_applyTensor_barycenter_eq_integral_prod
        (M := projPerpMatrix θ) f hf)
  have hleft :
      ∫ θ, ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
          ∂(sphereLaw n) =
        ∫ θ, ∫ x, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(gaussianPi n) ∂(sphereLaw n) := by
    apply integral_congr_ae
    filter_upwards [] with θ
    exact hpoint θ
  have hHx : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ y, T z.1 z.2 y ∂(gaussianPi n))
      ((sphereLaw n).prod (gaussianPi n)) :=
    hT1.integral_prod_left
  have hswap_outer :
      (∫ θ, ∫ x, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(gaussianPi n) ∂(sphereLaw n)) =
        ∫ x, ∫ θ, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(sphereLaw n) ∂(gaussianPi n) := by
    have huncurry : Integrable
        (Function.uncurry (fun θ x => ∫ y, T θ x y ∂(gaussianPi n)))
        ((sphereLaw n).prod (gaussianPi n)) := by
      change Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ y, T z.1 z.2 y ∂(gaussianPi n))
        ((sphereLaw n).prod (gaussianPi n))
      exact hHx
    exact integral_integral_swap huncurry
  have hswap_inner : ∀ᵐ x ∂(gaussianPi n),
      (∫ θ, ∫ y, T θ x y ∂(gaussianPi n) ∂(sphereLaw n)) =
        ∫ y, ∫ θ, T θ x y ∂(sphereLaw n) ∂(gaussianPi n) := by
    filter_upwards [hT2.prod_right_ae] with x hx
    have hx' : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => T z.1 x z.2)
        ((sphereLaw n).prod (gaussianPi n)) := by
      have hswap := hx.swap
      simpa [Function.comp_def] using hswap
    exact integral_integral_swap hx'
  have hright :
      (∫ x, ∫ θ, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(sphereLaw n) ∂(gaussianPi n)) =
        ∫ x, ∫ y, ∫ θ, T θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
    apply integral_congr_ae
    exact hswap_inner
  have hkernel (x y : Fin n → ℝ) :
      ∫ θ, T θ x y ∂(sphereLaw n) =
        projectedHermiteKernel (k := k) x y * (f x * f y) := by
    dsimp [T, projectedHermiteKernel]
    rw [integral_mul_const]
  calc
    ∫ θ, ∑ I : Fin k → Fin n,
        (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n) =
        ∫ θ, ∫ x, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(gaussianPi n) ∂(sphereLaw n) := hleft
    _ = ∫ x, ∫ θ, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(sphereLaw n) ∂(gaussianPi n) := hswap_outer
    _ = ∫ x, ∫ y, ∫ θ, T θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := hright
    _ = ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
          ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      exact hkernel x y

lemma test_integral_sum
    {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Fintype ι] {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    [SFinite μ] [SFinite ν] [SFinite ξ]
    (a : α → ι → β → ℝ) (b : α → ι → γ → ℝ)
    (h : ∀ i, Integrable
      (fun z : (α × β) × γ => a z.1.1 i z.1.2 * b z.1.1 i z.2)
      ((μ.prod ν).prod ξ)) :
    ∫ t, ∑ i : ι, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
      ∫ x, ∫ y, ∫ t, ∑ i : ι, a t i x * b t i y ∂μ ∂ξ ∂ν := by
  classical
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((μ.prod ν).prod ξ) (μ.prod (ν.prod ξ)) :=
    measurePreserving_prodAssoc μ ν ξ
  have hassoc (i : ι) : Integrable
      (fun z : α × (β × γ) => a z.1 i z.2.1 * b z.1 i z.2.2)
      (μ.prod (ν.prod ξ)) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable
      (fun z : (α × β) × γ => a z.1.1 i z.1.2 * b z.1.1 i z.2)
      ((μ.prod ν).prod ξ)
    exact h i
  have hprodint (i : ι) :
      Integrable
        (fun t => (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ)) μ := by
    have hi := (hassoc i).integral_prod_left
    convert hi using 1
    funext t
    exact (integral_prod_mul (a t i) (b t i)).symm
  have hsingle (i : ι) :
      ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
        ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν := by
    have hfirst :
        ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
          ∫ t, ∫ z : β × γ, a t i z.1 * b t i z.2 ∂(ν.prod ξ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (integral_prod_mul (a t i) (b t i)).symm
    have hswap :
        (∫ t, ∫ z : β × γ, a t i z.1 * b t i z.2 ∂(ν.prod ξ) ∂μ) =
          ∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) :=
      integral_integral_swap (hassoc i)
    have hright :
        (∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν := by
      exact integral_prod _ (hassoc i).integral_prod_right
    exact hfirst.trans (hswap.trans hright)
  have hleft :
      ∫ t, ∑ i : ι, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
        ∑ i : ι, ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ := by
    simpa only [Finset.sum_apply] using
      (integral_finsetSum (μ := μ) (Finset.univ : Finset ι)
        (fun i hi => hprodint i))
  have hright :
      (∑ i : ι, ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν) =
        ∫ x, ∫ y, ∫ t, ∑ i : ι, a t i x * b t i y ∂μ ∂ξ ∂ν := by
    have hzi (i : ι) :
        Integrable
          (fun z : β × γ => ∫ t, a t i z.1 * b t i z.2 ∂μ)
          (ν.prod ξ) :=
      (hassoc i).integral_prod_right
    have hsumz :
        Integrable
          (fun z : β × γ => ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ)
          (ν.prod ξ) := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum (μ := ν.prod ξ) (Finset.univ : Finset ι)
          (fun i hi => hzi i))
    have haei : ∀ i : ι, ∀ᵐ z : β × γ ∂(ν.prod ξ),
        Integrable (fun t => a t i z.1 * b t i z.2) μ :=
      fun i => (hassoc i).prod_left_ae
    have haeall : ∀ᵐ z : β × γ ∂(ν.prod ξ), ∀ i : ι,
        Integrable (fun t => a t i z.1 * b t i z.2) μ :=
      (ae_all_iff.mpr haei)
    have hsumz_integral :
        (∫ z : β × γ, ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∑ i : ι, ∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := by
      simpa only [Finset.sum_apply] using
        (integral_finsetSum (μ := ν.prod ξ) (Finset.univ : Finset ι)
          (fun i hi => hzi i))
    have hinner :
        (∫ z : β × γ, ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∫ z : β × γ, ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := by
      apply integral_congr_ae
      filter_upwards [haeall] with z hz
      exact (integral_finsetSum (μ := μ) (Finset.univ : Finset ι)
        (fun i hi => hz i)).symm
    have hsumz' : Integrable
        (fun z : β × γ => ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ)
        (ν.prod ξ) :=
      hsumz.congr (by
        filter_upwards [haeall] with z hz
        exact (integral_finsetSum (μ := μ) (Finset.univ : Finset ι)
          (fun i hi => hz i)).symm)
    have hprod :
        (∫ z : β × γ, ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∫ x, ∫ y, ∫ t, ∑ i : ι, a t i x * b t i y ∂μ ∂ξ ∂ν :=
      integral_prod _ hsumz'
    exact (calc
      (∑ i : ι, ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν) =
          ∑ i : ι, ∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (integral_prod _ (hzi i)).symm
      _ = ∫ z : β × γ, ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) :=
        hsumz_integral.symm
      _ = ∫ z : β × γ, ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := hinner
      _ = _ := hprod
    )
  calc
    ∫ t, ∑ i : ι, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
        ∑ i : ι, ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ := hleft
    _ = ∑ i : ι, ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hsingle i
    _ = _ := hright

lemma test_h2_one_slab
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n) =
      ∫ x, ∫ y, f x * f y *
        ((Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n))
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin k → Fin n) → (Fin k → Fin n) → ℝ :=
    fun θ I J L =>
      (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun J x => f x * hermiteTensorEntry x J
  let slabSource : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin n → ℝ) → ℝ :=
    fun θ J x => if |x ⬝ᵥ θ| ≤ ε then source J x else 0
  let a : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I x => if |x ⬝ᵥ θ| ≤ ε then
      f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I else 0
  let b : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I y => f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
  have hsource_int (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi (multIdx J))
  have hsource_meas (J : Fin k → Fin n) : Measurable (source J) := by
    dsimp [source]
    exact hfmeas.mul (measurable_hermiteTensorEntry J)
  have hdot_meas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hslab_set : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.2 ⬝ᵥ z.1| ≤ ε} := by
    exact measurableSet_le (measurable_abs.comp hdot_meas) measurable_const
  have hslab_meas (J : Fin k → Fin n) :
      Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2) := by
    dsimp [slabSource]
    exact Measurable.ite hslab_set (hsource_meas J |>.comp measurable_snd)
      measurable_const
  have hslab_int (J : Fin k → Fin n) :
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2)
        ((sphereLaw n).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => source J z.2)
        ((sphereLaw n).prod (gaussianPi n)) :=
      (hsource_int J).comp_snd (sphereLaw n)
    apply hbase.mono (hslab_meas J).aestronglyMeasurable
    filter_upwards [] with z
    by_cases h : |z.2 ⬝ᵥ z.1| ≤ ε <;>
      simp [slabSource, h, Real.norm_eq_abs]
  have hproj_entry (θ : Fin n → ℝ) (a₁ b₁ : Fin n)
      (hθ : ∀ i, |θ i| ≤ 1) :
      ‖projPerpMatrix θ a₁ b₁‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a₁ = b₁ then (1 : ℝ) else 0) - θ a₁ * θ b₁‖ ≤
          ‖(if a₁ = b₁ then (1 : ℝ) else 0)‖ + ‖θ a₁ * θ b₁‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a₁‖ * ‖θ b₁‖) := by
        gcongr
        · by_cases hab : a₁ = b₁ <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a₁
        · simpa [Real.norm_eq_abs] using hθ b₁
      _ = 2 := by norm_num
  have hcoeff_meas (I J L : Fin k → Fin n) :
      Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
    dsimp [coeff]
    exact (Finset.measurable_prod _ (fun r _ =>
      (measurable_matrix_entry (J r) (I r)).comp measurable_projPerpMatrix)).mul
      (Finset.measurable_prod _ (fun r _ =>
        (measurable_matrix_entry (L r) (I r)).comp measurable_projPerpMatrix))
  have hcoeff_bound (I J L : Fin k → Fin n) :
      ∀ᵐ θ ∂(sphereLaw n), ‖coeff θ I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hproj_entry θ (K r) (I r) hθ)
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hcoeff_bound_prod (I J L : Fin k → Fin n) :
      ∀ᵐ z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
        ∂(((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)),
        ‖coeff z.1.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    have hcoeff_bound_first :
        ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂((sphereLaw n).prod (gaussianPi n)),
          ‖coeff z.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
      apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
      · filter_upwards [hcoeff_bound I J L] with θ hθ
        exact Filter.Eventually.of_forall (fun z => hθ)
      · have h : Measurable
            (fun z : (Fin n → ℝ) × (Fin n → ℝ) => coeff z.1 I J L) :=
          (hcoeff_meas I J L).comp measurable_fst
        exact measurableSet_le h.norm measurable_const
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hcoeff_bound_first] with z hz
      exact Filter.Eventually.of_forall (fun y => hz)
    · have h : Measurable
          (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            coeff z.1.1 I J L) :=
        (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
      exact measurableSet_le h.norm measurable_const
  have hterm (I J L : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L *
            (slabSource z.1.1 J z.1.2 * source L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          slabSource z.1.1 J z.1.2 * source L z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) :=
      (hslab_int J).mul_prod (hsource_int L)
    have hcoef3 : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L) :=
      (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
    exact hbase.bdd_mul hcoef3.aestronglyMeasurable (hcoeff_bound_prod I J L)
  have hglobal (I : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          a z.1.1 I z.1.2 * b z.1.1 I z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hsum : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.1.1 I J L *
              (slabSource z.1.1 J z.1.2 * source L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum
          (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
          (Finset.univ : Finset (Fin k → Fin n))
          (fun J hJ => by
            simpa only [Finset.sum_apply] using
              (integrable_finsetSum
                (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
                (Finset.univ : Finset (Fin k → Fin n))
                (fun L hL => hterm I J L))))
    convert hsum using 1
    funext z
    dsimp [a, b]
    by_cases hs : |z.1.2 ⬝ᵥ z.1.1| ≤ ε
    · simp [hs, slabSource, source, coeff, applyTensor]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J hJ
      apply Finset.sum_congr rfl
      intro L hL
      ring
    · simp [hs, slabSource]
  have hbase := test_integral_sum
    (μ := sphereLaw n) (ν := gaussianPi n) (ξ := gaussianPi n)
    (a := a) (b := b) hglobal
  let K : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun θ x y => if |x ⬝ᵥ θ| ≤ ε then
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
    else 0
  have hpoint (θ x y : Fin n → ℝ) :
      ∑ I : Fin k → Fin n, a θ I x * b θ I y =
        f x * f y * K θ x y := by
    dsimp [a, b, K]
    by_cases hs : |x ⬝ᵥ θ| ≤ ε
    · simp only [ite_eq_left hs]
      calc
        ∑ I : Fin k → Fin n,
            (f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) *
              (f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) =
            ∑ I : Fin k → Fin n,
              f x * f y *
                (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) := by
                apply Finset.sum_congr rfl
                intro I hI
                ring
        _ = f x * f y *
            ∑ I : Fin k → Fin n,
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I := by
                rw [Finset.mul_sum]
    · simp only [ite_eq_right hs]
      simp
  have hbase' :
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n) =
        ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
    calc
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n) =
          ∫ x, ∫ y, ∫ θ, ∑ I : Fin k → Fin n, a θ I x * b θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        simpa [a, b] using hbase
      _ = ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        apply integral_congr_ae
        filter_upwards [] with y
        apply integral_congr_ae
        filter_upwards [] with θ
        exact hpoint θ x y
  let c : ℝ := Real.sqrt (2 * Real.pi) / ε
  calc
    c *
          ∫ θ : Fin n → ℝ,
            ∑ I : Fin k → Fin n,
              (∫ x, if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
              else 0 ∂(gaussianPi n)) *
                (∫ y, f y * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry y) I ∂(gaussianPi n))
            ∂(sphereLaw n) =
        c * (∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n)) :=
      congrArg (fun z => c * z) hbase'
    _ = ∫ x, c * (∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n)) ∂(gaussianPi n) := by
      exact (integral_const_mul c (fun x => ∫ y, ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n) ∂(gaussianPi n))).symm
    _ = ∫ x, ∫ y, c * (∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n)) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_const_mul c (fun y => ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n))).symm
    _ = ∫ x, ∫ y, c * (f x * f y * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [integral_const_mul]
    _ = ∫ x, ∫ y, f x * f y * (c * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by
      simp [K, c]

lemma test_h1_two_slab
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) =
      ∫ x, ∫ y, f x * f y *
        ((Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n))
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin k → Fin n) → (Fin k → Fin n) → ℝ :=
    fun θ I J L =>
      (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun J x => f x * hermiteTensorEntry x J
  let slabSource : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin n → ℝ) → ℝ :=
    fun θ J x => if |x ⬝ᵥ θ| ≤ ε then source J x else 0
  let a : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I x => if |x ⬝ᵥ θ| ≤ ε then
      f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I else 0
  let b : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I y => if |y ⬝ᵥ θ| ≤ ε then
      f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I else 0
  have hsource_int (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi (multIdx J))
  have hsource_meas (J : Fin k → Fin n) : Measurable (source J) := by
    dsimp [source]
    exact hfmeas.mul (measurable_hermiteTensorEntry J)
  have hdot_meas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hslab_set : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.2 ⬝ᵥ z.1| ≤ ε} := by
    exact measurableSet_le (measurable_abs.comp hdot_meas) measurable_const
  have hslab_meas (J : Fin k → Fin n) :
      Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2) := by
    dsimp [slabSource]
    exact Measurable.ite hslab_set (hsource_meas J |>.comp measurable_snd)
      measurable_const
  have hslab_int (J : Fin k → Fin n) :
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2)
        ((sphereLaw n).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => source J z.2)
        ((sphereLaw n).prod (gaussianPi n)) :=
      (hsource_int J).comp_snd (sphereLaw n)
    apply hbase.mono (hslab_meas J).aestronglyMeasurable
    filter_upwards [] with z
    by_cases h : |z.2 ⬝ᵥ z.1| ≤ ε <;>
      simp [slabSource, h, Real.norm_eq_abs]
  have hproj_entry (θ : Fin n → ℝ) (a₁ b₁ : Fin n)
      (hθ : ∀ i, |θ i| ≤ 1) :
      ‖projPerpMatrix θ a₁ b₁‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a₁ = b₁ then (1 : ℝ) else 0) - θ a₁ * θ b₁‖ ≤
          ‖(if a₁ = b₁ then (1 : ℝ) else 0)‖ + ‖θ a₁ * θ b₁‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a₁‖ * ‖θ b₁‖) := by
        gcongr
        · by_cases hab : a₁ = b₁ <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a₁
        · simpa [Real.norm_eq_abs] using hθ b₁
      _ = 2 := by norm_num
  have hcoeff_meas (I J L : Fin k → Fin n) :
      Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
    dsimp [coeff]
    exact (Finset.measurable_prod _ (fun r _ =>
      (measurable_matrix_entry (J r) (I r)).comp measurable_projPerpMatrix)).mul
      (Finset.measurable_prod _ (fun r _ =>
        (measurable_matrix_entry (L r) (I r)).comp measurable_projPerpMatrix))
  have hcoeff_bound (I J L : Fin k → Fin n) :
      ∀ᵐ θ ∂(sphereLaw n), ‖coeff θ I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hproj_entry θ (K r) (I r) hθ)
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hcoeff_bound_prod (I J L : Fin k → Fin n) :
      ∀ᵐ z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
        ∂(((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)),
        ‖coeff z.1.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    have hcoeff_bound_first :
        ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂((sphereLaw n).prod (gaussianPi n)),
          ‖coeff z.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
      apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
      · filter_upwards [hcoeff_bound I J L] with θ hθ
        exact Filter.Eventually.of_forall (fun z => hθ)
      · have h : Measurable
            (fun z : (Fin n → ℝ) × (Fin n → ℝ) => coeff z.1 I J L) :=
          (hcoeff_meas I J L).comp measurable_fst
        exact measurableSet_le h.norm measurable_const
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hcoeff_bound_first] with z hz
      exact Filter.Eventually.of_forall (fun y => hz)
    · have h : Measurable
          (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            coeff z.1.1 I J L) :=
        (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
      exact measurableSet_le h.norm measurable_const
  have hterm (I J L : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L *
            (slabSource z.1.1 J z.1.2 * slabSource z.1.1 L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hslab_le (M : Fin k → Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖slabSource z.1 M z.2‖ ≤ ‖source M z.2‖ := by
      by_cases hz : |z.2 ⬝ᵥ z.1| ≤ ε
      · simp only [slabSource, hz, if_true, le_refl]
      · simpa only [slabSource, hz, if_false, norm_zero] using norm_nonneg (source M z.2)
    have hcoef3 : Measurable (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        coeff z.1.1 I J L) :=
      (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
    exact integrable_bounded_weighted_pair_prod (hsource_int J) (hsource_int L)
      (hslab_meas J) (hslab_meas L) (hslab_le J) (hslab_le L)
      hcoef3 (hcoeff_bound_prod I J L)
  have hglobal (I : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          a z.1.1 I z.1.2 * b z.1.1 I z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hsum : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.1.1 I J L *
              (slabSource z.1.1 J z.1.2 * slabSource z.1.1 L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum
          (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
          (Finset.univ : Finset (Fin k → Fin n))
          (fun J hJ => by
            simpa only [Finset.sum_apply] using
              (integrable_finsetSum
                (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
                (Finset.univ : Finset (Fin k → Fin n))
                (fun L hL => hterm I J L))))
    convert hsum using 1
    funext z
    dsimp [a, b]
    by_cases hsx : |z.1.2 ⬝ᵥ z.1.1| ≤ ε
    · by_cases hsy : |z.2 ⬝ᵥ z.1.1| ≤ ε
      · simp [hsx, hsy, slabSource, source, coeff, applyTensor]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro J hJ
        apply Finset.sum_congr rfl
        intro L hL
        ring
      · simp [hsx, hsy, slabSource]
    · simp [hsx, slabSource]
  have hbase := test_integral_sum
    (μ := sphereLaw n) (ν := gaussianPi n) (ξ := gaussianPi n)
    (a := a) (b := b) hglobal
  let K : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun θ x y => if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
    else 0
  have hpoint (θ x y : Fin n → ℝ) :
      ∑ I : Fin k → Fin n, a θ I x * b θ I y =
        f x * f y * K θ x y := by
    dsimp [a, b, K]
    by_cases hsx : |x ⬝ᵥ θ| ≤ ε
    · by_cases hsy : |y ⬝ᵥ θ| ≤ ε
      · have hboth : |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε := ⟨hsx, hsy⟩
        simp only [ite_eq_left hsx, ite_eq_left hsy, ite_eq_left hboth]
        calc
          ∑ I : Fin k → Fin n,
              (f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) *
                (f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) =
              ∑ I : Fin k → Fin n,
                f x * f y *
                  (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                    applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) := by
            apply Finset.sum_congr rfl
            intro I hI
            ring
          _ = f x * f y *
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I := by
            rw [Finset.mul_sum]
      · have hnot : ¬ (|x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε) := by
          intro h
          exact hsy h.2
        simp [hsx, hsy]
    · have hnot : ¬ (|x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε) := by
        intro h
        exact hsx h.1
      simp [hsx]
  have hbase' :
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) =
        ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
    calc
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) =
          ∫ x, ∫ y, ∫ θ, ∑ I : Fin k → Fin n, a θ I x * b θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        simpa [a, b] using hbase
      _ = ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        apply integral_congr_ae
        filter_upwards [] with y
        apply integral_congr_ae
        filter_upwards [] with θ
        exact hpoint θ x y
  let c : ℝ := Real.pi / (2 * ε ^ 2)
  calc
    c *
          ∫ θ : Fin n → ℝ,
            ∑ I : Fin k → Fin n,
              (∫ x, if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
              else 0 ∂(gaussianPi n)) *
                (∫ y, if |y ⬝ᵥ θ| ≤ ε then
                  f y * applyTensor (projPerpMatrix θ)
                    (hermiteTensorEntry y) I
                else 0 ∂(gaussianPi n))
            ∂(sphereLaw n) =
        c * (∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n)) :=
      congrArg (fun z => c * z) hbase'
    _ = ∫ x, c * (∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n)) ∂(gaussianPi n) := by
      exact (integral_const_mul c (fun x => ∫ y, ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n) ∂(gaussianPi n))).symm
    _ = ∫ x, ∫ y, c * (∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n)) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_const_mul c (fun y => ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n))).symm
    _ = ∫ x, ∫ y, c * (f x * f y * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [integral_const_mul]
    _ = ∫ x, ∫ y, f x * f y * (c * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by
      simp [K, c]

/-- The finite-`ε` quadratic form of Proposition 6.2.1, written as the combination of the three
source kernel forms. The three forms are kept separate on the right-hand side; the estimate for
arbitrary sources identifies their joint kernel and takes the limit `ε → 0`. -/

lemma test_full_finite_epsilon_quadratic_form
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) -
      2 * ((Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n)) +
      ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n) =
      (∫ x, ∫ y, f x * f y *
        ((Real.pi / (2 * ε ^ 2)) *
          (∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n)))
        ∂(gaussianPi n) ∂(gaussianPi n)) -
      2 * (∫ x, ∫ y, f x * f y *
        ((Real.sqrt (2 * Real.pi) / ε) *
          (∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n)))
        ∂(gaussianPi n) ∂(gaussianPi n)) +
      ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  have h1 := test_h1_two_slab (k := k) hn f hf hfmeas ε
  have h2 := test_h2_one_slab (k := k) hn f hf hfmeas ε
  have h3 := test_h3_integrated (k := k) hn f hf
  rw [h1, h2, h3]

/-- The pointwise two-slab limit (`h₁`) in the canonical polynomial coordinates. -/

lemma test_canonical_h1_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    ∃ Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) = normalizePi x ∧
        Q *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
            (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = normalizePi y ∧
        Filter.Tendsto
          (fun ε : ℝ =>
            (Real.pi / (2 * ε ^ 2)) *
              ∫ θ,
                (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
                  ∑ I : Fin k → Fin (N + 2),
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) x) I *
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) y) I
                else 0) ∂(sphereLaw (N + 2)))
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
          (𝓝 (((N : ℝ) /
            (radialNorm x * radialNorm y *
              Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH1Polynomial (N := N) (k := k)))) := by
  let axis : Fin (N + 2) := canonicalDoubleAxisIndex N
  let plane : Fin (N + 2) := canonicalDoublePlaneIndex N
  let ρ : ℝ := normalizePi x ⬝ᵥ normalizePi y
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have haxis_plane : axis ≠ plane := by
    simpa [axis, plane] using canonicalDoubleAxisIndex_ne_planeIndex N
  have hplane_axis : plane ≠ axis := haxis_plane.symm
  obtain ⟨Q, hQ, hQx, hQy, hlim⟩ :=
    exists_projectedHermiteKernel_two_slab_limit hN hx hy hxy
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hxy
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hax : 0 < radialNorm x := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hay : 0 < radialNorm y := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hy)
  have haxis : canonicalAxisVector axis (radialNorm x) =
      radialNorm x • Pi.single axis (1 : ℝ) := by
    funext i
    by_cases hi : i = axis
    · subst i
      simp [canonicalAxisVector]
    · simp [canonicalAxisVector, hi]
  have hplane : canonicalPlaneVector axis plane (radialNorm y * ρ)
        (radialNorm y * δ) =
      radialNorm y • Gaussian.stdPair ρ axis plane := by
    funext i
    by_cases hi : i = axis
    · subst i
      simp [canonicalPlaneVector, Gaussian.stdPair, hplane_axis]
    · by_cases hi' : i = plane
      · subst i
        simp [canonicalPlaneVector, Gaussian.stdPair, δ, hi]
      · simp [canonicalPlaneVector, Gaussian.stdPair, hi, hi']
  have hxrad : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hyrad : radialNorm y • normalizePi y = y := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
  have hcanonx : Q *ᵥ canonicalAxisVector axis (radialNorm x) = x := by
    have hQx' : Q *ᵥ Pi.single axis (1 : ℝ) = normalizePi x := by
      simpa [axis, canonicalDoubleAxisIndex] using hQx
    calc
      Q *ᵥ canonicalAxisVector axis (radialNorm x) =
          Q *ᵥ (radialNorm x • Pi.single axis (1 : ℝ)) := by rw [haxis]
      _ = radialNorm x • (Q *ᵥ Pi.single axis (1 : ℝ)) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm x • normalizePi x := by rw [hQx']
      _ = x := hxrad
  have hcanony : Q *ᵥ canonicalPlaneVector axis plane (radialNorm y * ρ)
        (radialNorm y * δ) = y := by
    calc
      Q *ᵥ canonicalPlaneVector axis plane (radialNorm y * ρ)
          (radialNorm y * δ) =
          Q *ᵥ (radialNorm y • Gaussian.stdPair ρ axis plane) := by
            rw [hplane]
      _ = radialNorm y • (Q *ᵥ Gaussian.stdPair ρ axis plane) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm y • normalizePi y := by
        have hQy' : Q *ᵥ Gaussian.stdPair ρ axis plane = normalizePi y := by
          simpa [ρ, axis, plane, canonicalDoubleAxisIndex,
            canonicalDoublePlaneIndex] using hQy
        rw [hQy']
      _ = y := hyrad
  have hcanonical :
      (∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) y) I
        ∂(equatorialLaw2 N)) =
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm x)
          (radialNorm y * ρ) (radialNorm y * δ))
        (canonicalH1Polynomial (N := N) (k := k)) := by
    have h := integral_projectedHermiteKernel_two_slab_frame_eq_canonicalH1Polynomial
      (N := N) (k := k) hN Q hQ (radialNorm x) (radialNorm y * ρ)
        (radialNorm y * δ)
    rw [hcanonx, hcanony] at h
    exact h
  rw [hcanonical] at hlim
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · simpa [axis] using hQx
  · simpa [ρ, axis, plane] using hQy
  · simpa [ρ, δ] using hlim

/-- The pointwise one-slab limit (`h₂`), evaluated as the equatorial section polynomial at a fixed
axis. -/

lemma test_h2_section_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 1) → ℝ} (hx : x ≠ 0) :
    ∃ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.last N) (1 : ℝ) = normalizePi x ∧
        Filter.Tendsto
          (fun ε : ℝ =>
            (Real.sqrt (2 * Real.pi) / ε) *
              ∫ θ,
                (if |x ⬝ᵥ θ| ≤ ε then
                  ∑ I : Fin k → Fin (N + 1),
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) x) I *
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) y) I
                else 0) ∂(sphereLaw (N + 1)))
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
          (𝓝 ((Real.sqrt (2 * Real.pi) / radialNorm x) *
            ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              (∫ z, radialNorm z ∂(gaussianPi N)) *
                MvPolynomial.eval
                  (Q.transpose *ᵥ y)
                  (equatorialProjectedHermiteSectionPolynomial (k := k)
                    (Fin.last N)
                    (canonicalAxisVector (Fin.last N) (radialNorm x)))))) := by
  let l : Fin (N + 1) := Fin.last N
  let x₀ : Fin (N + 1) → ℝ := canonicalAxisVector l (radialNorm x)
  obtain ⟨Q, hQ, hQmap, hlim⟩ :=
    exists_projectedHermiteKernel_one_slab_limit hN hx
  have hQmap' : Q *ᵥ Pi.single l (1 : ℝ) = normalizePi x := by
    simpa [l] using hQmap
  have hax : 0 < radialNorm x := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have haxis : x₀ = radialNorm x • Pi.single l (1 : ℝ) := by
    funext i
    by_cases hi : i = l
    · subst i
      simp [x₀, canonicalAxisVector]
    · simp [x₀, canonicalAxisVector, hi]
  have hxrad : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hx₀ : Q *ᵥ x₀ = x := by
    calc
      Q *ᵥ x₀ = Q *ᵥ (radialNorm x • Pi.single l (1 : ℝ)) := by rw [haxis]
      _ = radialNorm x • (Q *ᵥ Pi.single l (1 : ℝ)) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm x • normalizePi x := by rw [hQmap']
      _ = x := hxrad
  let z : Fin (N + 1) → ℝ := Q.transpose *ᵥ y
  have hQQt : Q * Q.transpose = 1 := by
    simpa [IsCoIsometry] using hQ
  have hz : Q *ᵥ z = y := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, hQQt]
    simp
  have hrot :
      (∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) y) I
        ∂(equatorialLaw N l)) =
      MvPolynomial.eval z
        (equatorialProjectedHermiteSectionPolynomial (k := k) l x₀) := by
    calc
      (∫ θ : Fin (N + 1) → ℝ,
          ∑ I : Fin k → Fin (N + 1),
            applyTensor (projPerpMatrix (Q *ᵥ θ))
                (hermiteTensorEntry (k := k) x) I *
              applyTensor (projPerpMatrix (Q *ᵥ θ))
                (hermiteTensorEntry (k := k) y) I
          ∂(equatorialLaw N l)) =
          ∫ θ : Fin (N + 1) → ℝ,
            ∑ I : Fin k → Fin (N + 1),
              applyTensor (projPerpMatrix (Q *ᵥ θ))
                  (hermiteTensorEntry (k := k) (Q *ᵥ x₀)) I *
                applyTensor (projPerpMatrix (Q *ᵥ θ))
                  (hermiteTensorEntry (k := k) (Q *ᵥ z)) I
            ∂(equatorialLaw N l) := by rw [hx₀, hz]
      _ = ∫ θ : Fin (N + 1) → ℝ,
            ∑ I : Fin k → Fin (N + 1),
              applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) x₀) I *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) z) I
            ∂(equatorialLaw N l) :=
        integral_projectedHermiteKernel_integrand_mulVec_invariant
          (equatorialLaw N l) hQ x₀ z
      _ = MvPolynomial.eval z
          (equatorialProjectedHermiteSectionPolynomial (k := k) l x₀) :=
        (eval_equatorialProjectedHermiteSectionPolynomial hN l x₀ z).symm
  rw [hrot] at hlim
  refine ⟨Q, hQ, hQmap, ?_⟩
  simpa [z, l, x₀] using hlim

/-- The one-slab limit for an arbitrary nonzero `x`, with a given rotation `Q` sending the last
axis to `x / ‖x‖`. The existential statement in `UniqueGames.EldanMoshkovitz.Slab.ArbitraryLimit`
suffices for a bare limit, but the source-level Proposition 6.2.3 needs a rotation that
simultaneously puts the source pair in canonical plane coordinates. The proof is the same
polar-coordinate calculation. -/
lemma scratch_tendsto_slab_integral_of_nonzero_of_Q
    {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ} (hx : x ≠ 0)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G)
    (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hQ : IsCoIsometry Q)
    (hQmap : Q *ᵥ Pi.single (Fin.last N) (1 : ℝ) = normalizePi x) :
    Filter.Tendsto
      (fun ε : ℝ =>
        (1 / ε) * ∫ θ,
          (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 ((1 / radialNorm x) *
        ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw N (Fin.last N))))) := by
  have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 :=
    (Real.sqrt_ne_zero').2 (dotProduct_self_pos hx)
  have hdecomp : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, normalizePi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hrpos : 0 < radialNorm x := by
    dsimp [radialNorm]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  let H : (Fin (N + 1) → ℝ) → ℝ := fun φ => G (Q *ᵥ φ)
  have hQcont : Continuous (fun φ : Fin (N + 1) → ℝ => Q *ᵥ φ) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (continuous_apply j))
  have hH : Continuous H := by
    dsimp [H]
    exact hG.comp hQcont
  have hdot : ∀ φ : Fin (N + 1) → ℝ,
      x ⬝ᵥ (Q *ᵥ φ) = radialNorm x * φ (Fin.last N) := by
    intro φ
    calc
      x ⬝ᵥ (Q *ᵥ φ) =
          (radialNorm x • normalizePi x) ⬝ᵥ (Q *ᵥ φ) := by rw [hdecomp]
      _ = radialNorm x * (normalizePi x ⬝ᵥ (Q *ᵥ φ)) := by
        rw [smul_dotProduct]
        rfl
      _ = radialNorm x *
          ((Q *ᵥ Pi.single (Fin.last N) 1) ⬝ᵥ (Q *ᵥ φ)) := by rw [hQmap]
      _ = radialNorm x *
          ((Pi.single (Fin.last N) 1) ⬝ᵥ φ) := by
        rw [dotProduct_mulVec_mulVec hQ]
      _ = radialNorm x * φ (Fin.last N) := by
        rw [single_dotProduct_one]
  have hsource : ∀ ε : ℝ,
      ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
          ∂(sphereLaw (N + 1)) =
        ∫ φ, (if |φ (Fin.last N)| ≤ ε / radialNorm x then
          H φ else 0) ∂(sphereLaw (N + 1)) := by
    intro ε
    have hdotmeas : Measurable (fun θ : Fin (N + 1) → ℝ => x ⬝ᵥ θ) := by
      simpa [dotProduct_comm] using (measurable_dotProduct_right x)
    have hcond : MeasurableSet
        {θ : Fin (N + 1) → ℝ | |x ⬝ᵥ θ| ≤ ε} := by
      exact measurableSet_le (measurable_abs.comp hdotmeas) measurable_const
    have hmeas : Measurable (fun θ : Fin (N + 1) → ℝ =>
        if |x ⬝ᵥ θ| ≤ ε then G θ else 0) := by
      exact Measurable.ite hcond hG.measurable measurable_const
    have hrot := integral_comp_mulVec_sphereLaw hQ
      (G := fun θ => if |x ⬝ᵥ θ| ≤ ε then G θ else 0) hmeas
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with φ
    rw [hdot]
    have heq : (|radialNorm x * φ (Fin.last N)| ≤ ε) ↔
        (|φ (Fin.last N)| ≤ ε / radialNorm x) := by
      rw [abs_mul, abs_of_pos hrpos]
      simpa [mul_comm] using (le_div_iff₀ hrpos).symm
    simp only [heq]
    rfl
  have hcoord := tendsto_coordinate_slab_integral_equatorialLaw hN hH
  have hscale : Tendsto (fun ε : ℝ => ε / radialNorm x)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (id : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id
      have h0 : Tendsto (fun ε : ℝ => ε / radialNorm x)
          (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hid.div_const (radialNorm x)
      exact h0.mono_left
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp hε) hrpos)
  have hcomp := hcoord.comp hscale
  have hscaled : Tendsto
      (fun ε : ℝ =>
        (1 / radialNorm x) *
          ((1 / (ε / radialNorm x)) *
            ∫ φ, (if |φ (Fin.last N)| ≤ ε / radialNorm x then
              H φ else 0) ∂(sphereLaw (N + 1))))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 ((1 / radialNorm x) *
        ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ y, radialNorm y ∂(gaussianPi N)) *
            ∫ θ, H θ ∂(equatorialLaw N (Fin.last N))))) := by
    simpa [Function.comp_def] using
      (hcomp.const_mul (1 / radialNorm x))
  have hcongr :
      (fun ε : ℝ =>
        (1 / radialNorm x) *
          ((1 / (ε / radialNorm x)) *
            ∫ φ, (if |φ (Fin.last N)| ≤ ε / radialNorm x then
              H φ else 0) ∂(sphereLaw (N + 1)))) =ᶠ[
            𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)]
      (fun ε : ℝ =>
        (1 / ε) * ∫ θ,
          (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hsource ε]
    field_simp [ne_of_gt (Set.mem_Ioi.mp hε), ne_of_gt hrpos]
  refine hscaled.congr' hcongr

/-- The one-slab limit with the canonical plane rotation: the source pair is put into the two
canonical coordinates, so the equatorial integral is a `canonicalH2Polynomial` evaluation. -/
lemma scratch_projectedHermite_one_slab_canonical_pair_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    ∃ Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ) = normalizePi x ∧
        Q *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
            (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)) = normalizePi y ∧
      Filter.Tendsto
        (fun ε : ℝ =>
          (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) x) I *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) y) I
            else 0) ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 ((Real.sqrt (2 * Real.pi) / radialNorm x) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH2Polynomial (N := N + 1) (k := k) (Fin.last (N + 1))
                (Fin.castSucc (Fin.last N)))))) := by
  let l : Fin (N + 2) := Fin.last (N + 1)
  let m : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let ρ : ℝ := normalizePi x ⬝ᵥ normalizePi y
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hlm : l ≠ m := by
    dsimp [l, m]
    exact (Fin.castSucc_ne_last (Fin.last N)).symm
  have hunitx : normalizePi x ⬝ᵥ normalizePi x = 1 :=
    dotProduct_self_normalizePi hx
  have hunity : normalizePi y ⬝ᵥ normalizePi y = 1 :=
    dotProduct_self_normalizePi hy
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hxy
  have hρle : ρ ^ 2 ≤ 1 := le_of_lt hρsq
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hax : 0 < radialNorm x :=
    Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hay : 0 < radialNorm y :=
    Real.sqrt_pos.2 (dotProduct_self_pos hy)
  obtain ⟨Q, hQ', hQx, hQy⟩ :=
    Gaussian.exists_orthogonal_mulVec_stdPair hunitx hunity hlm
  have hQ : IsCoIsometry Q := by
    simpa [IsCoIsometry] using hQ'
  have haxis : canonicalAxisVector l (radialNorm x) =
      radialNorm x • Pi.single l (1 : ℝ) := by
    funext i
    by_cases hi : i = l
    · subst i
      simp [canonicalAxisVector]
    · simp [canonicalAxisVector, hi]
  have hplane : canonicalPlaneVector l m (radialNorm y * ρ)
        (radialNorm y * δ) =
      radialNorm y • Gaussian.stdPair ρ l m := by
    funext i
    by_cases hi : i = l
    · subst i
      simp [canonicalPlaneVector, Gaussian.stdPair, hlm.symm]
    · by_cases hi' : i = m
      · subst i
        simp [canonicalPlaneVector, Gaussian.stdPair, δ, hi]
      · simp [canonicalPlaneVector, Gaussian.stdPair, hi, hi']
  have hxrad : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hyrad : radialNorm y • normalizePi y = y := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
  have hcanonx : Q *ᵥ canonicalAxisVector l (radialNorm x) = x := by
    calc
      Q *ᵥ canonicalAxisVector l (radialNorm x) =
          Q *ᵥ (radialNorm x • Pi.single l (1 : ℝ)) := by rw [haxis]
      _ = radialNorm x • (Q *ᵥ Pi.single l (1 : ℝ)) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm x • normalizePi x := by rw [hQx]
      _ = x := hxrad
  have hcanony : Q *ᵥ canonicalPlaneVector l m (radialNorm y * ρ)
        (radialNorm y * δ) = y := by
    calc
      Q *ᵥ canonicalPlaneVector l m (radialNorm y * ρ)
          (radialNorm y * δ) =
          Q *ᵥ (radialNorm y • Gaussian.stdPair ρ l m) := by rw [hplane]
      _ = radialNorm y • (Q *ᵥ Gaussian.stdPair ρ l m) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm y • normalizePi y := by
        have hQy' : Q *ᵥ Gaussian.stdPair ρ l m = normalizePi y := by
          simpa [ρ] using hQy
        rw [hQy']
      _ = y := hyrad
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  have hG : Continuous G := by
    dsimp [G]
    exact continuous_projectedHermiteKernel_integrand x y
  have hlim := scratch_tendsto_slab_integral_of_nonzero_of_Q
    (N := N + 1) (hN := by omega) (x := x) hx (G := G) hG Q hQ (by
      simpa [l] using hQx)
  have hcanonical :
      (∫ θ : Fin (N + 2) → ℝ, G (Q *ᵥ θ)
        ∂(equatorialLaw (N + 1) l)) =
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm x)
          (radialNorm y * ρ) (radialNorm y * δ))
        (canonicalH2Polynomial (N := N + 1) (k := k) l m) := by
    have h := integral_projectedHermiteKernel_one_slab_frame_eq_canonicalH2Polynomial
      (N := N + 1) (k := k) (by omega) l m hlm Q hQ
        (radialNorm x) (radialNorm y * ρ) (radialNorm y * δ)
    rw [hcanonx, hcanony] at h
    exact h
  have hlim' :
      Filter.Tendsto
        (fun ε : ℝ =>
          Real.sqrt (2 * Real.pi) *
            ((1 / ε) * ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2))))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (Real.sqrt (2 * Real.pi) *
          ((1 / radialNorm x) *
            ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
              ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw (N + 1) l))))) := by
    simpa using hlim.const_mul (Real.sqrt (2 * Real.pi))
  have hcongr :
      (fun ε : ℝ =>
        Real.sqrt (2 * Real.pi) *
          ((1 / ε) * ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 2)))) =ᶠ[
        𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)]
      (fun ε : ℝ =>
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 2))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    field_simp [ne_of_gt (Set.mem_Ioi.mp hε)]
  have hfinal := hlim'.congr' hcongr
  rw [hcanonical] at hfinal
  have hfinal_expanded :
      Filter.Tendsto
        (fun ε : ℝ =>
          (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) x) I *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) y) I
            else 0) ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (Real.sqrt (2 * Real.pi) *
          ((1 / radialNorm x) *
            ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm x)
                  (radialNorm y * ρ) (radialNorm y * δ))
                (canonicalH2Polynomial (N := N + 1) (k := k) l m))))) := by
    simpa [G] using hfinal
  have htarget :
      Real.sqrt (2 * Real.pi) *
          ((1 / radialNorm x) *
            ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm x)
                  (radialNorm y * ρ) (radialNorm y * δ))
                (canonicalH2Polynomial (N := N + 1) (k := k) l m))) =
        (Real.sqrt (2 * Real.pi) / radialNorm x) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH2Polynomial (N := N + 1) (k := k)
                (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) := by
    dsimp [ρ, δ, l, m]
    ring
  rw [htarget] at hfinal_expanded
  refine ⟨Q, hQ, ?_, ?_, hfinal_expanded⟩
  · simpa [l] using hQx
  · simpa [ρ, l, m] using hQy

/-- The signed limit (two-slab minus twice one-slab plus unrestricted) for a fixed source pair, in
canonical polynomial form. The two slab limits use separate frames, but the limiting values are
canonical polynomial evaluations, so the rotations do not appear in the statement. -/
lemma scratch_projectedHermite_signed_canonical_pair_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
      ∑ I : Fin k → Fin (N + 2),
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
    Filter.Tendsto
      (fun ε : ℝ =>
        (Real.pi / (2 * ε ^ 2)) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) +
        ∫ θ, G θ ∂(sphereLaw (N + 2)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (((N : ℝ) /
        (radialNorm x * radialNorm y *
          Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm x)
            (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
            (radialNorm y * Real.sqrt
              (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
          (canonicalH1Polynomial (N := N) (k := k)) -
        (Real.sqrt (2 * Real.pi) / radialNorm x) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH2Polynomial (N := N + 1) (k := k)
                (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) +
        ∫ θ, G θ ∂(sphereLaw (N + 2)))) := by
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  change Filter.Tendsto
      (fun ε : ℝ =>
        (Real.pi / (2 * ε ^ 2)) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) +
        ∫ θ, G θ ∂(sphereLaw (N + 2)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (((N : ℝ) /
        (radialNorm x * radialNorm y *
          Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm x)
            (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
            (radialNorm y * Real.sqrt
              (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
          (canonicalH1Polynomial (N := N) (k := k)) -
        (Real.sqrt (2 * Real.pi) / radialNorm x) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH2Polynomial (N := N + 1) (k := k)
                (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) +
        ∫ θ, G θ ∂(sphereLaw (N + 2))))
  obtain ⟨Q₁, hQ₁, hQ₁x, hQ₁y, hlim₁⟩ :=
    test_canonical_h1_limit (N := N) (k := k) hN hx hy hxy
  obtain ⟨Q₂, hQ₂, hQ₂x, hQ₂y, hlim₂⟩ :=
    scratch_projectedHermite_one_slab_canonical_pair_limit
      (N := N) (k := k) hN hx hy hxy
  have hlim₁' :
      Filter.Tendsto
        (fun ε : ℝ =>
          (Real.pi / (2 * ε ^ 2)) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (((N : ℝ) /
          (radialNorm x * radialNorm y *
            Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm x)
              (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
              (radialNorm y * Real.sqrt
                (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
            (canonicalH1Polynomial (N := N) (k := k)))) := by
    simpa [G] using hlim₁
  have hlim₂' :
      Filter.Tendsto
        (fun ε : ℝ =>
          (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 ((Real.sqrt (2 * Real.pi) / radialNorm x) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH2Polynomial (N := N + 1) (k := k)
                (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))))) := by
    simpa [G] using hlim₂
  have hlim₀ :
      Filter.Tendsto (fun _ε : ℝ => ∫ θ, G θ ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (∫ θ, G θ ∂(sphereLaw (N + 2)))) :=
    tendsto_const_nhds
  simpa only [sub_eq_add_neg] using (hlim₁'.sub hlim₂').add hlim₀

/-- A bound on the spherical moment `∫ |θ_i|^{4j}` for `n ≥ 16 j + 1`, used by the Taylor
remainder of §6.2.3. Spherical coordinates are written as a Gaussian coordinate times an inverse
radial power, and Cauchy–Schwarz combines the coordinate and inverse-radial moments. -/
lemma test_sphere_coordinate_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n) (i : Fin n) :
    ∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n) ≤
      Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
  let f : (Fin n → ℝ) → ℝ := fun x => |x i| ^ (4 * j)
  let g : (Fin n → ℝ) → ℝ := fun x =>
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (-(4 * j : ℝ))
  have hfmeas : Measurable f := by
    dsimp [f]
    fun_prop
  have hgmeas : Measurable g := by
    dsimp [g]
    fun_prop
  have hfmem : MemLp f 2 (_root_.gaussianPi n) := by
    apply (memLp_two_iff_integrable_sq hfmeas.aestronglyMeasurable).2
    have hcoord := Gaussian.integrable_coord_abs_pow_gaussianPi i (8 * j)
    apply (hcoord.congr ?_)
    filter_upwards [] with x
    dsimp [f]
    rw [← pow_mul]
    congr 1
    omega
  have hgmem : MemLp g 2 (_root_.gaussianPi n) := by
    apply (memLp_two_iff_integrable_sq hgmeas.aestronglyMeasurable).2
    have hginv := integrable_inv_natPow_gaussianPi (n := n) (q := 8 * j) (by omega)
    apply (hginv.congr ?_)
    filter_upwards [] with x
    dsimp [g]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  have hfnonneg : 0 ≤ᵐ[_root_.gaussianPi n] f := by
    filter_upwards [] with x
    dsimp [f]
    exact pow_nonneg (abs_nonneg _) _
  have hgnonneg : 0 ≤ᵐ[_root_.gaussianPi n] g := by
    filter_upwards [] with x
    dsimp [g]
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    hfnonneg hgnonneg (by simpa using hfmem) (by simpa using hgmem)
  have hrealint :
      Integrable (fun z : ℝ => |z| ^ (8 * j)) (gaussianReal 0 1) := by
    have h := Gaussian.integrable_abs_rpow_gaussianReal (m := (8 * j : ℝ)) (by positivity)
    convert h using 1
    funext z
    rw [← Real.rpow_natCast]
    norm_num
  have hcoord_integral :
      (∫ x : Fin n → ℝ, |x i| ^ (8 * j) ∂(_root_.gaussianPi n)) =
        ∫ z : ℝ, |z| ^ (8 * j) ∂(gaussianReal 0 1) := by
    simpa [gaussianPi] using
      (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1)
        (i := i) (f := fun z : ℝ => |z| ^ (8 * j))
        hrealint.aestronglyMeasurable)
  have hf_sq :
      (∫ x, f x ^ 2 ∂(_root_.gaussianPi n)) ≤
        4 * ((8 * j).factorial : ℝ) := by
    calc
      (∫ x, f x ^ 2 ∂(_root_.gaussianPi n)) =
          ∫ x, |x i| ^ (8 * j) ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [f]
        rw [← pow_mul]
        congr 1
        omega
      _ = ∫ z, |z| ^ (8 * j) ∂(gaussianReal 0 1) := hcoord_integral
      _ ≤ 4 * ((8 * j).factorial : ℝ) :=
        Gaussian.integral_abs_pow_gaussianReal_le (8 * j)
  have hg_sq :
      (∫ x, g x ^ 2 ∂(_root_.gaussianPi n)) ≤
        (2 / (n : ℝ)) ^ (4 * j) := by
    calc
      (∫ x, g x ^ 2 ∂(_root_.gaussianPi n)) =
          ∫ x,
            ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^
              (-((2 * (4 * j) : ℕ) : ℝ))
            ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [g]
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (norm_nonneg _)]
        congr 1
        push_cast
        ring
      _ ≤ (2 / (n : ℝ)) ^ (4 * j) :=
        integral_inv_even_gaussianPi_le (n := n) (j := 4 * j) (by omega)
  have hf_sq' :
      (∫ x, f x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ≤
        4 * ((8 * j).factorial : ℝ) := by
    calc
      (∫ x, f x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) =
          ∫ x, f x ^ (2 : ℕ) ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        norm_num [Real.rpow_natCast]
      _ ≤ 4 * ((8 * j).factorial : ℝ) := hf_sq
  have hg_sq' :
      (∫ x, g x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ≤
        (2 / (n : ℝ)) ^ (4 * j) := by
    calc
      (∫ x, g x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) =
          ∫ x, g x ^ (2 : ℕ) ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        norm_num [Real.rpow_natCast]
      _ ≤ (2 / (n : ℝ)) ^ (4 * j) := hg_sq
  have hsource :
      ∀ᵐ x ∂(_root_.gaussianPi n),
        |normalizePi x i| ^ (4 * j) = f x * g x := by
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    have hdot : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
    have hr : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_toLp_eq_sqrt_dotProduct]
      exact Real.sqrt_pos.2 hdot
    have hsqrt : Real.sqrt (x ⬝ᵥ x) =
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ :=
      (norm_toLp_eq_sqrt_dotProduct x).symm
    rw [normalizePi, hsqrt]
    dsimp [f, g]
    simp only [abs_mul, abs_inv, abs_of_pos hr]
    have hprod :
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖⁻¹ * |x i| =
          |x i| / ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
      field_simp
    rw [hprod, div_pow]
    have hnormpow :
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (4 * j) =
          ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ (4 * (j : ℝ)) := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [hnormpow, div_eq_mul_inv]
    rw [← Real.rpow_neg (le_of_lt hr)]
  have htheta_meas :
      Measurable (fun θ : Fin n → ℝ => |θ i| ^ (4 * j)) := by
    fun_prop
  have hmap := MeasureTheory.integral_map
    (μ := _root_.gaussianPi n)
    (φ := (normalizePi : (Fin n → ℝ) → Fin n → ℝ))
    (f := fun θ : Fin n → ℝ => |θ i| ^ (4 * j))
    measurable_normalizePi.aemeasurable htheta_meas.aestronglyMeasurable
  have hmap' :
      (∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n)) =
        ∫ x : Fin n → ℝ, |normalizePi x i| ^ (4 * j)
          ∂(_root_.gaussianPi n) := by
    simpa [sphereLaw] using hmap
  calc
    ∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n) =
        ∫ x : Fin n → ℝ, |normalizePi x i| ^ (4 * j)
          ∂(_root_.gaussianPi n) := hmap'
    _ = ∫ x, f x * g x ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      exact hsource
    _ ≤
        (∫ x, f x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ^ (1 / (2 : ℝ)) *
          (∫ x, g x ^ (2 : ℝ) ∂(_root_.gaussianPi n)) ^ (1 / (2 : ℝ)) := hholder
    _ ≤
        (4 * ((8 * j).factorial : ℝ)) ^ (1 / (2 : ℝ)) *
          ((2 / (n : ℝ)) ^ (4 * j)) ^ (1 / (2 : ℝ)) := by
      gcongr
    _ = Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
      simp only [Real.sqrt_eq_rpow]

/-- The moment bound of `test_sphere_coordinate_even_moment` for an arbitrary unit direction
`u`, obtained by rotating `u` to a coordinate axis. -/
lemma test_sphere_direction_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∫ θ : Fin n → ℝ, |θ ⬝ᵥ u| ^ (4 * j) ∂(sphereLaw n) ≤
      Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
  let i : Fin n := ⟨0, by omega⟩
  have he : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
    simp
  have hrot := integral_comp_dotProduct_sphereLaw
    (n := n) (F := fun z : ℝ => |z| ^ (4 * j)) (by fun_prop) hu he
  have hcoord := test_sphere_coordinate_even_moment hn i
  calc
    ∫ θ : Fin n → ℝ, |θ ⬝ᵥ u| ^ (4 * j) ∂(sphereLaw n) =
        ∫ θ : Fin n → ℝ, |θ ⬝ᵥ Pi.single i (1 : ℝ)| ^ (4 * j)
          ∂(sphereLaw n) := hrot
    _ = ∫ θ : Fin n → ℝ, |θ i| ^ (4 * j) ∂(sphereLaw n) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [dotProduct_single_one]
    _ ≤ Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := hcoord

/-- The direction moment weighted by an `L²` source, by Cauchy–Schwarz. -/
lemma test_sphere_weighted_direction_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫ θ : Fin n → ℝ, |f θ| * |θ ⬝ᵥ u| ^ (2 * j) ∂(sphereLaw n) ≤
      (∫ θ : Fin n → ℝ, |f θ| ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := by
  let g : (Fin n → ℝ) → ℝ := fun θ => |θ ⬝ᵥ u| ^ (2 * j)
  have hgf : Measurable g := by
    dsimp [g]
    fun_prop
  have hbound : ∀ᵐ θ ∂(sphereLaw n), ‖g θ‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_dotProduct_self_sphereLaw (n := n) (by omega)] with θ hθ
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hθ hu
    have habs : |θ ⬝ᵥ u| ≤ 1 := by
      by_cases hpos : 0 ≤ θ ⬝ᵥ u
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |θ ⬝ᵥ u| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    calc
      ‖g θ‖ = |θ ⬝ᵥ u| ^ (2 * j) := by
        dsimp [g]
        rw [abs_of_nonneg hp]
      _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
  have hg : MemLp g 2 (sphereLaw n) :=
    MemLp.of_bound hgf.aestronglyMeasurable 1 hbound
  have hfabs : MemLp (fun θ : Fin n → ℝ => |f θ|) 2 (sphereLaw n) := by
    convert hf.abs using 1
    ext θ
    rfl
  have hnonnegf : 0 ≤ᵐ[ sphereLaw n] (fun θ : Fin n → ℝ => |f θ|) := by
    filter_upwards [] with θ
    exact abs_nonneg _
  have hnonnegg : 0 ≤ᵐ[ sphereLaw n] g := by
    filter_upwards [] with θ
    dsimp [g]
    positivity
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    hnonnegf hnonnegg (by simpa using hfabs) (by simpa using hg)
  have hmoment := test_sphere_direction_even_moment hn hu
  have hg_sq :
      (∫ θ, g θ ^ (2 : ℝ) ∂(sphereLaw n)) ≤
        Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) := by
    calc
      (∫ θ, g θ ^ (2 : ℝ) ∂(sphereLaw n)) =
          ∫ θ, |θ ⬝ᵥ u| ^ (4 * j) ∂(sphereLaw n) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        dsimp [g]
        norm_num [Real.rpow_natCast]
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ _ := hmoment
  calc
    ∫ θ : Fin n → ℝ, |f θ| * |θ ⬝ᵥ u| ^ (2 * j) ∂(sphereLaw n) =
        ∫ θ, |f θ| * g θ ∂(sphereLaw n) := by
      rfl
    _ ≤
        (∫ θ, |f θ| ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) *
          (∫ θ, g θ ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) := hholder
    _ ≤
        (∫ θ, |f θ| ^ (2 : ℝ) ∂(sphereLaw n)) ^ (1 / (2 : ℝ)) *
          (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
            Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := by
      gcongr

/-- The doubly source-weighted angular moment that appears after the Taylor remainder: the inner
bound treats the first source as a fixed unit direction, and the outer step is Cauchy–Schwarz
(`L¹ ≤ L²`). -/
lemma test_sphere_double_weighted_direction_even_moment {n j : ℕ} (hn : 16 * j + 1 ≤ n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂(sphereLaw n) ∂(sphereLaw n) ≤
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := by
  let μ := sphereLaw n
  let M : ℝ :=
    Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
      Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))
  let S : ℝ := (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  have hf1 : Integrable |f| μ :=
    hf.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using (ae_dotProduct_self_sphereLaw (n := n) (by omega))
  have hweight_int : ∀ (u : Fin n → ℝ), u ⬝ᵥ u = 1 →
      Integrable (fun y : Fin n → ℝ => |f y| * |y ⬝ᵥ u| ^ (2 * j)) μ := by
    intro u hu
    let w : (Fin n → ℝ) → ℝ := fun y => |y ⬝ᵥ u| ^ (2 * j)
    have hw : Measurable w := by
      dsimp [w]
      fun_prop
    have hwbound : ∀ᵐ y ∂μ, ‖w y‖ ≤ (1 : ℝ) := by
      filter_upwards [hunit] with y hy
      have hsq := Gaussian.sq_dotProduct_le_one_of_unit hy hu
      have habs : |y ⬝ᵥ u| ≤ 1 := by
        by_cases hpos : 0 ≤ y ⬝ᵥ u
        · rw [abs_of_nonneg hpos]
          nlinarith [hsq]
        · rw [abs_of_nonpos (le_of_not_ge hpos)]
          nlinarith [hsq]
      have hp : 0 ≤ |y ⬝ᵥ u| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
      calc
        ‖w y‖ = |y ⬝ᵥ u| ^ (2 * j) := by
          dsimp [w]
          rw [abs_of_nonneg hp]
        _ ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
    have hprodmeas : AEStronglyMeasurable (fun y => |f y| * w y) μ := by
      exact hf1.aestronglyMeasurable.mul hw.aestronglyMeasurable
    have hprod : ∀ᵐ y ∂μ, ‖|f y| * w y‖ ≤ |f y| := by
      filter_upwards [hwbound] with y hy
      calc
        ‖|f y| * w y‖ = |f y| * ‖w y‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        _ ≤ |f y| * 1 := by gcongr
        _ = |f y| := by ring
    exact hf1.mono' hprodmeas hprod
  have hbase : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f z.1| * |f z.2|)
      (μ.prod μ) :=
    hf1.mul_prod hf1
  let w : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun z => |z.2 ⬝ᵥ z.1| ^ (2 * j)
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hwbound : ∀ᵐ z ∂(μ.prod μ), ‖w z‖ ≤ (1 : ℝ) := by
    have hset : MeasurableSet {z : ((Fin n → ℝ) × (Fin n → ℝ)) | ‖w z‖ ≤ (1 : ℝ)} :=
      measurableSet_le hw.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hy hx
    have habs : |y ⬝ᵥ x| ≤ 1 := by
      by_cases hpos : 0 ≤ y ⬝ᵥ x
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |y ⬝ᵥ x| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    dsimp [w]
    rw [abs_of_nonneg hp]
    exact pow_le_one₀ (abs_nonneg _) habs
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp [F]
    exact hbase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hFbound : ∀ᵐ z ∂(μ.prod μ), ‖F z‖ ≤ |f z.1| * |f z.2| := by
    filter_upwards [hwbound] with z hz
    calc
      ‖F z‖ = ‖(|f z.1| * |f z.2|) * w z‖ := by rfl
      _ = (|f z.1| * |f z.2|) * ‖w z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ (|f z.1| * |f z.2|) * 1 := by gcongr
      _ = |f z.1| * |f z.2| := by ring
  have hFint : Integrable F (μ.prod μ) :=
    hbase.mono' hFmeas hFbound
  have hinner : ∀ᵐ x ∂μ,
      (∫ y, |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ) ≤
        |f x| * S * M ^ (1 / (2 : ℝ)) := by
    filter_upwards [hunit] with x hx
    have hweighted := test_sphere_weighted_direction_even_moment
      (n := n) (j := j) hn hx f hf
    have hscale := mul_le_mul_of_nonneg_left hweighted (abs_nonneg (f x))
    calc
      (∫ y, |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ) =
          |f x| * (∫ y, |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ) := by
            rw [show (fun y => |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j)) =
              (fun y => |f x| * (|f y| * |y ⬝ᵥ x| ^ (2 * j))) by
                funext y
                ring, integral_const_mul]
      _ ≤ |f x| * (S * M ^ (1 / (2 : ℝ))) := by
        simpa [S, M, μ] using hscale
      _ = |f x| * S * M ^ (1 / (2 : ℝ)) := by ring
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Real.rpow_nonneg
      (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)) _
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hMnonneg : 0 ≤ M ^ (1 / (2 : ℝ)) :=
    Real.rpow_nonneg hM _
  have hupperint : Integrable
      (fun x : Fin n → ℝ => |f x| * S * M ^ (1 / (2 : ℝ))) μ := by
    simpa [mul_assoc] using hf1.mul_const (S * M ^ (1 / (2 : ℝ)))
  have hinner' : ∀ᵐ x ∂μ,
      (∫ y, F (x, y) ∂μ) ≤ |f x| * S * M ^ (1 / (2 : ℝ)) := by
    filter_upwards [hinner] with x hx
    simpa [F, w] using hx
  have houter := integral_mono_ae
    (hFint.integral_prod_left) hupperint hinner'
  have hL1 : ∫ x, |f x| ∂μ ≤ S := by
    have hfabs : MemLp (fun x : Fin n → ℝ => |f x|) 2 μ := by
      convert hf.abs using 1
      ext x
      rfl
    have hone : MemLp (fun _ : Fin n → ℝ => (1 : ℝ)) 2 μ :=
      memLp_const 1
    have hnonf : 0 ≤ᵐ[μ] (fun x : Fin n → ℝ => |f x|) :=
      Filter.Eventually.of_forall (fun x => abs_nonneg _)
    have hnonone : 0 ≤ᵐ[μ] (fun _ : Fin n → ℝ => (1 : ℝ)) :=
      Filter.Eventually.of_forall (fun _ => by norm_num)
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg
      (p := (2 : ℝ)) (q := (2 : ℝ))
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
      hnonf hnonone (by simpa using hfabs) (by simpa using hone)
    simpa [S, μ, Real.one_rpow] using h
  have hmain :
      ∫ x, ∫ y, F (x, y) ∂μ ∂μ ≤
        S * S * M ^ (1 / (2 : ℝ)) := by
    calc
      _ ≤ ∫ x, |f x| * S * M ^ (1 / (2 : ℝ)) ∂μ := houter
      _ = (∫ x, |f x| ∂μ) * S * M ^ (1 / (2 : ℝ)) := by
        rw [integral_mul_const (M ^ (1 / (2 : ℝ))),
          integral_mul_const S]
      _ ≤ S * S * M ^ (1 / (2 : ℝ)) := by
        calc
          (∫ x, |f x| ∂μ) * S * M ^ (1 / (2 : ℝ)) =
              (∫ x, |f x| ∂μ) * (S * M ^ (1 / (2 : ℝ))) := by ring
          _ ≤ S * (S * M ^ (1 / (2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hL1 (mul_nonneg hSnonneg hMnonneg)
          _ = S * S * M ^ (1 / (2 : ℝ)) := by ring
  have hsq : S * S = ∫ x, |f x| ^ (2 : ℝ) ∂μ := by
    let a : ℝ := ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ
    change a ^ (1 / (2 : ℝ)) * a ^ (1 / (2 : ℝ)) = a
    have ha : 0 ≤ a := by
      dsimp [a]
      exact integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    by_cases ha0 : 0 < a
    · rw [← Real.rpow_add ha0]
      norm_num
    · have ha' : a = 0 := le_antisymm (le_of_not_gt ha0) ha
      rw [ha']
      norm_num
  have hcomm :
      (∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ) =
        ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    apply integral_congr_ae
    filter_upwards [] with y
    rw [dotProduct_comm]
  calc
    _ = ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |y ⬝ᵥ x| ^ (2 * j) ∂μ ∂μ := hcomm
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by rfl
    _ ≤ S * S * M ^ (1 / (2 : ℝ)) := hmain
    _ = (∫ x, |f x| ^ (2 : ℝ) ∂μ) * M ^ (1 / (2 : ℝ)) := by rw [hsq]
    _ = _ := by simp [M, μ]

/-- For `j ≥ 2` the doubly weighted angular moment is `O_j(n⁻²)`, the scale needed for the Taylor
remainder. -/
lemma test_sphere_double_weighted_direction_even_moment_nsq {n j : ℕ}
    (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (sphereLaw n)) :
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂(sphereLaw n) ∂(sphereLaw n) ≤
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2) := by
  have hmoment := sphere_double_weighted_direction_even_moment hn f hf
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have hn0 : 0 < n := by omega
    exact_mod_cast hn0
  have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ j := by
    apply pow_le_pow_right₀
    · exact Gaussian.one_le_cast (by omega)
    · exact hj
  have hdiv : (2 : ℝ) ^ j / (n : ℝ) ^ j ≤
      (2 : ℝ) ^ j / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hpow : (2 / (n : ℝ)) ^ j = (2 : ℝ) ^ j / (n : ℝ) ^ j := by
    rw [div_pow]
  have hMhalf :
      (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) =
        (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 / (n : ℝ)) ^ j := by
    rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
    have ha :
        Real.sqrt (Real.sqrt (4 * ((8 * j).factorial : ℝ))) =
          (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
    have hb :
        Real.sqrt (Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) =
          (2 / (n : ℝ)) ^ j := by
      rw [show Real.sqrt ((2 / (n : ℝ)) ^ (4 * j)) =
          (2 / (n : ℝ)) ^ (2 * j) by
        have hpow' : 4 * j = (2 * j) * 2 := by omega
        rw [hpow', pow_mul]
        apply Real.sqrt_sq
        positivity]
      have hpow' : 2 * j = j * 2 := by omega
      rw [hpow', pow_mul]
      apply Real.sqrt_sq
      positivity
    rw [ha, hb]
  have hscalar :
      (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) ≤
        (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2 := by
    rw [hMhalf, hpow]
    have hleft : 0 ≤
        (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) := by
      positivity
    calc
      (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          ((2 : ℝ) ^ j / (n : ℝ) ^ j) ≤
          (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            ((2 : ℝ) ^ j / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv hleft
      _ = (Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2 := by ring
  calc
    _ ≤ (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n)) *
        (Real.sqrt (4 * ((8 * j).factorial : ℝ)) *
          Real.sqrt ((2 / (n : ℝ)) ^ (4 * j))) ^ (1 / (2 : ℝ)) := hmoment
    _ ≤ _ := by
      have hF : 0 ≤ ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(sphereLaw n) :=
        integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
      exact mul_le_mul_of_nonneg_left hscalar hF

lemma test_gaussian_double_normalized_direction_even_moment_nsq {n j : ℕ}
    (hn : 16 * j + 1 ≤ n) (hj : 2 ≤ j)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| *
          |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)
          ∂(gaussianPi n) ∂(gaussianPi n) ≤
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂(gaussianPi n)) *
        ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ j / (n : ℝ) ^ 2) := by
  let μ := sphereLaw n
  let γ := gaussianPi n
  have hfSphere : MemLp f 2 μ := by
    simpa [μ] using
      (memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        (n := n) (by omega) f hf hfmeas hhom)
  have hf1 : Integrable |f| μ :=
    hfSphere.abs.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hunit : ∀ᵐ x ∂μ, x ⬝ᵥ x = 1 := by
    simpa [μ] using (ae_dotProduct_self_sphereLaw (n := n) (by omega))
  let w : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun z => |z.1 ⬝ᵥ z.2| ^ (2 * j)
  have hw : Measurable w := by
    dsimp [w]
    fun_prop
  have hwbound : ∀ᵐ z ∂(μ.prod μ), ‖w z‖ ≤ (1 : ℝ) := by
    have hset : MeasurableSet {z : ((Fin n → ℝ) × (Fin n → ℝ)) | ‖w z‖ ≤ (1 : ℝ)} :=
      measurableSet_le hw.norm measurable_const
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hunit] with x hx
    filter_upwards [hunit] with y hy
    have hsq := Gaussian.sq_dotProduct_le_one_of_unit hx hy
    have habs : |x ⬝ᵥ y| ≤ 1 := by
      by_cases hpos : 0 ≤ x ⬝ᵥ y
      · rw [abs_of_nonneg hpos]
        nlinarith [hsq]
      · rw [abs_of_nonpos (le_of_not_ge hpos)]
        nlinarith [hsq]
    have hp : 0 ≤ |x ⬝ᵥ y| ^ (2 * j) := pow_nonneg (abs_nonneg _) _
    dsimp [w]
    rw [abs_of_nonneg hp]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hbase : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => |f z.1| * |f z.2|)
      (μ.prod μ) :=
    hf1.mul_prod hf1
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| * w z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    dsimp [F]
    exact hbase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hFbound : ∀ᵐ z ∂(μ.prod μ), ‖F z‖ ≤ |f z.1| * |f z.2| := by
    filter_upwards [hwbound] with z hz
    calc
      ‖F z‖ = ‖(|f z.1| * |f z.2|) * w z‖ := by rfl
      _ = (|f z.1| * |f z.2|) * ‖w z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      _ ≤ (|f z.1| * |f z.2|) * 1 := by gcongr
      _ = |f z.1| * |f z.2| := by ring
  have hFint : Integrable F (μ.prod μ) :=
    hbase.mono' hFmeas hFbound
  let φ : ((Fin n → ℝ) × (Fin n → ℝ)) →
      ((Fin n → ℝ) × (Fin n → ℝ)) :=
    Prod.map normalizePi normalizePi
  have hφ : Measurable φ :=
    measurable_normalizePi.prodMap measurable_normalizePi
  have hmapprod :
      μ.prod μ = Measure.map φ (γ.prod γ) := by
    simpa [μ, γ, φ, sphereLaw] using
      (Measure.map_prod_map (gaussianPi n) (gaussianPi n)
        measurable_normalizePi measurable_normalizePi)
  have hFmap : Integrable F (Measure.map φ (γ.prod γ)) := by
    rw [← hmapprod]
    exact hFint
  have hmapint :
      (∫ z, F z ∂Measure.map φ (γ.prod γ)) =
        ∫ z, F (φ z) ∂(γ.prod γ) :=
    MeasureTheory.integral_map hφ.aemeasurable hFmap.aestronglyMeasurable
  have hprodmapint :
      (∫ z, F z ∂(μ.prod μ)) =
        ∫ z, F (φ z) ∂(γ.prod γ) := by
    rw [hmapprod]
    exact hmapint
  have hzero : ∀ᵐ z ∂(γ.prod γ),
      z.1 ≠ 0 ∧ z.2 ≠ 0 := by
    have hset : MeasurableSet
        {z : ((Fin n → ℝ) × (Fin n → ℝ)) | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
      measurability
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
    filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with y hy
    exact ⟨hx, hy⟩
  let G : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    |f z.1| * |f z.2| *
      |normalizePi z.1 ⬝ᵥ normalizePi z.2| ^ (2 * j)
  have hnorm : F ∘ φ =ᵐ[γ.prod γ] G := by
    filter_upwards [hzero] with z hz
    dsimp [F, G, φ, w]
    rw [hhom.comp_normalizePi hz.1, hhom.comp_normalizePi hz.2]
  have hGint : Integrable G (γ.prod γ) := by
    exact (hFmap.comp_measurable hφ).congr hnorm
  have hGprod :
      (∫ z, G z ∂(γ.prod γ)) =
        ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| *
            |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)
            ∂γ ∂γ := by
    simpa [G] using (MeasureTheory.integral_prod G hGint)
  have hsphereprod :
      (∫ z, F z ∂(μ.prod μ)) =
        ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
          |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ := by
    simpa [F, w] using (MeasureTheory.integral_prod F hFint)
  have hnormint :
      (∫ z, F (φ z) ∂(γ.prod γ)) = ∫ z, G z ∂(γ.prod γ) := by
    apply integral_congr_ae
    exact hnorm
  have hmass :
      (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) =
        ∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂γ := by
    simpa [μ, γ] using
      (integral_sq_sphereLaw_eq_integral_sq_gaussianPi
        (n := n) (by omega) hhom hfmeas.aestronglyMeasurable)
  have hmoment := sphere_double_weighted_direction_even_moment_nsq
    hn hj f hfSphere
  calc
    ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| *
          |normalizePi x ⬝ᵥ normalizePi y| ^ (2 * j)
          ∂γ ∂γ =
        ∫ z, G z ∂(γ.prod γ) := hGprod.symm
    _ = ∫ z, F (φ z) ∂(γ.prod γ) := hnormint.symm
    _ = ∫ z, F z ∂(μ.prod μ) := hprodmapint.symm
    _ = ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        |f x| * |f y| * |x ⬝ᵥ y| ^ (2 * j) ∂μ ∂μ := hsphereprod
    _ ≤
        (∫ x : Fin n → ℝ, |f x| ^ (2 : ℝ) ∂μ) *
          ((Real.sqrt (4 * ((8 * j).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            (2 : ℝ) ^ j / (n : ℝ) ^ 2) := hmoment
    _ = _ := by rw [hmass]

/-- The affine two-slab mass estimate with a bounded source weight. This is the geometric
input for the `K₂` term of the signed source estimate; it does not bound the
`K₂ - K₁ + K₀` combination by itself. -/
lemma scratch_sphere_affine_weighted_double_slab_tail_bound
    {N : ℕ} {ε a b δ ρ : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hsmall : ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4)
    {y : Fin N → ℝ} (hy : y ≠ 0)
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : 0 ≤ C)
    (hGbound : ∀ θ, ‖G θ‖ ≤ C) :
    ‖(1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
        (if
          |a * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N)) +
            δ * normalizePi (doubleExtendLast y s t)
              (Fin.last (N + 1)))| ≤ ε
         then G (normalizePi (doubleExtendLast y s t)) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)‖ ≤
      C * ((16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
        (a * b * δ)) * radialNorm y ^ 2) := by
  let μ : Measure (ℝ × ℝ) :=
    (gaussianReal 0 1).prod (gaussianReal 0 1)
  let θ : (ℝ × ℝ) → (Fin (N + 2) → ℝ) := fun z =>
    normalizePi (doubleExtendLast y z.1 z.2)
  let cond : (ℝ × ℝ) → Prop := fun z =>
    |a * θ z (Fin.castSucc (Fin.last N))| ≤ ε ∧
      |b * (ρ * θ z (Fin.castSucc (Fin.last N)) +
        δ * θ z (Fin.last (N + 1)))| ≤ ε
  let I : (ℝ × ℝ) → ℝ := fun z => if cond z then (1 : ℝ) else 0
  let F : (ℝ × ℝ) → ℝ := fun z =>
    if cond z then G (θ z) else 0
  let H : (ℝ × ℝ) → ℝ := fun z =>
    if cond z then C else 0
  have hθ : Measurable θ := by
    have hraw : Measurable (fun z : ℝ × ℝ =>
        doubleExtendLast y z.1 z.2) := by
      simpa [Function.comp_def] using
        (continuous_doubleExtendLast_pair y (1 : ℝ)).measurable
    exact measurable_normalizePi.comp hraw
  have hleft : Measurable (fun z : ℝ × ℝ => a * θ z
      (Fin.castSucc (Fin.last N))) := by
    exact measurable_const.mul
      ((measurable_pi_apply (Fin.castSucc (Fin.last N))).comp hθ)
  have hright : Measurable (fun z : ℝ × ℝ =>
      b * (ρ * θ z (Fin.castSucc (Fin.last N)) +
        δ * θ z (Fin.last (N + 1)))) := by
    apply measurable_const.mul
    exact
      (measurable_const.mul
        ((measurable_pi_apply (Fin.castSucc (Fin.last N))).comp hθ)).add
      (measurable_const.mul
        ((measurable_pi_apply (Fin.last (N + 1))).comp hθ))
  have hcondset : MeasurableSet {z : ℝ × ℝ | cond z} := by
    exact (measurableSet_le (measurable_abs.comp hleft) measurable_const).inter
      (measurableSet_le (measurable_abs.comp hright) measurable_const)
  have hImeas : Measurable I := by
    exact Measurable.ite hcondset measurable_const measurable_const
  have hFmeas : Measurable F := by
    exact Measurable.ite hcondset (hG.comp hθ) measurable_const
  have hHmeas : Measurable H := by
    exact Measurable.ite hcondset measurable_const measurable_const
  have hIint : Integrable I μ := by
    refine (integrable_const (1 : ℝ)).mono' hImeas.aestronglyMeasurable ?_
    filter_upwards [] with z
    by_cases hz : cond z <;> simp [I, hz]
  have hFint : Integrable F μ := by
    refine (integrable_const C).mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [] with z
    by_cases hz : cond z
    · simpa [F, hz] using hGbound (θ z)
    · have hzero : F z = 0 := by simp [F, hz]
      rw [hzero, norm_zero]
      exact hC
  have hHint : Integrable H μ := by
    refine (integrable_const C).mono' hHmeas.aestronglyMeasurable ?_
    filter_upwards [] with z
    by_cases hz : cond z
    · simp [H, hz, Real.norm_eq_abs, abs_of_nonneg hC]
    · have hzero : H z = 0 := by simp [H, hz]
      rw [hzero, norm_zero]
      exact hC
  have hpoint : ∀ z, ‖F z‖ ≤ H z := by
    intro z
    by_cases hz : cond z
    · simpa [F, H, hz] using hGbound (θ z)
    · simp [F, H, hz]
  have hFprod :
      (∫ z, F z ∂μ) =
        ∫ s : ℝ, ∫ t : ℝ,
          (if
            |a * normalizePi (doubleExtendLast y s t)
                (Fin.castSucc (Fin.last N))| ≤ ε ∧
            |b * (ρ * normalizePi (doubleExtendLast y s t)
                (Fin.castSucc (Fin.last N)) +
              δ * normalizePi (doubleExtendLast y s t)
                (Fin.last (N + 1)))| ≤ ε
           then G (normalizePi (doubleExtendLast y s t)) else 0)
            ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
    simpa [μ, F, cond, θ] using (integral_prod F hFint)
  have hIprod :
      (∫ z, I z ∂μ) =
        ∫ s : ℝ, ∫ t : ℝ,
          (if
            |a * normalizePi (doubleExtendLast y s t)
                (Fin.castSucc (Fin.last N))| ≤ ε ∧
            |b * (ρ * normalizePi (doubleExtendLast y s t)
                (Fin.castSucc (Fin.last N)) +
              δ * normalizePi (doubleExtendLast y s t)
                (Fin.last (N + 1)))| ≤ ε
           then (1 : ℝ) else 0)
            ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
    simpa [μ, I, cond, θ] using (integral_prod I hIint)
  have hHintprod :
      (∫ z, H z ∂μ) = C * ∫ z, I z ∂μ := by
    calc
      (∫ z, H z ∂μ) = ∫ z, C * I z ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        by_cases hz : cond z <;> simp [H, I, hz]
      _ = C * ∫ z, I z ∂μ := integral_const_mul C I
  have hmass :
      (1 / ε ^ 2) * ∫ z, I z ∂μ ≤
        (16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
          (a * b * δ)) * radialNorm y ^ 2 := by
    calc
      (1 / ε ^ 2) * ∫ z, I z ∂μ =
          (1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
            (if
              |a * normalizePi (doubleExtendLast y s t)
                  (Fin.castSucc (Fin.last N))| ≤ ε ∧
              |b * (ρ * normalizePi (doubleExtendLast y s t)
                  (Fin.castSucc (Fin.last N)) +
                δ * normalizePi (doubleExtendLast y s t)
                  (Fin.last (N + 1)))| ≤ ε
             then (1 : ℝ) else 0)
              ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
            rw [hIprod]
      _ ≤ _ := sphere_affine_double_slab_tail_bound hε ha hb hδ hsmall hy
  have hscaled :
      ‖(1 / ε ^ 2) * ∫ z, F z ∂μ‖ ≤
        C * ((16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
          (a * b * δ)) * radialNorm y ^ 2) := by
    have hepsinv : 0 ≤ (1 / ε ^ 2 : ℝ) := by positivity
    calc
      ‖(1 / ε ^ 2) * ∫ z, F z ∂μ‖ =
          (1 / ε ^ 2) * ‖∫ z, F z ∂μ‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hepsinv]
      _ ≤ (1 / ε ^ 2) * ∫ z, H z ∂μ :=
        mul_le_mul_of_nonneg_left
          (norm_integral_le_of_norm_le hHint
            (Filter.Eventually.of_forall (fun z => hpoint z))) hepsinv
      _ = C * ((1 / ε ^ 2) * ∫ z, I z ∂μ) := by
        rw [hHintprod]
        ring
      _ ≤ C * ((16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
          (a * b * δ)) * radialNorm y ^ 2) :=
        mul_le_mul_of_nonneg_left hmass hC
  calc
    ‖(1 / ε ^ 2) * ∫ s : ℝ, ∫ t : ℝ,
        (if
          |a * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * normalizePi (doubleExtendLast y s t)
              (Fin.castSucc (Fin.last N)) +
            δ * normalizePi (doubleExtendLast y s t)
              (Fin.last (N + 1)))| ≤ ε
         then G (normalizePi (doubleExtendLast y s t)) else 0)
          ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)‖ =
        ‖(1 / ε ^ 2) * ∫ z, F z ∂μ‖ := by rw [hFprod]
    _ ≤ _ := hscaled

/-- The canonical spherical two-slab mass, obtained by integrating the affine estimate over the
Gaussian tail. It bounds the `K₂` mass, not the signed three-term kernel. -/
lemma scratch_sphere_canonical_double_slab_tail_bound
    {N : ℕ} (hN : 0 < N) {ε a b δ ρ : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hsmall : ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4) :
    (1 / ε ^ 2) * ∫ θ : Fin (N + 2) → ℝ,
        (if
          |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
            δ * θ (Fin.last (N + 1)))| ≤ ε
         then (1 : ℝ) else 0) ∂(sphereLaw (N + 2)) ≤
      (16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
        (a * b * δ)) * (N : ℝ) := by
  let F : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if
      |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
        |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
          δ * θ (Fin.last (N + 1)))| ≤ ε
    then (1 : ℝ) else 0
  have hleft : Measurable (fun θ : Fin (N + 2) → ℝ =>
      a * θ (Fin.castSucc (Fin.last N))) := by
    exact measurable_const.mul
      (measurable_pi_apply (Fin.castSucc (Fin.last N)))
  have hright : Measurable (fun θ : Fin (N + 2) → ℝ =>
      b * (ρ * θ (Fin.castSucc (Fin.last N)) +
        δ * θ (Fin.last (N + 1)))) := by
    fun_prop
  have hFmeas : Measurable F := by
    have hset : MeasurableSet {θ : Fin (N + 2) → ℝ |
        |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
            δ * θ (Fin.last (N + 1)))| ≤ ε} := by
      exact (measurableSet_le (measurable_abs.comp hleft) measurable_const).inter
        (measurableSet_le (measurable_abs.comp hright) measurable_const)
    exact Measurable.ite hset measurable_const measurable_const
  have hFint : Integrable F (sphereLaw (N + 2)) := by
    refine (integrable_const (1 : ℝ)).mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [] with θ
    by_cases hθ :
        |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
            δ * θ (Fin.last (N + 1)))| ≤ ε
    · simp only [F, ite_eq_left hθ, norm_one, le_refl]
    · simp only [F, ite_eq_right hθ, norm_zero, zero_le_one]
  let J : (Fin N → ℝ) → ℝ := fun y =>
    ∫ s : ℝ, ∫ t : ℝ,
      F (normalizePi (doubleExtendLast y s t))
        ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)
  have hcompNorm : Integrable
      (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
        F (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)))
      (((gaussianPi N).prod (gaussianReal 0 1)).prod
        (gaussianReal 0 1)) := by
    have hm := measurePreserving_doubleNormalize N
    have hi := (hm.integrable_comp hFmeas.aestronglyMeasurable).mpr hFint
    simpa [Function.comp_def] using hi
  have hq : Integrable
      (fun q : (Fin N → ℝ) × ℝ =>
        ∫ t : ℝ, F (normalizePi (doubleExtendLast q.1 q.2 t))
          ∂(gaussianReal 0 1))
      ((gaussianPi N).prod (gaussianReal 0 1)) := by
    simpa only [Prod.fst, Prod.snd] using hcompNorm.integral_prod_left
  have hJint : Integrable J (gaussianPi N) := by
    have h := hq.integral_prod_left
    simpa [J, Prod.fst, Prod.snd] using h
  let K : ℝ := 16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
    (a * b * δ)
  have hpoint : ∀ᵐ y ∂(gaussianPi N),
      (ε ^ 2)⁻¹ * J y ≤ K * radialNorm y ^ 2 := by
    filter_upwards [ae_ne_zero_gaussianPi (n := N) hN] with y hy
    simpa [J, K, F, one_div] using
      (sphere_affine_double_slab_tail_bound hε ha hb hδ hsmall hy)
  have hscaledJ : Integrable (fun y : Fin N → ℝ =>
      (ε ^ 2)⁻¹ * J y) (gaussianPi N) := by
    exact hJint.const_mul ((ε ^ 2)⁻¹)
  have hmajor : Integrable (fun y : Fin N → ℝ =>
      K * radialNorm y ^ 2) (gaussianPi N) := by
    simpa [K] using
      (integrable_radialNorm_sq_gaussianPi (N := N)).const_mul K
  have hbound :
      (∫ y : Fin N → ℝ, (ε ^ 2)⁻¹ * J y ∂(gaussianPi N)) ≤
        ∫ y : Fin N → ℝ, K * radialNorm y ^ 2 ∂(gaussianPi N) :=
    integral_mono_ae hscaledJ hmajor hpoint
  have hreindex := integral_sphereLaw_double_reindex
    (N := N) (F := F) hFint
  have hcalc :
      (ε ^ 2)⁻¹ * ∫ θ : Fin (N + 2) → ℝ,
        F θ ∂(sphereLaw (N + 2)) ≤
      (16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
        (a * b * δ)) * (N : ℝ) := by
    calc
      (ε ^ 2)⁻¹ * ∫ θ : Fin (N + 2) → ℝ,
          F θ ∂(sphereLaw (N + 2)) =
        (ε ^ 2)⁻¹ * ∫ y : Fin N → ℝ, J y ∂(gaussianPi N) := by
        simpa only [J] using
          congrArg (fun z : ℝ => (ε ^ 2)⁻¹ * z) hreindex
      _ = ∫ y : Fin N → ℝ, (ε ^ 2)⁻¹ * J y ∂(gaussianPi N) := by
        rw [integral_const_mul]
      _ ≤ ∫ y : Fin N → ℝ, K * radialNorm y ^ 2 ∂(gaussianPi N) := hbound
      _ = K * ∫ y : Fin N → ℝ, radialNorm y ^ 2 ∂(gaussianPi N) := by
        rw [integral_const_mul]
      _ = K * (N : ℝ) := by
        rw [integral_radialNorm_sq_gaussianPi_eq_nat]
      _ = (16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
          (a * b * δ)) * (N : ℝ) := by rfl
  simpa [F, one_div] using hcalc

/-- The canonical two-slab estimate with a bounded angular weight, the fixed-source form used to
integrate the projected-Hermite kernel. The Gaussian tail is reindexed, the affine estimate
applied, and then the tail second moment computed. -/
lemma scratch_sphere_canonical_weighted_double_slab_tail_bound
    {N : ℕ} (hN : 0 < N) {ε a b δ ρ : ℝ}
    (hε : 0 < ε) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (hsmall : ε ^ 2 *
      ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
        2 * (1 / (b * δ)) ^ 2) < 1 / 4)
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Measurable G)
    {C : ℝ} (hC : 0 ≤ C)
    (hGbound : ∀ θ, ‖G θ‖ ≤ C) :
    ‖(1 / ε ^ 2) * ∫ θ : Fin (N + 2) → ℝ,
        (if
          |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
            δ * θ (Fin.last (N + 1)))| ≤ ε
         then G θ else 0) ∂(sphereLaw (N + 2))‖ ≤
      C * ((16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
        (a * b * δ)) * (N : ℝ)) := by
  let F : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if
      |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
        |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
          δ * θ (Fin.last (N + 1)))| ≤ ε
    then G θ else 0
  have hFmeas : Measurable F := by
    have hleft : Measurable (fun θ : Fin (N + 2) → ℝ =>
        a * θ (Fin.castSucc (Fin.last N))) := by
      exact measurable_const.mul
        (measurable_pi_apply (Fin.castSucc (Fin.last N)))
    have hright : Measurable (fun θ : Fin (N + 2) → ℝ =>
        b * (ρ * θ (Fin.castSucc (Fin.last N)) +
          δ * θ (Fin.last (N + 1)))) := by
      fun_prop
    have hset : MeasurableSet {θ : Fin (N + 2) → ℝ |
        |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
          |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
            δ * θ (Fin.last (N + 1)))| ≤ ε} := by
      exact (measurableSet_le (measurable_abs.comp hleft) measurable_const).inter
        (measurableSet_le (measurable_abs.comp hright) measurable_const)
    exact Measurable.ite hset hG measurable_const
  have hFint : Integrable F (sphereLaw (N + 2)) := by
    refine (integrable_const C).mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [] with θ
    by_cases hθ :
          |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
            |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
              δ * θ (Fin.last (N + 1)))| ≤ ε
    · rw [show F θ = G θ by simp only [F, ite_eq_left hθ]]
      exact hGbound θ
    · rw [show F θ = 0 by simp only [F, ite_eq_right hθ], norm_zero]
      exact hC
  let J : (Fin N → ℝ) → ℝ := fun y =>
    ∫ s : ℝ, ∫ t : ℝ,
      F (normalizePi (doubleExtendLast y s t))
        ∂(gaussianReal 0 1) ∂(gaussianReal 0 1)
  have hcompNorm : Integrable
      (fun p : ((Fin N → ℝ) × ℝ) × ℝ =>
        F (normalizePi (doubleExtendLast p.1.1 p.1.2 p.2)))
      (((gaussianPi N).prod (gaussianReal 0 1)).prod
        (gaussianReal 0 1)) := by
    have hm := measurePreserving_doubleNormalize N
    have hi := (hm.integrable_comp hFmeas.aestronglyMeasurable).mpr hFint
    simpa [Function.comp_def] using hi
  have hq : Integrable
      (fun q : (Fin N → ℝ) × ℝ =>
        ∫ t : ℝ, F (normalizePi (doubleExtendLast q.1 q.2 t))
          ∂(gaussianReal 0 1))
      ((gaussianPi N).prod (gaussianReal 0 1)) := by
    simpa only [Prod.fst, Prod.snd] using hcompNorm.integral_prod_left
  have hJint : Integrable J (gaussianPi N) := by
    have h := hq.integral_prod_left
    simpa [J, Prod.fst, Prod.snd] using h
  let K : ℝ := 16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
    (a * b * δ)
  have hpoint : ∀ᵐ y ∂(gaussianPi N),
      ‖(ε ^ 2)⁻¹ * J y‖ ≤ C * (K * radialNorm y ^ 2) := by
    filter_upwards [ae_ne_zero_gaussianPi (n := N) hN] with y hy
    simpa [J, K, F, one_div] using
      (scratch_sphere_affine_weighted_double_slab_tail_bound
        hε ha hb hδ hsmall hy hG hC hGbound)
  have hscaled : Integrable (fun y : Fin N → ℝ => (ε ^ 2)⁻¹ * J y)
      (gaussianPi N) := hJint.const_mul ((ε ^ 2)⁻¹)
  have hmajor : Integrable (fun y : Fin N → ℝ => C * (K * radialNorm y ^ 2))
      (gaussianPi N) := by
    simpa [K] using
      ((integrable_radialNorm_sq_gaussianPi (N := N)).const_mul K).const_mul C
  have hrewrite :
      ∫ θ : Fin (N + 2) → ℝ, F θ ∂(sphereLaw (N + 2)) =
        ∫ y : Fin N → ℝ, J y ∂(gaussianPi N) := by
    have h := integral_sphereLaw_double_reindex (N := N) (F := F) hFint
    simpa [J] using h
  have hnorm :
      ‖∫ y : Fin N → ℝ, (ε ^ 2)⁻¹ * J y ∂(gaussianPi N)‖ ≤
        ∫ y : Fin N → ℝ, C * (K * radialNorm y ^ 2) ∂(gaussianPi N) :=
    norm_integral_le_of_norm_le hmajor hpoint
  calc
    ‖(1 / ε ^ 2) * ∫ θ : Fin (N + 2) → ℝ, F θ
        ∂(sphereLaw (N + 2))‖ =
        ‖(1 / ε ^ 2) * ∫ y : Fin N → ℝ, J y ∂(gaussianPi N)‖ := by
          rw [hrewrite]
    _ = ‖∫ y : Fin N → ℝ, (ε ^ 2)⁻¹ * J y ∂(gaussianPi N)‖ := by
          rw [integral_const_mul]
          congr 1
          simp [one_div]
    _ ≤ ∫ y : Fin N → ℝ, C * (K * radialNorm y ^ 2) ∂(gaussianPi N) := hnorm
    _ = C * (K * (N : ℝ)) := by
          rw [integral_const_mul, integral_const_mul,
            integral_radialNorm_sq_gaussianPi_eq_nat]
    _ = C * ((16 * (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 /
        (a * b * δ)) * (N : ℝ)) := by
          dsimp [K]


/-- The zero set of a nonzero linear form is null for the standard Gaussian measure. -/
lemma scratch_gaussian_linear_hyperplane_null
    {n : ℕ} {a : Fin n → ℝ} (ha : a ≠ 0) :
    (_root_.gaussianPi n) {x : Fin n → ℝ | ∑ i, a i * x i = 0} = 0 := by
  have hsum : ∑ i : Fin n, (a i) ^ 2 ≠ 0 := by
    intro hzero
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hpos : 0 < (a i) ^ 2 := sq_pos_of_ne_zero hi
    have hsumpos : 0 < ∑ j : Fin n, (a j) ^ 2 := by
      exact Finset.sum_pos' (fun j _ => sq_nonneg (a j))
        ⟨i, Finset.mem_univ i, hpos⟩
    exact (ne_of_gt hsumpos) hzero
  have hvar : (⟨∑ i : Fin n, (a i) ^ 2,
      Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩ : NNReal) ≠ 0 := by
    intro h
    exact hsum (congrArg Subtype.val h)
  have hmap :
      Measure.map (fun x : Fin n → ℝ => ∑ i, a i * x i) (_root_.gaussianPi n) =
        gaussianReal 0 (⟨∑ i : Fin n, (a i) ^ 2,
          Finset.sum_nonneg (fun i _ => sq_nonneg (a i))⟩ : NNReal) := by
    convert Gaussian.gaussianReal_map_linearForm n a using 1
    apply congrArg (fun v : NNReal => gaussianReal 0 v)
    apply Subtype.ext
    rfl
  have hset :
      {x : Fin n → ℝ | ∑ i, a i * x i = 0} =
        (fun x : Fin n → ℝ => ∑ i, a i * x i) ⁻¹' ({0} : Set ℝ) := by
    ext x
    simp
  have hmeas : Measurable (fun x : Fin n → ℝ => ∑ i, a i * x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  rw [hset, ← Measure.map_apply hmeas (MeasurableSet.singleton 0), hmap]
  exact (nullSingletonClass_gaussianReal hvar).measure_singleton 0

/-- If some two-coordinate minor `x_i y_j - x_j y_i` is nonzero, then the normalized directions of
`x` and `y` satisfy strict Cauchy–Schwarz: `(x̂ ⬝ ŷ)² < 1`. -/
lemma scratch_strict_normalized_dot_of_det_ne
    {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    {i j : Fin n}
    (hdet : x i * y j - x j * y i ≠ 0) :
    (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 := by
  let p : Fin n → ℝ := normalizePi x
  let q : Fin n → ℝ := normalizePi y
  have hp : p ⬝ᵥ p = 1 := by
    dsimp [p]
    exact dotProduct_self_normalizePi hx
  have hq : q ⬝ᵥ q = 1 := by
    dsimp [q]
    exact dotProduct_self_normalizePi hy
  have hle : (p ⬝ᵥ q) ^ 2 ≤ 1 :=
    Gaussian.sq_dotProduct_le_one_of_unit hp hq
  by_contra hnlt
  have heq : (p ⬝ᵥ q) ^ 2 = 1 := by
    have hge : 1 ≤ (p ⬝ᵥ q) ^ 2 := le_of_not_gt hnlt
    exact le_antisymm hle hge
  let pe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 p
  let qe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  have hpenorm : ‖pe‖ = 1 := by
    dsimp [pe]
    rw [norm_toLp_eq_sqrt_dotProduct, hp]
    norm_num
  have hqenorm : ‖qe‖ = 1 := by
    dsimp [qe]
    rw [norm_toLp_eq_sqrt_dotProduct, hq]
    norm_num
  have hinner : ⟪pe, qe⟫_ℝ = p ⬝ᵥ q := by
    dsimp [pe, qe]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial, dotProduct_comm]
  have habs : |p ⬝ᵥ q| = 1 := by
    have hsabs : |p ⬝ᵥ q| ^ 2 = 1 := by
      simpa [sq_abs] using heq
    nlinarith [abs_nonneg (p ⬝ᵥ q)]
  have hratio :
      |⟪pe, qe⟫_ℝ / (‖pe‖ * ‖qe‖)| = 1 := by
    rw [hinner, hpenorm, hqenorm, mul_one, div_one]
    exact habs
  obtain ⟨hne, r, hr, hscalar⟩ :=
    (abs_real_inner_div_norm_mul_norm_eq_one_iff pe qe).1 hratio
  have hqeq : q = r • p := by
    have hscalar' := congrArg
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) hscalar
    simpa [pe, qe, Pi.smul_apply] using hscalar'
  have hdetpq : p i * q j - p j * q i = 0 := by
    rw [hqeq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hdetxy : x i * y j - x j * y i = 0 := by
    have hx0 : x = radialNorm x • p := by
      dsimp [p]
      funext l
      simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
    have hy0 : y = radialNorm y • q := by
      dsimp [q]
      funext l
      simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
    rw [hx0, hy0]
    have hdetpq' : p i * q j - p j * q i = 0 := hdetpq
    simp only [Pi.smul_apply, smul_eq_mul] at *
    calc
      radialNorm x * p i * (radialNorm y * q j) -
          (radialNorm x * p j) * (radialNorm y * q i) =
          (radialNorm x * radialNorm y) * (p i * q j - p j * q i) := by ring
      _ = 0 := by rw [hdetpq']; ring
  exact hdet hdetxy

/-- For a fixed nonzero `x`, a Gaussian `y` almost surely has normalized direction not parallel to
`x`. The exceptional set lies in one hyperplane given by a nonzero determinant. -/
lemma scratch_ae_normalized_pair_sq_lt_one
    {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∀ᵐ y ∂(_root_.gaussianPi n),
      (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_fin]
    omega
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hcard i
  have hij : i ≠ j := hji.symm
  let a : Fin n → ℝ := Pi.single j (x i) - Pi.single i (x j)
  have ha : a ≠ 0 := by
    intro hzero
    have hv := congrFun hzero j
    dsimp [a] at hv
    simp [hji] at hv
    exact hi hv
  have hsumdet (y : Fin n → ℝ) :
      ∑ l : Fin n, a l * y l = x i * y j - x j * y i := by
    change a ⬝ᵥ y = _
    dsimp [a]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
  have hnull :
      (_root_.gaussianPi n) {y : Fin n → ℝ | ∑ l, a l * y l = 0} = 0 :=
    scratch_gaussian_linear_hyperplane_null ha
  rw [MeasureTheory.ae_iff]
  apply measure_mono_null ?_ hnull
  intro y hybad
  change ¬ (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 at hybad
  have hdet : x i * y j - x j * y i = 0 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    by_contra hdet
    have hge : 1 ≤ (normalizePi x ⬝ᵥ normalizePi y) ^ 2 :=
      le_of_not_gt hybad
    exact (not_lt_of_ge hge)
      (scratch_strict_normalized_dot_of_det_ne hx hy0 hdet)
  change ∑ l, a l * y l = 0
  rw [hsumdet]
  exact hdet

end
end UniqueGames.EldanMoshkovitz

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

/-- The radial monomial identity used by the Taylor remainder: for a measurable angular weight `G`,
the Gaussian integral of `G (y/|y|) · |y|^q` factors as a radial moment times the spherical
average of `G`. -/
lemma test_lintegral_normalizePi_mul_radialNorm_pow_eq
    {N q : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N) =
      (∫⁻ y, ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
  let R : (Fin N → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (radialNorm y ^ q)
  let W : (Fin N → ℝ) → ℝ≥0∞ := fun y => G (normalizePi y) * R y
  have hR : Measurable R :=
    (measurable_radialNorm.pow_const q).ennreal_ofReal
  have hW : Measurable W :=
    (hG.comp measurable_normalizePi).mul hR
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
      isCoIsometry_transpose hQ
    have hmp := measurePreserving_mulVec hQT
    have hnorm : ∀ y : Fin N → ℝ,
        R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y := by
      intro y
      simp [R, radialNorm_mulVec hQT]
    have hcomp : ∀ y : Fin N → ℝ,
        W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y := by
      intro y
      simp [W]
      rw [hnorm]
    calc
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
          ∫⁻ y, W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)
            ∂(gaussianPi N) := by
            apply lintegral_congr
            intro y
            exact (hcomp y).symm
      _ = ∫⁻ y, W y ∂(gaussianPi N) := by
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map hW hmp.measurable]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
        G (normalizePi ((p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2)) * R p.2 := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
          (p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd)
    exact (hG.comp (measurable_normalizePi.comp hmul)).mul
      (hR.comp measurable_snd)
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar N)
      (ν := gaussianPi N)
      (f := fun Q y => G (normalizePi
        ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y)
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    simp only [hstep1]
    simp
  have hθ₀ : (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ⬝ᵥ
      (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 1 := by
    simp
  have hinner : ∀ᵐ y ∂(gaussianPi N),
      (∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N)) =
        haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hnormy := dotProduct_self_normalizePi hy
    have hQTpoint : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          (Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
        isCoIsometry_transpose hQ
      exact normalizePi_mulVec hQT y
    have hslice : Measurable fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
        G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) :=
      measurable_haarSphereAvg_slice hG (normalizePi y)
    have hrewrite :
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y) =
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) * R y) := by
      funext Q
      rw [hQTpoint Q]
    rw [hrewrite, lintegral_mul_const _ hslice]
    simp only [haarSphereAvg, R]
    exact congrArg (fun a => a * ENNReal.ofReal (radialNorm y ^ q))
      (haarSphereAvg_congr hG hnormy hθ₀)
  have hconst :
      ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) =
      haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := by
    exact lintegral_const_mul _ hR
  calc
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) := by
          rw [hleft]
    _ = ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) := hswap
    _ = ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := hconst
    _ = (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
          rw [lintegral_sphereLaw_eq_haarSphereAvg hN hG hθ₀]
          ring

/-- The radial factorization of `test_lintegral_normalizePi_mul_radialNorm_pow_eq` with an
arbitrary measurable radial weight in place of `|y|^q`. Used for the separable Taylor majorant. -/
lemma scratch_lintegral_normalizePi_mul_radialWeight_eq
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {R : (Fin N → ℝ) → ℝ≥0∞} (hR : Measurable R)
    (hRinv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y) :
    ∫⁻ y, G (normalizePi y) * R y ∂(gaussianPi N) =
      (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
  let W : (Fin N → ℝ) → ℝ≥0∞ := fun y => G (normalizePi y) * R y
  have hW : Measurable W :=
    (hG.comp measurable_normalizePi).mul hR
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
      isCoIsometry_transpose hQ
    have hnorm : ∀ y : Fin N → ℝ,
        R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y := by
      intro y
      exact hRinv Q y
    calc
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
          ∫⁻ y, W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)
            ∂(gaussianPi N) := by
            apply lintegral_congr
            intro y
            simp only [W]
            rw [hnorm]
      _ = ∫⁻ y, W y ∂(gaussianPi N) := by
        have hmp := measurePreserving_mulVec hQT
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map hW hmp.measurable]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
        G (normalizePi ((p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2)) * R p.2 := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
          (p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd)
    exact (hG.comp (measurable_normalizePi.comp hmul)).mul
      (hR.comp measurable_snd)
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar N)
      (ν := gaussianPi N)
      (f := fun Q y => G (normalizePi
        ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y)
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    simp only [hstep1]
    simp
  have hθ₀ : (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ⬝ᵥ
      (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 1 := by
    simp
  have hinner : ∀ᵐ y ∂(gaussianPi N),
      (∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N)) =
        haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hnormy := dotProduct_self_normalizePi hy
    have hQTpoint : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          (Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
        isCoIsometry_transpose hQ
      exact normalizePi_mulVec hQT y
    have hslice : Measurable fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
        G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) :=
      measurable_haarSphereAvg_slice hG (normalizePi y)
    have hrewrite :
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y) =
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) * R y) := by
      funext Q
      rw [hQTpoint Q]
    rw [hrewrite, lintegral_mul_const _ hslice]
    exact congrArg (fun a => a * R y)
      (haarSphereAvg_congr hG hnormy hθ₀)
  have hconst :
      ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) =
      haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := by
    exact lintegral_const_mul _ hR
  calc
    ∫⁻ y, G (normalizePi y) * R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) := by
          rw [hleft]
    _ = ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) := hswap
    _ = ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := hconst
    _ = (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
          rw [lintegral_sphereLaw_eq_haarSphereAvg hN hG hθ₀]
          ring

/-- The two-source form of the radial factorization: both source radii are integrated out before
the angular integral of the joint angular kernel. -/
lemma scratch_lintegral_prod_normalizePi_mul_radialWeight_eq
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    {Ra Rb : (Fin N → ℝ) → ℝ≥0∞}
    (hRa : Measurable Ra) (hRb : Measurable Rb)
    (hRai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x)
    (hRbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y) :
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) * Ra x * Rb y
        ∂(gaussianPi N) ∂(gaussianPi N) =
      (∫⁻ x, Ra x ∂(gaussianPi N)) *
        (∫⁻ y, Rb y ∂(gaussianPi N)) *
          ∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
  let A : ℝ≥0∞ := ∫⁻ x, Ra x ∂(gaussianPi N)
  let B : ℝ≥0∞ := ∫⁻ y, Rb y ∂(gaussianPi N)
  let H : (Fin N → ℝ) → ℝ≥0∞ := fun θ =>
    ∫⁻ φ, G θ φ ∂(sphereLaw N)
  have hGslice (x : Fin N → ℝ) :
      Measurable (fun y : Fin N → ℝ => G (normalizePi x) (normalizePi y)) := by
    exact hG.comp
      (measurable_const.prodMk measurable_normalizePi)
  have hGslice_angle (x : Fin N → ℝ) :
      Measurable (fun φ : Fin N → ℝ => G (normalizePi x) φ) := by
    exact hG.comp (measurable_const.prodMk measurable_id)
  have hinner (x : Fin N → ℝ) :
      ∫⁻ y, G (normalizePi x) (normalizePi y) * Rb y ∂(gaussianPi N) =
        B * ∫⁻ φ, G (normalizePi x) φ ∂(sphereLaw N) := by
    simpa [B] using
      (scratch_lintegral_normalizePi_mul_radialWeight_eq
        (N := N) hN (G := fun φ => G (normalizePi x) φ)
        (hGslice_angle x) hRb (fun Q y => hRbi Q y))
  have houter : Measurable H :=
    hG.lintegral_prod_right'
  have hHnorm : Measurable (fun x : Fin N → ℝ => H (normalizePi x)) :=
    houter.comp measurable_normalizePi
  have hbase : Measurable
      (fun x : Fin N → ℝ => H (normalizePi x) * Ra x) :=
    hHnorm.mul hRa
  have hinner_meas (x : Fin N → ℝ) :
      Measurable (fun y : Fin N → ℝ =>
        G (normalizePi x) (normalizePi y) * Rb y) :=
    (hGslice x).mul hRb
  calc
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) * Ra x * Rb y
        ∂(gaussianPi N) ∂(gaussianPi N) =
      ∫⁻ x, (∫⁻ y,
        G (normalizePi x) (normalizePi y) * Rb y ∂(gaussianPi N)) * Ra x
        ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          calc
            ∫⁻ y, G (normalizePi x) (normalizePi y) * Ra x * Rb y
                ∂(gaussianPi N) =
              ∫⁻ y, (G (normalizePi x) (normalizePi y) * Rb y) * Ra x
                ∂(gaussianPi N) := by
                  apply lintegral_congr
                  intro y
                  ring
            _ = (∫⁻ y, G (normalizePi x) (normalizePi y) * Rb y
                ∂(gaussianPi N)) * Ra x :=
              lintegral_mul_const (Ra x) (hinner_meas x)
    _ = ∫⁻ x, (B * ∫⁻ φ, G (normalizePi x) φ ∂(sphereLaw N)) * Ra x
        ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          rw [hinner]
    _ = ∫⁻ x, B * (H (normalizePi x) * Ra x) ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          dsimp [H]
          ring
    _ = B * ∫⁻ x, H (normalizePi x) * Ra x ∂(gaussianPi N) :=
      lintegral_const_mul B hbase
    _ = B * (A * ∫⁻ θ, H θ ∂(sphereLaw N)) := by
      congr 1
      simpa [A] using
        (scratch_lintegral_normalizePi_mul_radialWeight_eq
          (N := N) hN (G := H) houter hRa (fun Q x => hRai Q x))
    _ = A * B * ∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
      dsimp [H]
      ring

/-- The separable radial weight used in the majorant of the canonical `h₁` limit for `n ≥ 3` is
Gaussian-integrable: near the origin by the inverse first radial moment, and at large radius by
a polynomial moment. -/
lemma scratch_integrable_radial_weight
    {N k : ℕ} (hN : 2 ≤ N) :
    Integrable
      (fun x : Fin N → ℝ =>
        (1 + radialNorm x) ^ (2 * k) / radialNorm x)
      (gaussianPi N) := by
  have hinv : Integrable (fun x : Fin N → ℝ => (radialNorm x)⁻¹)
      (gaussianPi N) := by
    have h := integrable_inv_natPow_gaussianPi (n := N) (q := 1) (by omega)
    convert h using 1
    funext x
    rw [norm_toLp_eq_sqrt_dotProduct]
    simp [radialNorm, Real.rpow_neg_one]
  have hpow : Integrable
      (fun x : Fin N → ℝ => radialNorm x ^ (2 * k))
      (gaussianPi N) :=
    integrable_radialNorm_pow_gaussianPi
  have hmajor : Integrable
      (fun x : Fin N → ℝ =>
        (2 : ℝ) ^ (2 * k) *
          ((radialNorm x)⁻¹ + radialNorm x ^ (2 * k)))
      (gaussianPi N) := by
    simpa using (hinv.add hpow).const_mul ((2 : ℝ) ^ (2 * k))
  have hmeas : Measurable
      (fun x : Fin N → ℝ =>
        (1 + radialNorm x) ^ (2 * k) / radialNorm x) := by
    exact ((measurable_const.add measurable_radialNorm).pow_const (2 * k)).div
      measurable_radialNorm
  refine hmajor.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [] with x
  have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
  by_cases hr0 : radialNorm x = 0
  · simp [hr0]
  have hrpos : 0 < radialNorm x := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hsmall : radialNorm x ≤ 1
  · have hpow : (1 + radialNorm x) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hfirst :
        (1 + radialNorm x) ^ (2 * k) / radialNorm x ≤
          (2 : ℝ) ^ (2 * k) * (radialNorm x)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hr)
    calc
      ‖(1 + radialNorm x) ^ (2 * k) / radialNorm x‖ =
          (1 + radialNorm x) ^ (2 * k) / radialNorm x := by
            rw [Real.norm_of_nonneg]
            exact div_nonneg (by positivity) hr
      _ ≤ (2 : ℝ) ^ (2 * k) * (radialNorm x)⁻¹ := hfirst
      _ ≤ (2 : ℝ) ^ (2 * k) *
          ((radialNorm x)⁻¹ + radialNorm x ^ (2 * k)) := by
            apply mul_le_mul_of_nonneg_left
            · exact le_add_of_nonneg_right (pow_nonneg hr _)
            · positivity
  · have hone : 1 ≤ radialNorm x := le_of_not_ge hsmall
    have hbase : 1 + radialNorm x ≤ 2 * radialNorm x := by
      nlinarith
    have hpow : (1 + radialNorm x) ^ (2 * k) ≤
        (2 * radialNorm x) ^ (2 * k) := by
      exact pow_le_pow_left₀ (by positivity) hbase _
    have hinv : (radialNorm x)⁻¹ ≤ (1 : ℝ) :=
      inv_le_one_of_one_le₀ hone
    have hfirst :
        (1 + radialNorm x) ^ (2 * k) / radialNorm x ≤
          (2 : ℝ) ^ (2 * k) * radialNorm x ^ (2 * k) := by
      rw [div_eq_mul_inv]
      calc
        (1 + radialNorm x) ^ (2 * k) * (radialNorm x)⁻¹ ≤
            (2 * radialNorm x) ^ (2 * k) * (radialNorm x)⁻¹ :=
          mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hr)
        _ ≤ (2 * radialNorm x) ^ (2 * k) * 1 :=
          mul_le_mul_of_nonneg_left hinv (pow_nonneg (by positivity) _)
        _ = (2 : ℝ) ^ (2 * k) * radialNorm x ^ (2 * k) := by
          rw [mul_pow]
          ring
    calc
      ‖(1 + radialNorm x) ^ (2 * k) / radialNorm x‖ =
          (1 + radialNorm x) ^ (2 * k) / radialNorm x := by
            rw [Real.norm_of_nonneg]
            exact div_nonneg (by positivity) hr
      _ ≤ (2 : ℝ) ^ (2 * k) * radialNorm x ^ (2 * k) := hfirst
      _ ≤ (2 : ℝ) ^ (2 * k) *
          ((radialNorm x)⁻¹ + radialNorm x ^ (2 * k)) := by
            apply mul_le_mul_of_nonneg_left
            · exact le_add_of_nonneg_left
                (a := radialNorm x ^ (2 * k))
                (b := (radialNorm x)⁻¹)
                (inv_nonneg.mpr hr)
            · positivity

/-- Integrability of a product of an angular kernel and two integrable radial weights, the
real-valued form of the two-source radial factorization. Used for the majorant of the canonical
`h₁` limit for `n ≥ 3`. -/
lemma scratch_integrable_prod_normalizePi_mul_radialWeight
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    (hGint : Integrable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)
      ((sphereLaw N).prod (sphereLaw N)))
    {Ra Rb : (Fin N → ℝ) → ℝ}
    (hRa : Measurable Ra) (hRb : Measurable Rb)
    (hRai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x)
    (hRbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y)
    (hRaint : Integrable Ra (gaussianPi N))
    (hRbint : Integrable Rb (gaussianPi N))
    (hRan : ∀ x, 0 ≤ Ra x) (hRbn : ∀ x, 0 ≤ Rb x) :
    Integrable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2) * Ra p.1 * Rb p.2)
      ((gaussianPi N).prod (gaussianPi N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let F : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal |G (normalizePi p.1) (normalizePi p.2)| *
      ENNReal.ofReal (Ra p.1) * ENNReal.ofReal (Rb p.2)
  have hGsource : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        G (normalizePi p.1) (normalizePi p.2)) := by
    exact hG.comp ((measurable_normalizePi.comp measurable_fst).prodMk
      (measurable_normalizePi.comp measurable_snd))
  have hF : Measurable F := by
    exact ((ENNReal.measurable_ofReal.comp (measurable_abs.comp hGsource)).mul
      (ENNReal.measurable_ofReal.comp (hRa.comp measurable_fst))).mul
        (ENNReal.measurable_ofReal.comp (hRb.comp measurable_snd))
  have hGenn : Measurable
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ENNReal.ofReal |G p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (measurable_abs.comp hG)
  have hRaE : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (Ra x)) :=
    ENNReal.measurable_ofReal.comp hRa
  have hRbE : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (Rb x)) :=
    ENNReal.measurable_ofReal.comp hRb
  have hRaEi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      ENNReal.ofReal (Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x)) =
        ENNReal.ofReal (Ra x) := by
    intro Q x
    rw [hRai Q x]
  have hRbEi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      ENNReal.ofReal (Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x)) =
        ENNReal.ofReal (Rb x) := by
    intro Q x
    rw [hRbi Q x]
  have hfactor := scratch_lintegral_prod_normalizePi_mul_radialWeight_eq
    (N := N) (G := fun θ φ => ENNReal.ofReal |G θ φ|)
    (Ra := fun x => ENNReal.ofReal (Ra x))
    (Rb := fun y => ENNReal.ofReal (Rb y))
    hN hGenn hRaE hRbE hRaEi hRbEi
  have hRa_of :
      ENNReal.ofReal (∫ x, Ra x ∂γ) =
        ∫⁻ x, ENNReal.ofReal (Ra x) ∂γ :=
    ofReal_integral_eq_lintegral_ofReal hRaint
      (ae_of_all _ hRan)
  have hRb_of :
      ENNReal.ofReal (∫ x, Rb x ∂γ) =
        ∫⁻ x, ENNReal.ofReal (Rb x) ∂γ :=
    ofReal_integral_eq_lintegral_ofReal hRbint
      (ae_of_all _ hRbn)
  have hRa_lt : (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ) < (⊤ : ℝ≥0∞) := by
    rw [← hRa_of]
    exact ENNReal.ofReal_lt_top
  have hRb_lt : (∫⁻ x, ENNReal.ofReal (Rb x) ∂γ) < (⊤ : ℝ≥0∞) := by
    rw [← hRb_of]
    exact ENNReal.ofReal_lt_top
  have hangle : (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ),
      ENNReal.ofReal |G p.1 p.2| ∂(σ.prod σ)) < (⊤ : ℝ≥0∞) := by
    simpa [σ, Real.norm_eq_abs] using hGint.norm.lintegral_lt_top
  have hangle_iter :
      (∫⁻ θ, ∫⁻ φ, ENNReal.ofReal |G θ φ| ∂σ ∂σ) < (⊤ : ℝ≥0∞) := by
    rw [← MeasureTheory.lintegral_prod
      (μ := σ) (ν := σ)
      (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal |G p.1 p.2|)
      hGenn.aemeasurable]
    exact hangle
  have hFprod :
      (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) <
        (⊤ : ℝ≥0∞) := by
    have hfactor' :
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
          (∫⁻ x, ENNReal.ofReal (Ra x) ∂γ) *
            (∫⁻ y, ENNReal.ofReal (Rb y) ∂γ) *
              ∫⁻ θ, ∫⁻ φ, ENNReal.ofReal |G θ φ| ∂σ ∂σ := by
      calc
        (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), F p ∂(γ.prod γ)) =
            ∫⁻ x, ∫⁻ y, F (x, y) ∂γ ∂γ :=
          MeasureTheory.lintegral_prod F hF.aemeasurable
        _ = _ := by
          simpa [F] using hfactor
    rw [hfactor']
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hRa_lt hRb_lt) hangle_iter
  let W : ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun p =>
    G (normalizePi p.1) (normalizePi p.2) * Ra p.1 * Rb p.2
  have hWmeas : Measurable W := by
    exact ((hGsource.mul (hRa.comp measurable_fst)).mul
      (hRb.comp measurable_snd))
  refine ⟨hWmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    (∫⁻ p : (Fin N → ℝ) × (Fin N → ℝ), ‖W p‖ₑ ∂(γ.prod γ)) =
        ∫⁻ p, F p ∂(γ.prod γ) := by
      apply lintegral_congr
      intro p
      dsimp [W, F]
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul,
        ENNReal.ofReal_mul
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
        ENNReal.ofReal_mul (abs_nonneg _),
        abs_of_nonneg (hRan p.1), abs_of_nonneg (hRbn p.2)]
    _ < (⊤ : ℝ≥0∞) := hFprod

/-- Growth of a polynomial in three variables: if `B ≥ 1` and `|z_i| ≤ B` for all `i`, then
`‖p(z)‖ ≤ (∑ |coefficients of p|) · B ^ totalDegree p`. Used to make the canonical `h₁` numerator
separable in the two source radii. -/
lemma scratch_mvPolynomial_eval_growth
    {p : MvPolynomial (Fin 3) ℝ} {z : Fin 3 → ℝ} {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ i, |z i| ≤ B) :
    ‖MvPolynomial.eval z p‖ ≤
      (∑ d ∈ p.support, ‖p.coeff d‖) * B ^ p.totalDegree := by
  have heval :
      MvPolynomial.eval z p =
        ∑ d ∈ p.support, p.coeff d * d.prod (fun i e => z i ^ e) := by
    calc
      MvPolynomial.eval z p =
          MvPolynomial.eval z (∑ d ∈ p.support, MvPolynomial.monomial d
            (p.coeff d)) := congrArg (MvPolynomial.eval z) p.as_sum
      _ = ∑ d ∈ p.support, p.coeff d * d.prod (fun i e => z i ^ e) := by
        simp only [map_sum, MvPolynomial.eval_monomial]
  rw [heval]
  calc
    ‖∑ d ∈ p.support, p.coeff d * d.prod (fun i e => z i ^ e)‖ ≤
        ∑ d ∈ p.support, ‖p.coeff d * d.prod (fun i e => z i ^ e)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ * B ^ p.totalDegree := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      have hzprod :
          ‖d.prod (fun i e => z i ^ e)‖ ≤ B ^ (d.sum (fun _ e => e)) := by
        rw [Finsupp.prod, norm_prod]
        calc
          (∏ i ∈ d.support, ‖z i ^ d i‖) =
              ∏ i ∈ d.support, ‖z i‖ ^ d i := by
                simp only [norm_pow]
          _ = ∏ i ∈ d.support, ‖z i‖ ^ d i := rfl
          _ ≤ ∏ i ∈ d.support, B ^ d i := by
            apply Finset.prod_le_prod₀
            · intro i hi
              exact pow_nonneg (norm_nonneg _) _
            · intro i hi
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg (z i)) (hz i) _
          _ = B ^ (d.sum (fun _ e => e)) := by
            rw [Finset.prod_pow_eq_pow_sum]
            simp [Finsupp.sum]
      have hzprod' :
          ‖p.coeff d‖ * ‖d.prod (fun i e => z i ^ e)‖ ≤
            ‖p.coeff d‖ * B ^ (d.sum (fun _ e => e)) :=
        mul_le_mul_of_nonneg_left hzprod (norm_nonneg _)
      calc
        ‖p.coeff d‖ * ‖d.prod (fun i e => z i ^ e)‖ ≤
            ‖p.coeff d‖ * B ^ (d.sum (fun _ e => e)) := hzprod'
        _ ≤ ‖p.coeff d‖ * B ^ p.totalDegree := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hB (MvPolynomial.le_totalDegree hd))
            (norm_nonneg _)
    _ = (∑ d ∈ p.support, ‖p.coeff d‖) * B ^ p.totalDegree := by
      rw [Finset.sum_mul]

/-- The canonical `h₁` numerator has a separable polynomial-growth majorant in the two source radii
`r`, `s`, uniformly in the angular correlation `ρ` with `ρ² ≤ 1`. -/
lemma scratch_canonical_h1_separable_growth
    {N k : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (r s ρ : ℝ), ρ ^ 2 ≤ 1 →
      ‖MvPolynomial.eval
          (canonicalCoordinates r (s * ρ)
            (s * Real.sqrt (max (1 - ρ ^ 2) 0)))
          (canonicalH1Polynomial (N := N) (k := k))‖ ≤
        C * (1 + |r|) ^ (2 * k) * (1 + |s|) ^ (2 * k) := by
  let p : MvPolynomial (Fin 3) ℝ :=
    canonicalH1Polynomial (N := N) (k := k)
  let C₀ : ℝ := ∑ d ∈ p.support, ‖p.coeff d‖
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  refine ⟨C₀ + 1, add_pos_of_nonneg_of_pos hC₀ zero_lt_one, ?_⟩
  intro r s ρ hρ
  let δ : ℝ := Real.sqrt (max (1 - ρ ^ 2) 0)
  let B : ℝ := 1 + |r| + |s|
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [abs_nonneg r, abs_nonneg s]
  have hρabs : |ρ| ≤ 1 := by
    have hρ' : |ρ| ^ 2 ≤ (1 : ℝ) := by
      simpa [sq_abs] using hρ
    nlinarith [hρ', abs_nonneg ρ]
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    have hmax : max (1 - ρ ^ 2) 0 ≤ 1 := by
      apply max_le
      · nlinarith [sq_nonneg ρ]
      · norm_num
    have hsquare := Real.sq_sqrt (le_max_right (1 - ρ ^ 2) 0)
    nlinarith
  have hz : ∀ i, |canonicalCoordinates r (s * ρ) (s * δ) i| ≤ B := by
    intro i
    by_cases hi0 : i = (0 : Fin 3)
    · subst i
      simp only [canonicalCoordinates_zero]
      dsimp [B]
      linarith [abs_nonneg r, abs_nonneg s]
    by_cases hi1 : i = (1 : Fin 3)
    · subst i
      simp only [canonicalCoordinates_one]
      rw [abs_mul]
      have hsρ : |s| * |ρ| ≤ |s| := by
        exact mul_le_of_le_one_right (abs_nonneg s) hρabs
      dsimp [B]
      linarith [abs_nonneg r, abs_nonneg s, hsρ]
    · have hi2 : i = (2 : Fin 3) := by
        apply Fin.ext
        have hi := i.isLt
        omega
      subst i
      simp only [canonicalCoordinates_two]
      rw [abs_mul, abs_of_nonneg hδ0]
      have hsδ : |s| * δ ≤ |s| := by
        exact mul_le_of_le_one_right (abs_nonneg s) hδ1
      dsimp [B]
      linarith [abs_nonneg r, abs_nonneg s, hsδ]
  have heval := scratch_mvPolynomial_eval_growth
    (p := p)
    (z := canonicalCoordinates r (s * ρ) (s * δ))
    hB hz
  have hdegree :
      p.totalDegree ≤ 2 * k := by
    dsimp [p]
    exact totalDegree_canonicalH1Polynomial_le
  have hpow : B ^ p.totalDegree ≤ B ^ (2 * k) :=
    pow_le_pow_right₀ hB hdegree
  have hsep :
      B ^ (2 * k) ≤ ((1 + |r|) * (1 + |s|)) ^ (2 * k) := by
    apply pow_le_pow_left₀ (by positivity) _ _
    dsimp [B]
    nlinarith [mul_nonneg (abs_nonneg r) (abs_nonneg s)]
  calc
    ‖MvPolynomial.eval
        (canonicalCoordinates r (s * ρ)
          (s * Real.sqrt (max (1 - ρ ^ 2) 0)))
        (canonicalH1Polynomial (N := N) (k := k))‖ =
        ‖MvPolynomial.eval (canonicalCoordinates r (s * ρ) (s * δ)) p‖ := by
          rfl
    _ ≤ C₀ * B ^ p.totalDegree := heval
    _ ≤ C₀ * B ^ (2 * k) :=
      mul_le_mul_of_nonneg_left hpow hC₀
    _ ≤ C₀ * ((1 + |r|) * (1 + |s|)) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left hsep hC₀
    _ = C₀ * (1 + |r|) ^ (2 * k) * (1 + |s|) ^ (2 * k) := by
      rw [mul_pow]
      ring
    _ ≤ (C₀ + 1) * (1 + |r|) ^ (2 * k) * (1 + |s|) ^ (2 * k) := by
      have hp : 0 ≤ (1 + |r|) ^ (2 * k) * (1 + |s|) ^ (2 * k) := by positivity
      nlinarith

lemma scratch_coord_le_radialNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ radialNorm x := by
  have hsum : 0 ≤ ∑ j : Fin n, x j ^ 2 := by
    exact Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
  have hi : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i)
  have hsqrt : radialNorm x = Real.sqrt (∑ j : Fin n, x j ^ 2) := by
    simp [radialNorm, dotProduct, pow_two]
  rw [hsqrt]
  exact (sq_le_sq₀ (abs_nonneg (x i)) (Real.sqrt_nonneg _)).mp
    (by simpa [Real.sq_sqrt hsum] using hi)

lemma scratch_hermite_entry_radial_growth
    {n k : ℕ} (I : Fin k → Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℝ,
      ‖hermiteTensorEntry x I‖ ≤ C * (1 + radialNorm x) ^ k := by
  obtain ⟨C0, hC0, hbound⟩ :=
    Gaussian.hermiteMulti_polynomial_bound (n := n) (multIdx I)
  have h2n : 0 < (2 : ℝ) ^ n := by positivity
  refine ⟨C0 * (2 : ℝ) ^ n, mul_pos hC0 h2n, ?_⟩
  intro x
  let r : ℝ := radialNorm x
  have hr : 0 ≤ r := by
    dsimp [r, radialNorm]
    exact Real.sqrt_nonneg _
  have hcoord : ∀ i : Fin n, |x i| ≤ r := by
    intro i
    dsimp [r]
    exact scratch_coord_le_radialNorm x i
  have hfac : ∀ i : Fin n,
      1 + |x i| ^ multIdx I i ≤
        2 * (1 + r) ^ multIdx I i := by
    intro i
    have hbase : |x i| ≤ 1 + r :=
      le_trans (hcoord i) (by linarith [hr])
    have hpow : |x i| ^ multIdx I i ≤
        (1 + r) ^ multIdx I i :=
      pow_le_pow_left₀ (a := |x i|) (b := 1 + r)
        (abs_nonneg (x i)) hbase _
    have hpow1 : (1 : ℝ) ≤ (1 + r) ^ multIdx I i := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ multIdx I i := by simp
        _ ≤ (1 + r) ^ multIdx I i :=
          pow_le_pow_left₀ (a := (1 : ℝ)) (b := 1 + r)
            (by norm_num) (by linarith [hr]) _
    nlinarith
  have hprod :
      (∏ i : Fin n, (1 + |x i| ^ multIdx I i)) ≤
        (∏ i : Fin n, (2 * (1 + r) ^ multIdx I i)) := by
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfac i)
  have hprod' :
      (∏ i : Fin n, (2 * (1 + r) ^ multIdx I i)) =
        (2 : ℝ) ^ n * (1 + r) ^ k := by
    calc
      (∏ i : Fin n, (2 * (1 + r) ^ multIdx I i)) =
          (∏ i : Fin n, (2 : ℝ)) *
            ∏ i : Fin n, (1 + r) ^ multIdx I i := by
        rw [Finset.prod_mul_distrib]
      _ = (2 : ℝ) ^ n * ∏ i : Fin n, (1 + r) ^ multIdx I i := by simp
      _ = (2 : ℝ) ^ n * (1 + r) ^ (∑ i : Fin n, multIdx I i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
      _ = (2 : ℝ) ^ n * (1 + r) ^ k := by
        congr 2
        simpa [Gaussian.multiDegree] using (multiDegree_multIdx I)
  calc
    ‖hermiteTensorEntry x I‖ =
        ‖Gaussian.hermiteMulti (n := n) (multIdx I) x‖ := by rfl
    _ ≤ C0 * ∏ i : Fin n, (1 + |x i| ^ multIdx I i) := hbound x
    _ ≤ C0 * ∏ i : Fin n, (2 * (1 + r) ^ multIdx I i) := by
      exact mul_le_mul_of_nonneg_left hprod hC0.le
    _ = C0 * ((2 : ℝ) ^ n * (1 + r) ^ k) := by rw [hprod']
    _ = C0 * (2 : ℝ) ^ n * (1 + radialNorm x) ^ k := by
      dsimp [r]
      ring

lemma scratch_applyTensor_radial_growth
    {n k : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : Fin n → ℝ) (x : Fin n → ℝ)
      (I : Fin k → Fin n), (∀ i, |θ i| ≤ 1) →
      ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I‖ ≤
        C * (1 + radialNorm x) ^ k := by
  choose C hC hentry using
    (fun J : Fin k → Fin n => scratch_hermite_entry_radial_growth J)
  let Csum : ℝ := ∑ J : Fin k → Fin n, C J
  have hidx : Nonempty (Fin k → Fin n) := by
    let z : Fin k → Fin n := fun _ => ⟨0, hn⟩
    exact ⟨z⟩
  have hCsum : 0 < Csum := by
    dsimp [Csum]
    exact Finset.sum_pos' (fun J _ => (hC J).le)
      ⟨(fun _ : Fin k => ⟨0, hn⟩), Finset.mem_univ _, hC _⟩
  have hentry_proj : ∀ (θ : Fin n → ℝ) (a b : Fin n),
      (∀ i, |θ i| ≤ 1) → ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
    intro θ a b hθ
    rw [projPerpMatrix_apply]
    calc
      ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
          ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a‖ * ‖θ b‖) := by
        gcongr
        · by_cases hab : a = b <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a
        · simpa [Real.norm_eq_abs] using hθ b
      _ = 2 := by norm_num
  have hprod_proj :
      ∀ (θ : Fin n → ℝ) (I J : Fin k → Fin n),
        (∀ i, |θ i| ≤ 1) →
        ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ ≤ (2 : ℝ) ^ k := by
    intro θ I J hθ
    rw [norm_prod]
    calc
      ∏ r : Fin k, ‖projPerpMatrix θ (J r) (I r)‖ ≤
          ∏ r : Fin k, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun r _ => norm_nonneg _)
          (fun r _ => hentry_proj θ (J r) (I r) hθ)
      _ = (2 : ℝ) ^ k := by simp
  have h2k : 0 < (2 : ℝ) ^ k := by positivity
  refine ⟨(2 : ℝ) ^ k * Csum, mul_pos h2k hCsum, ?_⟩
  intro θ x I hθ
  have hterm : ∀ J : Fin k → Fin n,
      ‖hermiteTensorEntry x J *
          ∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ ≤
        C J * (1 + radialNorm x) ^ k * (2 : ℝ) ^ k := by
    intro J
    rw [norm_mul]
    have hrad : 0 ≤ radialNorm x := by
      dsimp [radialNorm]
      exact Real.sqrt_nonneg _
    have hbase : 0 ≤ C J * (1 + radialNorm x) ^ k :=
      mul_nonneg (hC J).le (pow_nonneg (by linarith) _)
    exact mul_le_mul (hentry J x) (hprod_proj θ I J hθ)
      (norm_nonneg _) hbase
  rw [applyTensor]
  calc
    ‖∑ J : Fin k → Fin n,
        hermiteTensorEntry x J * ∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ ≤
        ∑ J : Fin k → Fin n,
          ‖hermiteTensorEntry x J * ∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ J : Fin k → Fin n,
        C J * (1 + radialNorm x) ^ k * (2 : ℝ) ^ k :=
      Finset.sum_le_sum (fun J _ => hterm J)
    _ = (∑ J : Fin k → Fin n, C J * (1 + radialNorm x) ^ k) *
        (2 : ℝ) ^ k := by
      rw [← Finset.sum_mul]
    _ = Csum * (1 + radialNorm x) ^ k * (2 : ℝ) ^ k := by
      rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ k * Csum * (1 + radialNorm x) ^ k := by ring

/-- The projected-Hermite kernel `∑_I (P_θ H(x))_I (P_θ H(y))_I` grows polynomially in the sources:
it is at most `C (1 + |x|)^k (1 + |y|)^k` uniformly over `θ` with `|θ_i| ≤ 1`. -/
lemma scratch_projectedHermite_kernel_radial_growth
    {n k : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ x y : Fin n → ℝ),
      (∀ i, |θ i| ≤ 1) →
      ‖∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I‖ ≤
        C * (1 + radialNorm x) ^ k * (1 + radialNorm y) ^ k := by
  obtain ⟨C₀, hC₀, happly⟩ :=
    scratch_applyTensor_radial_growth (n := n) (k := k) hn
  have hidx : Nonempty (Fin k → Fin n) := by
    let z : Fin k → Fin n := fun _ => ⟨0, hn⟩
    exact ⟨z⟩
  have hcard : 0 < (Fintype.card (Fin k → Fin n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hidx)
  let C : ℝ := (Fintype.card (Fin k → Fin n) : ℝ) * C₀ ^ 2
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro θ x y hθ
  have hterm : ∀ I : Fin k → Fin n,
      ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I‖ ≤
        (C₀ * (1 + radialNorm x) ^ k) *
          (C₀ * (1 + radialNorm y) ^ k) := by
    intro I
    rw [norm_mul]
    have hxrad : 0 ≤ radialNorm x := by
      dsimp [radialNorm]
      exact Real.sqrt_nonneg _
    have hyrad : 0 ≤ radialNorm y := by
      dsimp [radialNorm]
      exact Real.sqrt_nonneg _
    have hxbase : 0 ≤ C₀ * (1 + radialNorm x) ^ k :=
      mul_nonneg hC₀.le (pow_nonneg (by linarith) _)
    exact mul_le_mul (happly θ x I hθ) (happly θ y I hθ)
      (norm_nonneg _) hxbase
  calc
    ‖∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I‖ ≤
        ∑ I : Fin k → Fin n,
          ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I‖ :=
      norm_sum_le _ _
    _ ≤ ∑ I : Fin k → Fin n,
          (C₀ * (1 + radialNorm x) ^ k) *
            (C₀ * (1 + radialNorm y) ^ k) :=
      Finset.sum_le_sum (fun I _ => hterm I)
    _ = C * (1 + radialNorm x) ^ k * (1 + radialNorm y) ^ k := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp [C]
      ring

/-- The one-slab probability estimate for an arbitrary unit normal, by rotation from the coordinate
case. -/
lemma scratch_unit_normal_slab_probability
    {N : ℕ} (hN : 0 < N) {v : Fin (N + 2) → ℝ}
    (hv : v ⬝ᵥ v = 1) {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    (1 / η) * ∫ θ : Fin (N + 2) → ℝ,
        (if |v ⬝ᵥ θ| ≤ η then (1 : ℝ) else 0)
          ∂(sphereLaw (N + 2)) ≤
      4 * (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ y : Fin (N + 1) → ℝ, radialNorm y ∂(gaussianPi (N + 1))) := by
  let l : Fin (N + 2) := Fin.last (N + 1)
  let e : Fin (N + 2) → ℝ := Pi.single l (1 : ℝ)
  obtain ⟨Q, hQ, hQmap⟩ :=
    exists_rotation_map (u := v) (v := e) hv (by
      dsimp [e]
      exact dotProduct_self_single_one l)
  let F : (Fin (N + 2) → ℝ) → ℝ :=
    fun θ => if |v ⬝ᵥ θ| ≤ η then (1 : ℝ) else 0
  have hFmeas : Measurable F := by
    dsimp [F]
    apply Measurable.ite
    · exact measurableSet_le
        (measurable_abs.comp (by
          simpa [dotProduct_comm] using measurable_dotProduct_right v))
        measurable_const
    · exact measurable_const
    · exact measurable_const
  have hrot :
      (∫ θ : Fin (N + 2) → ℝ, F (Q *ᵥ θ) ∂(sphereLaw (N + 2))) =
        ∫ θ : Fin (N + 2) → ℝ, F θ ∂(sphereLaw (N + 2)) :=
    integral_comp_mulVec_sphereLaw hQ hFmeas
  have hpoint : ∀ θ : Fin (N + 2) → ℝ,
      F (Q *ᵥ θ) =
        (if |θ l| ≤ η then (1 : ℝ) else 0) := by
    intro θ
    dsimp [F, e]
    rw [← hQmap, dotProduct_mulVec_mulVec hQ]
    rw [single_dotProduct_one]
  have heq :
      ∫ θ : Fin (N + 2) → ℝ, F θ ∂(sphereLaw (N + 2)) =
        ∫ θ : Fin (N + 2) → ℝ,
          (if |θ l| ≤ η then (1 : ℝ) else 0)
            ∂(sphereLaw (N + 2)) := by
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with θ
    exact hpoint θ
  rw [show (∫ θ : Fin (N + 2) → ℝ,
      (if |v ⬝ᵥ θ| ≤ η then (1 : ℝ) else 0)
        ∂(sphereLaw (N + 2))) = ∫ θ, F θ ∂(sphereLaw (N + 2)) by rfl, heq]
  exact sphere_coordinate_slab_probability_bound (N := N + 1) (by omega) hη hηhalf

/-! Three scale inequalities used when the small-parameter hypothesis of the two-slab estimate
fails. They keep the affine factors needed by the one-slab estimate. -/
lemma scratch_affine_scale_left
    {ε a δ ρ : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hunit : ρ ^ 2 + δ ^ 2 = 1)
    (h : ε ^ 2 * (1 / a) ^ 2 ≥ 1 / 16) :
    a * δ ≤ 4 * ε := by
  have hδsq : δ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ρ]
  have hδle : δ ≤ 1 := by
    nlinarith [sq_nonneg (δ - 1)]
  have haSq : 0 < a ^ 2 := sq_pos_of_pos ha
  have hdiv : (1 / 16 : ℝ) ≤ ε ^ 2 / a ^ 2 := by
    calc
      (1 / 16 : ℝ) ≤ ε ^ 2 * (1 / a) ^ 2 := h
      _ = ε ^ 2 / a ^ 2 := by
        field_simp [ne_of_gt ha]
  have hmul : (1 / 16 : ℝ) * a ^ 2 ≤ ε ^ 2 :=
    (le_div_iff₀ haSq).mp hdiv
  by_contra hnot
  have hadle : a * δ ≤ a := by
    calc
      a * δ ≤ a * 1 := mul_le_mul_of_nonneg_left hδle (le_of_lt ha)
      _ = a := by ring
  have hprodgt : 4 * ε < a * δ := lt_of_not_ge hnot
  have hagt : 4 * ε < a := lt_of_lt_of_le hprodgt hadle
  have hprod : 0 < (a - 4 * ε) * (a + 4 * ε) := by
    apply mul_pos
    · nlinarith
    · nlinarith
  have hsqgt : (4 * ε) ^ 2 < a ^ 2 := by
    nlinarith [hprod]
  nlinarith [hmul, hsqgt]

lemma scratch_affine_scale_mixed
    {ε a δ ρ : ℝ} (hε : 0 < ε) (ha : 0 < a) (hδ : 0 < δ)
    (hρ : ρ ^ 2 ≤ 1)
    (h : 2 * ε ^ 2 * (ρ / (a * δ)) ^ 2 ≥ 1 / 16) :
    a * δ ≤ 8 * ε := by
  have had : 0 < a * δ := mul_pos ha hδ
  have hdSq : 0 < (a * δ) ^ 2 := sq_pos_of_pos had
  have hdiv : (1 / 16 : ℝ) ≤
      (2 * ε ^ 2 * ρ ^ 2) / (a * δ) ^ 2 := by
    calc
      (1 / 16 : ℝ) ≤ 2 * ε ^ 2 * (ρ / (a * δ)) ^ 2 := h
      _ = (2 * ε ^ 2 * ρ ^ 2) / (a * δ) ^ 2 := by
        field_simp [ne_of_gt had]
  have hmul : (1 / 16 : ℝ) * (a * δ) ^ 2 ≤ 2 * ε ^ 2 * ρ ^ 2 :=
    (le_div_iff₀ hdSq).mp hdiv
  have hupper : 2 * ε ^ 2 * ρ ^ 2 ≤ 2 * ε ^ 2 := by
    calc
      2 * ε ^ 2 * ρ ^ 2 ≤ 2 * ε ^ 2 * 1 := by
        exact mul_le_mul_of_nonneg_left hρ (by positivity)
      _ = 2 * ε ^ 2 := by ring
  by_contra hnot
  have hgt : 8 * ε < a * δ := lt_of_not_ge hnot
  have hprod : 0 < ((a * δ) - 8 * ε) * ((a * δ) + 8 * ε) := by
    apply mul_pos
    · nlinarith
    · nlinarith
  have hsqgt : (8 * ε) ^ 2 < (a * δ) ^ 2 := by
    nlinarith [hprod]
  nlinarith [hmul, hupper, hsqgt]

lemma scratch_affine_scale_right
    {ε b δ : ℝ} (hε : 0 < ε) (hb : 0 < b) (hδ : 0 < δ)
    (h : 2 * ε ^ 2 * (1 / (b * δ)) ^ 2 ≥ 1 / 16) :
    b * δ ≤ 8 * ε := by
  have hbd : 0 < b * δ := mul_pos hb hδ
  have hbdSq : 0 < (b * δ) ^ 2 := sq_pos_of_pos hbd
  have hdiv : (1 / 16 : ℝ) ≤ (2 * ε ^ 2) / (b * δ) ^ 2 := by
    calc
      (1 / 16 : ℝ) ≤ 2 * ε ^ 2 * (1 / (b * δ)) ^ 2 := h
      _ = (2 * ε ^ 2) / (b * δ) ^ 2 := by
        field_simp [ne_of_gt hbd]
  have hmul : (1 / 16 : ℝ) * (b * δ) ^ 2 ≤ 2 * ε ^ 2 :=
    (le_div_iff₀ hbdSq).mp hdiv
  by_contra hnot
  have hgt : 8 * ε < b * δ := lt_of_not_ge hnot
  have hprod : 0 < ((b * δ) - 8 * ε) * ((b * δ) + 8 * ε) := by
    apply mul_pos
    · nlinarith
    · nlinarith
  have hsqgt : (8 * ε) ^ 2 < (b * δ) ^ 2 := by
    nlinarith [hprod]
  nlinarith [hmul, hsqgt]

/-- A finite-`ε` bound for the affine two-slab event, valid for all parameters. In the small
regime it is the spherical tail estimate above. Otherwise one of the three scale inequalities
above holds, and the intersection is bounded by the other slab, using the normalized one-slab
estimate when its width is below `1/2`. -/
lemma scratch_sphere_affine_double_slab_tail_bound_global
    {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε a b δ ρ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < a → 0 < b → 0 < δ →
          ρ ^ 2 + δ ^ 2 = 1 →
          (1 / ε ^ 2) * ∫ θ : Fin (N + 2) → ℝ,
              (if |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
                  |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
                    δ * θ (Fin.last (N + 1)))| ≤ ε
                then (1 : ℝ) else 0) ∂(sphereLaw (N + 2)) ≤
            C / (a * b * δ) := by
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let R : ℝ :=
    ∫ y : Fin (N + 1) → ℝ, radialNorm y ∂(gaussianPi (N + 1))
  let L : ℝ := 4 * p0 * R
  let C : ℝ := 16 * p0 ^ 2 * (N : ℝ) + 16 + 8 * L
  have hp0 : 0 < p0 := by
    dsimp [p0]
    positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    exact integral_nonneg (fun y => Real.sqrt_nonneg _)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg (by norm_num) hp0.le) hR
  have hNreal : 0 < (N : ℝ) := by
    exact_mod_cast hN
  have hC : 0 < C := by
    dsimp [C]
    have hfirst : 0 < 16 * p0 ^ 2 * (N : ℝ) := by positivity
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro ε a b δ ρ hε hεhalf ha hb hδ hunit
  let l : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let m : Fin (N + 2) := Fin.last (N + 1)
  let v : Fin (N + 2) → ℝ := Gaussian.axisPair ρ δ l m
  let e : Fin (N + 2) → ℝ := Pi.single l (1 : ℝ)
  let E : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
      then (1 : ℝ) else 0
  let E1 : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |θ l| ≤ ε / a then (1 : ℝ) else 0
  let E2 : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |v ⬝ᵥ θ| ≤ ε / b then (1 : ℝ) else 0
  have hC8L : 8 * L ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg p0, hL, hNreal.le]
  have hC16 : (16 : ℝ) ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg p0, hL, hNreal.le]
  have hden : 0 < a * b * δ := mul_pos (mul_pos ha hb) hδ
  have hlm : l ≠ m := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [l, m] at hv
    omega
  have hρsq : ρ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg δ]
  have hv : v ⬝ᵥ v = 1 := by
    dsimp [v]
    simp only [Gaussian.axisPair, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, Gaussian.dotProduct_self_single_one]
    have hcross : (Pi.single l (1 : ℝ)) ⬝ᵥ (Pi.single m (1 : ℝ)) = 0 := by
      rw [Gaussian.single_dotProduct_one]
      simp [hlm]
    have hcross' : (Pi.single m (1 : ℝ)) ⬝ᵥ (Pi.single l (1 : ℝ)) = 0 := by
      rw [Gaussian.single_dotProduct_one]
      simp [hlm.symm]
    rw [hcross, hcross']
    nlinarith
  have hdot : ∀ θ, v ⬝ᵥ θ = ρ * θ l + δ * θ m := by
    intro θ
    dsimp [v]
    rw [Gaussian.axisPair]
    simp only [add_dotProduct, smul_dotProduct, Gaussian.single_dotProduct_one,
      smul_eq_mul]
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact Gaussian.dotProduct_self_single_one l
  have hEmeas : Measurable E := by
    dsimp [E]
    apply Measurable.ite
    · exact (measurableSet_le
        (measurable_abs.comp
          (measurable_const.mul (measurable_pi_apply l)))
        measurable_const).inter
        (measurableSet_le
          (measurable_abs.comp
            (measurable_const.mul
              ((measurable_const.mul (measurable_pi_apply l)).add
                (measurable_const.mul (measurable_pi_apply m)))))
          measurable_const)
    · exact measurable_const
    · exact measurable_const
  have hE1meas : Measurable E1 := by
    dsimp [E1]
    exact Measurable.ite
      (measurableSet_le (measurable_abs.comp (measurable_pi_apply l))
        measurable_const)
      measurable_const measurable_const
  have hdotmeas : Measurable (fun θ : Fin (N + 2) → ℝ => v ⬝ᵥ θ) := by
    simpa [dotProduct_comm] using measurable_dotProduct_right v
  have hE2meas : Measurable E2 := by
    dsimp [E2]
    exact Measurable.ite
      (measurableSet_le (measurable_abs.comp hdotmeas) measurable_const)
      measurable_const measurable_const
  have hinter : ∀ (F : (Fin (N + 2) → ℝ) → ℝ), Measurable F →
      (∀ θ, F θ = 0 ∨ F θ = 1) →
      Integrable F (sphereLaw (N + 2)) := by
    intro F hFmeas hF01
    refine (integrable_const (1 : ℝ)).mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [] with θ
    rcases hF01 θ with hzero | hone
    · rw [hzero, norm_zero]
      norm_num
    · rw [hone, norm_one]
  have hEint : Integrable E (sphereLaw (N + 2)) :=
    hinter E hEmeas (by
      intro θ
      dsimp [E]
      split_ifs <;> simp)
  have hE1int : Integrable E1 (sphereLaw (N + 2)) :=
    hinter E1 hE1meas (by
      intro θ
      dsimp [E1]
      split_ifs <;> simp)
  have hE2int : Integrable E2 (sphereLaw (N + 2)) :=
    hinter E2 hE2meas (by
      intro θ
      dsimp [E2]
      split_ifs <;> simp)
  have hEone : ∀ θ, E θ ≤ 1 := by
    intro θ
    dsimp [E]
    split_ifs <;> norm_num
  have hEprob : (∫ θ, E θ ∂(sphereLaw (N + 2))) ≤ 1 := by
    calc
      (∫ θ, E θ ∂(sphereLaw (N + 2))) ≤
          ∫ _θ : Fin (N + 2) → ℝ, (1 : ℝ)
            ∂(sphereLaw (N + 2)) :=
        integral_mono_ae hEint (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall hEone)
      _ = 1 := by
        rw [integral_const, MeasureTheory.measureReal_def,
          MeasureTheory.IsProbabilityMeasure.measure_univ]
        norm_num
  have hE_E1 : ∀ θ, E θ ≤ E1 θ := by
    intro θ
    simp only [E, E1]
    by_cases hcond :
        |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
    · have hfirst : |θ l| ≤ ε / a := by
        apply (le_div_iff₀ ha).2
        simpa [abs_mul, abs_of_pos ha, mul_comm] using hcond.1
      rw [ite_eq_left hcond, ite_eq_left hfirst]
    · rw [ite_eq_right hcond]
      split_ifs <;> norm_num
  have hE_E2 : ∀ θ, E θ ≤ E2 θ := by
    intro θ
    simp only [E, E2]
    by_cases hcond :
        |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
    · have hsecond : |v ⬝ᵥ θ| ≤ ε / b := by
        rw [hdot θ]
        apply (le_div_iff₀ hb).2
        simpa [abs_mul, abs_of_pos hb, mul_comm] using hcond.2
      rw [ite_eq_left hcond, ite_eq_left hsecond]
    · rw [ite_eq_right hcond]
      split_ifs <;> norm_num
  have hE_E1_int :
      (∫ θ, E θ ∂(sphereLaw (N + 2))) ≤
        ∫ θ, E1 θ ∂(sphereLaw (N + 2)) :=
    integral_mono_ae hEint hE1int
      (Filter.Eventually.of_forall hE_E1)
  have hE_E2_int :
      (∫ θ, E θ ∂(sphereLaw (N + 2))) ≤
        ∫ θ, E2 θ ∂(sphereLaw (N + 2)) :=
    integral_mono_ae hEint hE2int
      (Filter.Eventually.of_forall hE_E2)
  have hsecond_scaled_of : ε / b < 1 / 2 →
      (1 / ε ^ 2) * ∫ θ, E2 θ ∂(sphereLaw (N + 2)) ≤
        L / (ε * b) := by
    intro hη
    have hηpos : 0 < ε / b := div_pos hε hb
    have hsecond := scratch_unit_normal_slab_probability
      (N := N) (v := v) hN hv hηpos hη
    have hsecond' :
        (1 / (ε / b)) * ∫ θ, E2 θ ∂(sphereLaw (N + 2)) ≤ L := by
      simpa [E2, L, p0, R] using hsecond
    calc
      (1 / ε ^ 2) * ∫ θ, E2 θ ∂(sphereLaw (N + 2)) =
          (1 / (ε * b)) *
            ((1 / (ε / b)) * ∫ θ, E2 θ ∂(sphereLaw (N + 2))) := by
        field_simp [ne_of_gt hε, ne_of_gt hb]
      _ ≤ (1 / (ε * b)) * L :=
        mul_le_mul_of_nonneg_left hsecond' (by positivity)
      _ = L / (ε * b) := by ring
  have hfirst_scaled_of : ε / a < 1 / 2 →
      (1 / ε ^ 2) * ∫ θ, E1 θ ∂(sphereLaw (N + 2)) ≤
        L / (ε * a) := by
    intro hη
    have hηpos : 0 < ε / a := div_pos hε ha
    have hfirst := scratch_unit_normal_slab_probability
      (N := N) (v := e) hN he hηpos hη
    have hfirst' :
        (1 / (ε / a)) * ∫ θ, E1 θ ∂(sphereLaw (N + 2)) ≤ L := by
      simpa [E1, e, L, p0, R] using hfirst
    calc
      (1 / ε ^ 2) * ∫ θ, E1 θ ∂(sphereLaw (N + 2)) =
          (1 / (ε * a)) *
            ((1 / (ε / a)) * ∫ θ, E1 θ ∂(sphereLaw (N + 2))) := by
        field_simp [ne_of_gt hε, ne_of_gt ha]
      _ ≤ (1 / (ε * a)) * L :=
        mul_le_mul_of_nonneg_left hfirst' (by positivity)
      _ = L / (ε * a) := by ring
  have hbound_second :
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 8 → a * δ ≤ q * ε →
        L / (ε * b) ≤ C / (a * b * δ) := by
    intro q hq0 hq8 hscale
    have hqL : q * L ≤ 8 * L := by
      exact mul_le_mul_of_nonneg_right hq8 hL
    have hqLC : q * L ≤ C := le_trans hqL hC8L
    apply (div_le_div_iff₀ (mul_pos hε hb) hden).2
    calc
      L * (a * b * δ) = (L * (a * δ)) * b := by ring
      _ ≤ (L * (q * ε)) * b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscale hL) (le_of_lt hb)
      _ = (q * L) * (ε * b) := by ring
      _ ≤ C * (ε * b) :=
        mul_le_mul_of_nonneg_right hqLC (le_of_lt (mul_pos hε hb))
  have hbound_first :
      ∀ {q : ℝ}, 0 ≤ q → q ≤ 8 → b * δ ≤ q * ε →
        L / (ε * a) ≤ C / (a * b * δ) := by
    intro q hq0 hq8 hscale
    have hqL : q * L ≤ 8 * L := by
      exact mul_le_mul_of_nonneg_right hq8 hL
    have hqLC : q * L ≤ C := le_trans hqL hC8L
    apply (div_le_div_iff₀ (mul_pos hε ha) hden).2
    calc
      L * (a * b * δ) = (L * (b * δ)) * a := by ring
      _ ≤ (L * (q * ε)) * a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscale hL) (le_of_lt ha)
      _ = (q * L) * (ε * a) := by ring
      _ ≤ C * (ε * a) :=
        mul_le_mul_of_nonneg_right hqLC (le_of_lt (mul_pos hε ha))
  have hbound_trivial :
      ∀ hprod : a * b * δ ≤ 16 * ε ^ 2,
        (1 / ε ^ 2 : ℝ) ≤ C / (a * b * δ) := by
    intro hprod
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hbase : (1 / ε ^ 2 : ℝ) ≤ 16 / (a * b * δ) := by
      apply (div_le_div_iff₀ hεsq hden).2
      simpa using hprod
    exact le_trans hbase
      (div_le_div_of_nonneg_right hC16 (le_of_lt hden))
  have hresult :
      (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
        C / (a * b * δ) := by
    by_cases hsmall : ε ^ 2 *
        ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
          2 * (1 / (b * δ)) ^ 2) < 1 / 4
    · have hs := scratch_sphere_canonical_double_slab_tail_bound
        hN hε ha hb hδ hsmall
      have hs' :
          (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
            (16 * p0 ^ 2 / (a * b * δ)) * (N : ℝ) := by
        simpa [E, l, m, p0] using hs
      have hcoeff :
          (16 * p0 ^ 2 * (N : ℝ)) / (a * b * δ) ≤ C / (a * b * δ) := by
        apply div_le_div_of_nonneg_right
        · dsimp [C]
          nlinarith [hL]
        · exact le_of_lt hden
      calc
        (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
            (16 * p0 ^ 2 / (a * b * δ)) * (N : ℝ) := hs'
        _ = (16 * p0 ^ 2 * (N : ℝ)) / (a * b * δ) := by ring
        _ ≤ C / (a * b * δ) := hcoeff
    · have hlarge : 1 / 4 ≤
          ε ^ 2 * ((1 / a) ^ 2 + 2 * (ρ / (a * δ)) ^ 2 +
            2 * (1 / (b * δ)) ^ 2) := le_of_not_gt hsmall
      by_cases h0 :
          ε ^ 2 * (1 / a) ^ 2 ≥ 1 / 16
      · have hscale := scratch_affine_scale_left hε ha hunit h0
        by_cases hη : ε / b < 1 / 2
        · calc
            (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
                (1 / ε ^ 2) * ∫ θ, E2 θ ∂(sphereLaw (N + 2)) :=
              mul_le_mul_of_nonneg_left hE_E2_int (by positivity)
            _ ≤ L / (ε * b) := hsecond_scaled_of hη
            _ ≤ C / (a * b * δ) :=
              hbound_second (q := 4) (by norm_num) (by norm_num) hscale
        · have hηge : 1 / 2 ≤ ε / b := le_of_not_gt hη
          have hbsmall : b ≤ 2 * ε := by
            have hmul : (1 / 2 : ℝ) * b ≤ ε := (le_div_iff₀ hb).mp hηge
            nlinarith
          have hprod : a * b * δ ≤ 8 * ε ^ 2 := by
            calc
              a * b * δ = (a * δ) * b := by ring
              _ ≤ (4 * ε) * b :=
                mul_le_mul_of_nonneg_right hscale (le_of_lt hb)
              _ ≤ (4 * ε) * (2 * ε) :=
                mul_le_mul_of_nonneg_left hbsmall (by positivity)
              _ = 8 * ε ^ 2 := by ring
          calc
            (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
                (1 / ε ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hEprob (by positivity)
            _ ≤ C / (a * b * δ) := by
              simpa using hbound_trivial (by linarith)
      · have h0lt : ε ^ 2 * (1 / a) ^ 2 < 1 / 16 := lt_of_not_ge h0
        by_cases h1 :
            2 * ε ^ 2 * (ρ / (a * δ)) ^ 2 ≥ 1 / 16
        · have hscale := scratch_affine_scale_mixed
            hε ha hδ hρsq h1
          by_cases hη : ε / b < 1 / 2
          · calc
              (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
                  (1 / ε ^ 2) * ∫ θ, E2 θ ∂(sphereLaw (N + 2)) :=
                mul_le_mul_of_nonneg_left hE_E2_int (by positivity)
              _ ≤ L / (ε * b) := hsecond_scaled_of hη
              _ ≤ C / (a * b * δ) :=
                hbound_second (q := 8) (by norm_num) (by norm_num) hscale
          · have hηge : 1 / 2 ≤ ε / b := le_of_not_gt hη
            have hbsmall : b ≤ 2 * ε := by
              have hmul : (1 / 2 : ℝ) * b ≤ ε := (le_div_iff₀ hb).mp hηge
              nlinarith
            have hprod : a * b * δ ≤ 16 * ε ^ 2 := by
              calc
                a * b * δ = (a * δ) * b := by ring
                _ ≤ (8 * ε) * b :=
                  mul_le_mul_of_nonneg_right hscale (le_of_lt hb)
                _ ≤ (8 * ε) * (2 * ε) :=
                  mul_le_mul_of_nonneg_left hbsmall (by positivity)
                _ = 16 * ε ^ 2 := by ring
            calc
              (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
                  (1 / ε ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hEprob (by positivity)
              _ ≤ C / (a * b * δ) := by
                simpa using hbound_trivial hprod
        · have h1lt : 2 * ε ^ 2 * (ρ / (a * δ)) ^ 2 < 1 / 16 :=
            lt_of_not_ge h1
          have h2 : 2 * ε ^ 2 * (1 / (b * δ)) ^ 2 ≥ 1 / 16 := by
            by_contra h2not
            have h2lt : 2 * ε ^ 2 * (1 / (b * δ)) ^ 2 < 1 / 16 :=
              lt_of_not_ge h2not
            nlinarith
          have hscale := scratch_affine_scale_right hε hb hδ h2
          by_cases hη : ε / a < 1 / 2
          · calc
              (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
                  (1 / ε ^ 2) * ∫ θ, E1 θ ∂(sphereLaw (N + 2)) :=
                mul_le_mul_of_nonneg_left hE_E1_int (by positivity)
              _ ≤ L / (ε * a) := hfirst_scaled_of hη
              _ ≤ C / (a * b * δ) :=
                hbound_first (q := 8) (by norm_num) (by norm_num) hscale
          · have hηge : 1 / 2 ≤ ε / a := le_of_not_gt hη
            have hasmall : a ≤ 2 * ε := by
              have hmul : (1 / 2 : ℝ) * a ≤ ε := (le_div_iff₀ ha).mp hηge
              nlinarith
            have hprod : a * b * δ ≤ 16 * ε ^ 2 := by
              calc
                a * b * δ = (b * δ) * a := by ring
                _ ≤ (8 * ε) * a :=
                  mul_le_mul_of_nonneg_right hscale (le_of_lt ha)
                _ ≤ (8 * ε) * (2 * ε) :=
                  mul_le_mul_of_nonneg_left hasmall (by positivity)
                _ = 16 * ε ^ 2 := by ring
            calc
              (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
                  (1 / ε ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hEprob (by positivity)
              _ ≤ C / (a * b * δ) := by
                simpa using hbound_trivial hprod
  simpa [E, l, m] using hresult

/-- The global two-slab estimate with a bounded angular kernel. This is the source-level majorant
for the nondegenerate part of the projected-Hermite form. -/
lemma scratch_sphere_canonical_weighted_double_slab_tail_bound_global
    {N : ℕ} (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ε a b δ ρ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < a → 0 < b → 0 < δ →
          ρ ^ 2 + δ ^ 2 = 1 →
          ∀ {G : (Fin (N + 2) → ℝ) → ℝ}, Measurable G →
            ∀ {C : ℝ}, 0 ≤ C →
              (∀ᵐ θ ∂(sphereLaw (N + 2)), ‖G θ‖ ≤ C) →
              ‖(1 / ε ^ 2) * ∫ θ : Fin (N + 2) → ℝ,
                (if
                  |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
                  |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
                    δ * θ (Fin.last (N + 1)))| ≤ ε
                 then G θ else 0) ∂(sphereLaw (N + 2))‖ ≤
                C * (K / (a * b * δ)) := by
  obtain ⟨K, hK, hmass⟩ :=
    scratch_sphere_affine_double_slab_tail_bound_global
      hN
  refine ⟨K, hK, ?_⟩
  intro ε a b δ ρ hε hεhalf ha hb hδ hunit G hG C hC hGbound
  have hmass' := hmass hε hεhalf ha hb hδ hunit
  let l : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let m : Fin (N + 2) := Fin.last (N + 1)
  let E : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
      then (1 : ℝ) else 0
  let F : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
      then G θ else 0
  have hEmeas : Measurable E := by
    dsimp [E]
    apply Measurable.ite
    · exact (measurableSet_le
        (measurable_abs.comp
          (measurable_const.mul (measurable_pi_apply l)))
        measurable_const).inter
        (measurableSet_le
          (measurable_abs.comp
            (measurable_const.mul
              ((measurable_const.mul (measurable_pi_apply l)).add
                (measurable_const.mul (measurable_pi_apply m)))))
          measurable_const)
    · exact measurable_const
    · exact measurable_const
  have hEint : Integrable E (sphereLaw (N + 2)) := by
    refine (integrable_const (1 : ℝ)).mono' hEmeas.aestronglyMeasurable ?_
    filter_upwards [] with θ
    dsimp [E]
    split_ifs <;> norm_num
  have hFmeas : Measurable F := by
    have hset : MeasurableSet {θ : Fin (N + 2) → ℝ |
        |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε} := by
      exact (measurableSet_le
        (measurable_abs.comp
          (measurable_const.mul (measurable_pi_apply l)))
        measurable_const).inter
        (measurableSet_le
          (measurable_abs.comp
            (measurable_const.mul
              ((measurable_const.mul (measurable_pi_apply l)).add
                (measurable_const.mul (measurable_pi_apply m)))))
          measurable_const)
    exact Measurable.ite hset hG measurable_const
  have hFint : Integrable F (sphereLaw (N + 2)) := by
    have hmajor : Integrable (fun θ => C * E θ) (sphereLaw (N + 2)) :=
      hEint.const_mul C
    apply hmajor.mono' hFmeas.aestronglyMeasurable
    filter_upwards [hGbound] with θ hθ
    by_cases hcnd :
        |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
    · simp only [F, E, ite_eq_left hcnd, mul_one]
      exact hθ
    · simp only [F, E, ite_eq_right hcnd, norm_zero, mul_zero, le_refl]
  have hpoint : ∀ᵐ θ ∂(sphereLaw (N + 2)),
      ‖F θ‖ ≤ C * E θ := by
    filter_upwards [hGbound] with θ hθ
    by_cases hcnd :
        |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε
    · simp only [F, E, ite_eq_left hcnd, mul_one]
      exact hθ
    · simp only [F, E, ite_eq_right hcnd, norm_zero, mul_zero, le_refl]
  have hnorm :
      ‖∫ θ, F θ ∂(sphereLaw (N + 2))‖ ≤
        C * ∫ θ, E θ ∂(sphereLaw (N + 2)) := by
    have hmajor : Integrable (fun θ => C * E θ) (sphereLaw (N + 2)) :=
      hEint.const_mul C
    have h := norm_integral_le_of_norm_le hmajor hpoint
    simpa only [integral_const_mul] using h
  have hmass' :
      (1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
        K / (a * b * δ) := by
    simpa [E, l, m] using hmass'
  have heps : 0 ≤ (1 / ε ^ 2 : ℝ) := by positivity
  calc
    ‖(1 / ε ^ 2) * ∫ θ, F θ ∂(sphereLaw (N + 2))‖ =
        (1 / ε ^ 2) * ‖∫ θ, F θ ∂(sphereLaw (N + 2))‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg heps]
    _ ≤ (1 / ε ^ 2) *
        (C * ∫ θ, E θ ∂(sphereLaw (N + 2))) :=
      mul_le_mul_of_nonneg_left hnorm heps
    _ = C * ((1 / ε ^ 2) * ∫ θ, E θ ∂(sphereLaw (N + 2))) := by ring
    _ ≤ C * (K / (a * b * δ)) :=
      mul_le_mul_of_nonneg_left hmass' hC


/-- The global one-slab estimate with a bounded angular weight. The normalized coordinate estimate
is used when the slab width is small; otherwise the trivial probability bound suffices. -/
lemma scratch_sphere_canonical_weighted_one_slab_tail_bound_global
    {N : ℕ} (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ε a : ℝ}, 0 < ε → 0 < a →
        ∀ {G : (Fin (N + 2) → ℝ) → ℝ}, Measurable G →
          ∀ {C : ℝ}, 0 ≤ C →
            (∀ᵐ θ ∂(sphereLaw (N + 2)), ‖G θ‖ ≤ C) →
            ‖(1 / ε) * ∫ θ : Fin (N + 2) → ℝ,
              (if |a * θ (Fin.castSucc (Fin.last N))| ≤ ε then G θ else 0)
                ∂(sphereLaw (N + 2))‖ ≤ C * (K / a) := by
  let l : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let e : Fin (N + 2) → ℝ := Pi.single l (1 : ℝ)
  let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let R : ℝ :=
    ∫ y : Fin (N + 1) → ℝ, radialNorm y ∂(gaussianPi (N + 1))
  let L : ℝ := 4 * p0 * R
  let K : ℝ := L + 2
  have hp0 : 0 < p0 := by
    dsimp [p0]
    positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    exact integral_nonneg (fun y => Real.sqrt_nonneg _)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg (by norm_num) hp0.le) hR
  have hK : 0 < K := by
    dsimp [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro ε a hε ha G hG C hC hGbound
  let E : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε then (1 : ℝ) else 0
  let E1 : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |θ l| ≤ ε / a then (1 : ℝ) else 0
  let F : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε then G θ else 0
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact Gaussian.dotProduct_self_single_one l
  have hEmeas : Measurable E := by
    dsimp [E]
    apply Measurable.ite
    · exact measurableSet_le
        (measurable_abs.comp
          (measurable_const.mul (measurable_pi_apply l))) measurable_const
    · exact measurable_const
    · exact measurable_const
  have hEint : Integrable E (sphereLaw (N + 2)) := by
    refine (integrable_const (1 : ℝ)).mono' hEmeas.aestronglyMeasurable ?_
    filter_upwards [] with θ
    dsimp [E]
    split_ifs <;> norm_num
  have hEone : ∀ θ, E θ ≤ 1 := by
    intro θ
    dsimp [E]
    split_ifs <;> norm_num
  have hEprob : (∫ θ, E θ ∂(sphereLaw (N + 2))) ≤ 1 := by
    calc
      (∫ θ, E θ ∂(sphereLaw (N + 2))) ≤
          ∫ _θ : Fin (N + 2) → ℝ, (1 : ℝ)
            ∂(sphereLaw (N + 2)) :=
        integral_mono_ae hEint (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall hEone)
      _ = 1 := by
        rw [integral_const, MeasureTheory.measureReal_def,
          MeasureTheory.IsProbabilityMeasure.measure_univ]
        norm_num
  have hEeq : E = E1 := by
    funext θ
    have hiff : |a * θ l| ≤ ε ↔ |θ l| ≤ ε / a := by
      rw [abs_mul, abs_of_pos ha]
      constructor
      · intro h
        apply (le_div_iff₀ ha).2
        simpa [mul_comm] using h
      · intro h
        have h' := (le_div_iff₀ ha).1 h
        simpa [mul_comm] using h'
    dsimp [E, E1]
    by_cases hθ : |a * θ l| ≤ ε
    · rw [ite_eq_left hθ, ite_eq_left (hiff.mp hθ)]
    · rw [ite_eq_right hθ, ite_eq_right (fun h => hθ (hiff.mpr h))]
  have hmass :
      (1 / ε) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤ K / a := by
    by_cases hsmall : ε / a < 1 / 2
    · have hηpos : 0 < ε / a := div_pos hε ha
      have hsmall' := scratch_unit_normal_slab_probability
        (N := N) (v := e) hN he hηpos hsmall
      have hsmall'' :
          (1 / (ε / a)) * ∫ θ, E1 θ ∂(sphereLaw (N + 2)) ≤ L := by
        simpa [E1, e, L, p0, R] using hsmall'
      calc
        (1 / ε) * ∫ θ, E θ ∂(sphereLaw (N + 2)) =
            (1 / a) *
              ((1 / (ε / a)) * ∫ θ, E1 θ ∂(sphereLaw (N + 2))) := by
          rw [hEeq]
          field_simp [ne_of_gt hε, ne_of_gt ha]
        _ ≤ (1 / a) * L :=
          mul_le_mul_of_nonneg_left hsmall'' (by positivity)
        _ = L / a := by ring
        _ ≤ K / a := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ha)
          dsimp [K]
          linarith
    · have hlarge : 1 / 2 ≤ ε / a := le_of_not_gt hsmall
      have haeps : a ≤ 2 * ε := by
        have hmul : (1 / 2 : ℝ) * a ≤ ε := (le_div_iff₀ ha).mp hlarge
        linarith
      have hinv : (1 / ε : ℝ) ≤ 2 / a := by
        apply (div_le_div_iff₀ hε ha).2
        nlinarith
      calc
        (1 / ε) * ∫ θ, E θ ∂(sphereLaw (N + 2)) ≤
            (1 / ε) * 1 :=
          mul_le_mul_of_nonneg_left hEprob (by positivity)
        _ ≤ (2 / a) * 1 :=
          mul_le_mul_of_nonneg_right hinv (by norm_num)
        _ = 2 / a := by ring
        _ ≤ K / a := by
          apply div_le_div_of_nonneg_right _ (le_of_lt ha)
          dsimp [K]
          linarith
  have hFmeas : Measurable F := by
    have hset : MeasurableSet {θ : Fin (N + 2) → ℝ | |a * θ l| ≤ ε} := by
      exact measurableSet_le
        (measurable_abs.comp
          (measurable_const.mul (measurable_pi_apply l))) measurable_const
    exact Measurable.ite hset hG measurable_const
  have hFint : Integrable F (sphereLaw (N + 2)) := by
    refine (integrable_const C).mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [hGbound] with θ hθ
    by_cases hcond : |a * θ l| ≤ ε
    · rw [show F θ = G θ by simp only [F, ite_eq_left hcond]]
      exact hθ
    · rw [show F θ = 0 by simp only [F, ite_eq_right hcond], norm_zero]
      exact hC
  have hpoint : ∀ᵐ θ ∂(sphereLaw (N + 2)),
      ‖F θ‖ ≤ C * E θ := by
    filter_upwards [hGbound] with θ hθ
    by_cases hcond : |a * θ l| ≤ ε
    · simp only [F, E, ite_eq_left hcond, mul_one]
      exact hθ
    · simp only [F, E, ite_eq_right hcond, norm_zero, mul_zero, le_refl]
  have hnorm :
      ‖∫ θ, F θ ∂(sphereLaw (N + 2))‖ ≤
        C * ∫ θ, E θ ∂(sphereLaw (N + 2)) := by
    have hmajor : Integrable (fun θ => C * E θ) (sphereLaw (N + 2)) :=
      hEint.const_mul C
    have h := norm_integral_le_of_norm_le hmajor hpoint
    simpa only [integral_const_mul] using h
  have heps : 0 ≤ (1 / ε : ℝ) := by positivity
  calc
    ‖(1 / ε) * ∫ θ, F θ ∂(sphereLaw (N + 2))‖ =
        (1 / ε) * ‖∫ θ, F θ ∂(sphereLaw (N + 2))‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg heps]
    _ ≤ (1 / ε) *
        (C * ∫ θ, E θ ∂(sphereLaw (N + 2))) :=
      mul_le_mul_of_nonneg_left hnorm heps
    _ = C * ((1 / ε) * ∫ θ, E θ ∂(sphereLaw (N + 2))) := by ring
    _ ≤ C * (K / a) := mul_le_mul_of_nonneg_left hmass hC

/-- A bound on the signed finite-`ε` source kernel for a nonparallel canonical source pair. The
three terms are combined first and then estimated by the angular bounds. The `1/δ` term is
integrable for `n ≥ 3`; the two-dimensional case is handled separately. -/
lemma scratch_sphere_canonical_signed_quadratic_bound
    {N : ℕ} (hN : 0 < N) :
    ∃ K₂ K₁ : ℝ, 0 < K₂ ∧ 0 < K₁ ∧
      ∀ {ε a b δ ρ : ℝ},
        0 < ε → ε < 1 / 2 → 0 < a → 0 < b → 0 < δ →
          ρ ^ 2 + δ ^ 2 = 1 →
          ∀ {G : (Fin (N + 2) → ℝ) → ℝ}, Measurable G →
            ∀ {C : ℝ}, 0 ≤ C →
              (∀ᵐ θ ∂(sphereLaw (N + 2)), ‖G θ‖ ≤ C) →
              ‖(Real.pi / (2 * ε ^ 2)) *
                  ∫ θ : Fin (N + 2) → ℝ,
                    (if
                      |a * θ (Fin.castSucc (Fin.last N))| ≤ ε ∧
                      |b * (ρ * θ (Fin.castSucc (Fin.last N)) +
                        δ * θ (Fin.last (N + 1)))| ≤ ε
                     then G θ else 0) ∂(sphereLaw (N + 2)) -
                (Real.sqrt (2 * Real.pi) / ε) *
                  ∫ θ : Fin (N + 2) → ℝ,
                    (if |a * θ (Fin.castSucc (Fin.last N))| ≤ ε then G θ else 0)
                      ∂(sphereLaw (N + 2)) +
                ∫ θ : Fin (N + 2) → ℝ, G θ ∂(sphereLaw (N + 2))‖ ≤
                C * (Real.pi / 2 * (K₂ / (a * b * δ)) +
                  Real.sqrt (2 * Real.pi) * (K₁ / a) + 1) := by
  obtain ⟨K₂, hK₂, hdouble_all⟩ :=
    scratch_sphere_canonical_weighted_double_slab_tail_bound_global hN
  obtain ⟨K₁, hK₁, hone_all⟩ :=
    scratch_sphere_canonical_weighted_one_slab_tail_bound_global hN
  refine ⟨K₂, K₁, hK₂, hK₁, ?_⟩
  intro ε a b δ ρ hε hεhalf ha hb hδ hunit G hG C hC hGbound
  have hdouble := hdouble_all hε hεhalf ha hb hδ hunit hG hC hGbound
  have hone := hone_all hε ha hG hC hGbound
  let l : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let m : Fin (N + 2) := Fin.last (N + 1)
  let F₂ : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε ∧ |b * (ρ * θ l + δ * θ m)| ≤ ε then G θ else 0
  let F₁ : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |a * θ l| ≤ ε then G θ else 0
  let A₂ : ℝ := (Real.pi / (2 * ε ^ 2)) *
    ∫ θ, F₂ θ ∂(sphereLaw (N + 2))
  let A₁ : ℝ := (Real.sqrt (2 * Real.pi) / ε) *
    ∫ θ, F₁ θ ∂(sphereLaw (N + 2))
  let A₀ : ℝ := ∫ θ, G θ ∂(sphereLaw (N + 2))
  have hdouble' :
      ‖(1 / ε ^ 2) * ∫ θ, F₂ θ ∂(sphereLaw (N + 2))‖ ≤
        C * (K₂ / (a * b * δ)) := by
    simpa [F₂, l, m] using hdouble
  have hone' :
      ‖(1 / ε) * ∫ θ, F₁ θ ∂(sphereLaw (N + 2))‖ ≤ C * (K₁ / a) := by
    simpa [F₁, l] using hone
  have hGint : Integrable G (sphereLaw (N + 2)) := by
    refine (integrable_const C).mono' hG.aestronglyMeasurable ?_
    exact hGbound
  have hzero : ‖A₀‖ ≤ C := by
    have h := norm_integral_le_of_norm_le (integrable_const C) hGbound
    simpa [A₀, integral_const, MeasureTheory.measureReal_def,
      MeasureTheory.IsProbabilityMeasure.measure_univ, Real.norm_of_nonneg hC] using h
  have htwo : ‖A₂‖ ≤ C * (Real.pi / 2 * (K₂ / (a * b * δ))) := by
    have hscale : A₂ = (Real.pi / 2) *
        ((1 / ε ^ 2) * ∫ θ, F₂ θ ∂(sphereLaw (N + 2))) := by
      dsimp [A₂]
      field_simp [ne_of_gt hε]
    rw [hscale, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc
      (Real.pi / 2) *
          ‖(1 / ε ^ 2) * ∫ θ, F₂ θ ∂(sphereLaw (N + 2))‖ ≤
          (Real.pi / 2) * (C * (K₂ / (a * b * δ))) :=
        mul_le_mul_of_nonneg_left hdouble' (by positivity)
      _ = C * (Real.pi / 2 * (K₂ / (a * b * δ))) := by ring
  have hone'' : ‖A₁‖ ≤ C * (Real.sqrt (2 * Real.pi) * (K₁ / a)) := by
    have hscale : A₁ = Real.sqrt (2 * Real.pi) *
        ((1 / ε) * ∫ θ, F₁ θ ∂(sphereLaw (N + 2))) := by
      dsimp [A₁]
      field_simp [ne_of_gt hε]
    rw [hscale, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc
      Real.sqrt (2 * Real.pi) *
          ‖(1 / ε) * ∫ θ, F₁ θ ∂(sphereLaw (N + 2))‖ ≤
          Real.sqrt (2 * Real.pi) * (C * (K₁ / a)) :=
        mul_le_mul_of_nonneg_left hone' (by positivity)
      _ = C * (Real.sqrt (2 * Real.pi) * (K₁ / a)) := by ring
  have hsum : ‖A₂ - A₁ + A₀‖ ≤ ‖A₂‖ + ‖A₁‖ + ‖A₀‖ := by
    calc
      ‖A₂ - A₁ + A₀‖ ≤ ‖A₂ - A₁‖ + ‖A₀‖ := norm_add_le _ _
      _ ≤ (‖A₂‖ + ‖A₁‖) + ‖A₀‖ := by
        gcongr
        exact norm_sub_le _ _
      _ = ‖A₂‖ + ‖A₁‖ + ‖A₀‖ := by ring
  calc
    ‖A₂ - A₁ + A₀‖ ≤ ‖A₂‖ + ‖A₁‖ + ‖A₀‖ := hsum
    _ ≤ C * (Real.pi / 2 * (K₂ / (a * b * δ))) +
        C * (Real.sqrt (2 * Real.pi) * (K₁ / a)) + C := by
      gcongr
    _ = C * (Real.pi / 2 * (K₂ / (a * b * δ)) +
        Real.sqrt (2 * Real.pi) * (K₁ / a) + 1) := by ring
    _ = C * (Real.pi / 2 * (K₂ / (a * b * δ)) +
        Real.sqrt (2 * Real.pi) * (K₁ / a) + 1) := rfl

/-- The canonical signed bound for an arbitrary nonzero, nonparallel source pair, by an
orthogonal change of variables. -/
lemma scratch_sphere_signed_quadratic_bound_of_noncollinear
    {N : ℕ} (hN : 0 < N) :
    ∃ K₂ K₁ : ℝ, 0 < K₂ ∧ 0 < K₁ ∧
      ∀ {x y : Fin (N + 2) → ℝ}, x ≠ 0 → y ≠ 0 →
        (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1 →
        ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
          ∀ {G : (Fin (N + 2) → ℝ) → ℝ}, Measurable G →
            ∀ {C : ℝ}, 0 ≤ C →
              (∀ᵐ θ ∂(sphereLaw (N + 2)), ‖G θ‖ ≤ C) →
      ‖(Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) +
        ∫ θ : Fin (N + 2) → ℝ, G θ ∂(sphereLaw (N + 2))‖ ≤
        C * (Real.pi / 2 *
            (K₂ / (radialNorm x * radialNorm y *
              Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) +
          Real.sqrt (2 * Real.pi) * (K₁ / radialNorm x) + 1) := by
  obtain ⟨K₂, K₁, hK₂, hK₁, hbound_all⟩ :=
    scratch_sphere_canonical_signed_quadratic_bound hN
  refine ⟨K₂, K₁, hK₂, hK₁, ?_⟩
  intro x y hx hy hxy ε hε hεhalf G hG C hC hGbound
  let l : Fin (N + 2) := Fin.castSucc (Fin.last N)
  let m : Fin (N + 2) := Fin.last (N + 1)
  let a : ℝ := radialNorm x
  let b : ℝ := radialNorm y
  let ρ : ℝ := normalizePi x ⬝ᵥ normalizePi y
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hlm : l ≠ m := by
    dsimp [l, m]
    exact Fin.castSucc_ne_last (Fin.last N)
  have hunitx : normalizePi x ⬝ᵥ normalizePi x = 1 :=
    dotProduct_self_normalizePi hx
  have hunity : normalizePi y ⬝ᵥ normalizePi y = 1 :=
    dotProduct_self_normalizePi hy
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hxy
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hunit : ρ ^ 2 + δ ^ 2 = 1 := by
    dsimp [δ]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hapos : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hbpos : 0 < b := by
    dsimp [b]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hy)
  obtain ⟨Q, hQ, hQl, hQy⟩ :=
    Gaussian.exists_orthogonal_mulVec_stdPair hunitx hunity hlm
  let GQ : (Fin (N + 2) → ℝ) → ℝ := fun φ => G (Q *ᵥ φ)
  have hGQ : Measurable GQ := by
    dsimp [GQ]
    exact hG.comp (measurable_mulVec Q)
  have hGboundQ : ∀ᵐ φ ∂(sphereLaw (N + 2)), ‖GQ φ‖ ≤ C := by
    have hmap : ∀ᵐ θ ∂Measure.map
        (fun φ : Fin (N + 2) → ℝ => Q *ᵥ φ) (sphereLaw (N + 2)),
        ‖G θ‖ ≤ C := by
      rw [sphereLaw_map_mulVec hQ]
      exact hGbound
    exact MeasureTheory.ae_of_ae_map (measurable_mulVec Q).aemeasurable hmap
  have hdecompx : a • normalizePi x = x := by
    funext i
    simp only [a, radialNorm, normalizePi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hdecompy : b • normalizePi y = y := by
    funext i
    simp only [b, radialNorm, normalizePi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
  have hdotx : ∀ φ : Fin (N + 2) → ℝ,
      x ⬝ᵥ (Q *ᵥ φ) = a * φ l := by
    intro φ
    calc
      x ⬝ᵥ (Q *ᵥ φ) = (a • normalizePi x) ⬝ᵥ (Q *ᵥ φ) := by rw [hdecompx]
      _ = a * (normalizePi x ⬝ᵥ (Q *ᵥ φ)) := by
        rw [smul_dotProduct]
        rfl
      _ = a * ((Q *ᵥ Pi.single l (1 : ℝ)) ⬝ᵥ (Q *ᵥ φ)) := by rw [hQl]
      _ = a * ((Pi.single l (1 : ℝ)) ⬝ᵥ φ) := by
        rw [Gaussian.dotProduct_mulVec_mulVec hQ]
      _ = a * φ l := by rw [Gaussian.single_dotProduct_one]
  have hdoty : ∀ φ : Fin (N + 2) → ℝ,
      y ⬝ᵥ (Q *ᵥ φ) = b * (ρ * φ l + δ * φ m) := by
    intro φ
    calc
      y ⬝ᵥ (Q *ᵥ φ) = (b • normalizePi y) ⬝ᵥ (Q *ᵥ φ) := by rw [hdecompy]
      _ = b * (normalizePi y ⬝ᵥ (Q *ᵥ φ)) := by
        rw [smul_dotProduct]
        rfl
      _ = b * ((Q *ᵥ Gaussian.stdPair ρ l m) ⬝ᵥ (Q *ᵥ φ)) := by rw [hQy]
      _ = b * (Gaussian.stdPair ρ l m ⬝ᵥ φ) := by
        rw [Gaussian.dotProduct_mulVec_mulVec hQ]
      _ = b * (ρ * φ l + δ * φ m) := by
        simp [Gaussian.stdPair, δ, smul_eq_mul]
  let F₂ : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0
  let F₁ : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    if |x ⬝ᵥ θ| ≤ ε then G θ else 0
  let D₂ : (Fin (N + 2) → ℝ) → ℝ := fun φ =>
    if |a * φ l| ≤ ε ∧ |b * (ρ * φ l + δ * φ m)| ≤ ε then GQ φ else 0
  let D₁ : (Fin (N + 2) → ℝ) → ℝ := fun φ =>
    if |a * φ l| ≤ ε then GQ φ else 0
  have hxm : Measurable (fun θ : Fin (N + 2) → ℝ => x ⬝ᵥ θ) := by
    simpa [dotProduct_comm] using measurable_dotProduct_right x
  have hym : Measurable (fun θ : Fin (N + 2) → ℝ => y ⬝ᵥ θ) := by
    simpa [dotProduct_comm] using measurable_dotProduct_right y
  have hF₂meas : Measurable F₂ := by
    dsimp [F₂]
    apply Measurable.ite
    · exact (measurableSet_le (measurable_abs.comp hxm) measurable_const).inter
        (measurableSet_le (measurable_abs.comp hym) measurable_const)
    · exact hG
    · exact measurable_const
  have hF₁meas : Measurable F₁ := by
    dsimp [F₁]
    apply Measurable.ite
    · exact measurableSet_le (measurable_abs.comp hxm) measurable_const
    · exact hG
    · exact measurable_const
  have hsource₂ :
      ∫ θ, F₂ θ ∂(sphereLaw (N + 2)) =
        ∫ φ, D₂ φ ∂(sphereLaw (N + 2)) := by
    have hrot := integral_comp_mulVec_sphereLaw hQ hF₂meas
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with φ
    dsimp [F₂, D₂, GQ]
    rw [hdotx φ, hdoty φ]
  have hsource₁ :
      ∫ θ, F₁ θ ∂(sphereLaw (N + 2)) =
        ∫ φ, D₁ φ ∂(sphereLaw (N + 2)) := by
    have hrot := integral_comp_mulVec_sphereLaw hQ hF₁meas
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with φ
    dsimp [F₁, D₁, GQ]
    rw [hdotx φ]
  have hsource₀ :
      ∫ θ, G θ ∂(sphereLaw (N + 2)) =
        ∫ φ, GQ φ ∂(sphereLaw (N + 2)) := by
    simpa [GQ] using
      (integral_comp_mulVec_sphereLaw hQ hG).symm
  have hbound :=
    hbound_all hε hεhalf hapos hbpos hδ hunit hGQ hC hGboundQ
  have hbound' :
      ‖(Real.pi / (2 * ε ^ 2)) *
          ∫ θ, F₂ θ ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ, F₁ θ ∂(sphereLaw (N + 2)) +
        ∫ θ, G θ ∂(sphereLaw (N + 2))‖ ≤
        C * (Real.pi / 2 * (K₂ / (a * b * δ)) +
          Real.sqrt (2 * Real.pi) * (K₁ / a) + 1) := by
    rw [hsource₂, hsource₁, hsource₀]
    simpa [D₂, D₁] using hbound
  simpa [F₂, F₁, l, m, a, b, ρ, δ] using hbound'

/-- The signed bound for the projected-Hermite kernel and a nonzero, nonparallel source pair; the
source dependence of the bound is through the radial tensor-growth envelope. -/
lemma scratch_projectedHermite_signed_source_bound_noncollinear
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1)
    {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
      ∑ I : Fin k → Fin (N + 2),
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
    ∃ C K₂ K₁ : ℝ, 0 < C ∧ 0 < K₂ ∧ 0 < K₁ ∧
      ‖(Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) +
        ∫ θ : Fin (N + 2) → ℝ, G θ ∂(sphereLaw (N + 2))‖ ≤
        C * (Real.pi / 2 *
            (K₂ / (radialNorm x * radialNorm y *
              Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) +
          Real.sqrt (2 * Real.pi) * (K₁ / radialNorm x) + 1) := by
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  change ∃ C K₂ K₁ : ℝ, 0 < C ∧ 0 < K₂ ∧ 0 < K₁ ∧
      ‖(Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) +
        ∫ θ : Fin (N + 2) → ℝ, G θ ∂(sphereLaw (N + 2))‖ ≤
        C * (Real.pi / 2 *
            (K₂ / (radialNorm x * radialNorm y *
              Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) +
          Real.sqrt (2 * Real.pi) * (K₁ / radialNorm x) + 1)
  have hG : Measurable G := by
    dsimp [G]
    exact measurable_projectedHermiteKernel_integrand x y
  obtain ⟨C₀, hC₀, hgrowth⟩ :=
    scratch_projectedHermite_kernel_radial_growth
      (n := N + 2) (k := k) (by omega)
  let C : ℝ := C₀ * (1 + radialNorm x) ^ k * (1 + radialNorm y) ^ k
  have hradx : 0 ≤ radialNorm x := by
    dsimp [radialNorm]
    positivity
  have hrady : 0 ≤ radialNorm y := by
    dsimp [radialNorm]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    apply mul_pos
    · apply mul_pos hC₀
      exact pow_pos (by linarith) _
    · exact pow_pos (by linarith) _
  have hGbound : ∀ᵐ θ ∂(sphereLaw (N + 2)), ‖G θ‖ ≤ C := by
    filter_upwards [ae_abs_le_one_sphereLaw (n := N + 2) (by omega)] with θ hθ
    exact hgrowth θ x y hθ
  obtain ⟨K₂, K₁, hK₂, hK₁, hbound_all⟩ :=
    scratch_sphere_signed_quadratic_bound_of_noncollinear hN
  have hbound := hbound_all hx hy hxy hε hεhalf hG hC.le hGbound
  refine ⟨C, K₂, K₁, hC, hK₂, hK₁, ?_⟩
  simpa [G, C] using hbound

/-- For `n ≥ 3`, the source majorant of the finite signed kernel is Gaussian-integrable. The
angular singularity and the inverse radial moment are separate factors. This is the
integrability input to dominated convergence in `ε`. -/
lemma scratch_integrable_projectedHermite_signed_source_majorant_nge3
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    let angular : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
      fun θ φ => |f θ| * |f φ| *
        (Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹
    let radialWeight : (Fin (N + 2) → ℝ) → ℝ :=
      fun x => (1 + radialNorm x) ^ (2 * (k + 1)) / radialNorm x
    let majorant : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
      fun p => angular (normalizePi p.1) (normalizePi p.2) *
        radialWeight p.1 * radialWeight p.2
    Integrable majorant
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
  let angular : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
    fun θ φ => |f θ| * |f φ| *
      (Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹
  let radialWeight : (Fin (N + 2) → ℝ) → ℝ :=
    fun x => (1 + radialNorm x) ^ (2 * (k + 1)) / radialNorm x
  let majorant : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => angular (normalizePi p.1) (normalizePi p.2) *
      radialWeight p.1 * radialWeight p.2
  have hdot : Measurable
      (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        p.2 ⬝ᵥ p.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hsingular : Measurable
      (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        (Real.sqrt (max (1 - (p.2 ⬝ᵥ p.1) ^ 2) 0))⁻¹) := by
    exact (Real.continuous_sqrt.measurable.comp
      ((measurable_const.sub (hdot.pow_const 2)).max measurable_const)).inv
  have hf1 : Measurable
      (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => |f p.1|) :=
    measurable_abs.comp (hfmeas.comp measurable_fst)
  have hf2 : Measurable
      (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => |f p.2|) :=
    measurable_abs.comp (hfmeas.comp measurable_snd)
  have hangular : Measurable (fun p :
      (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => angular p.1 p.2) := by
    have h := (hf1.mul hf2).mul hsingular
    convert h using 1
  have hfsphere : MemLp f 2 (sphereLaw (N + 2)) :=
    memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
      (n := N + 2) (by omega) f hf hfmeas hhom
  have hfsq : Integrable (fun u : Fin (N + 2) → ℝ => |f u| ^ 2)
      (sphereLaw (N + 2)) := by
    simpa [sq_abs] using hfsphere.integrable_sq
  have hangular_int : Integrable (fun p :
      (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => angular p.1 p.2)
      ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
    simpa [angular] using
      (integrable_sphere_double_schur_singular_kernel
        (m := N + 1) (by omega) hfmeas hfsq)
  have hradial : Measurable radialWeight := by
    dsimp [radialWeight]
    exact ((measurable_const.add measurable_radialNorm).pow_const (2 * (k + 1))).div
      measurable_radialNorm
  have hradial_int : Integrable radialWeight (gaussianPi (N + 2)) := by
    simpa [radialWeight] using
      (scratch_integrable_radial_weight
        (N := N + 2) (k := k + 1) (by omega))
  have hradial_nn : ∀ x, 0 ≤ radialWeight x := by
    intro x
    dsimp [radialWeight]
    have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
    have hbase : 0 ≤ 1 + radialNorm x := by linarith
    exact div_nonneg (pow_nonneg hbase _) hr
  have hradial_inv : ∀ Q : Matrix.orthogonalGroup (Fin (N + 2)) ℝ, ∀ x,
      radialWeight ((Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ).transpose *ᵥ x) =
        radialWeight x := by
    intro Q x
    have hQ : IsCoIsometry (Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin (N + 2)) ℝ).1 Q.2
    have hQT : IsCoIsometry
        (Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ).transpose :=
      isCoIsometry_transpose hQ
    dsimp [radialWeight]
    rw [radialNorm_mulVec hQT]
  simpa [majorant] using
    (scratch_integrable_prod_normalizePi_mul_radialWeight
      (N := N + 2) (G := angular) (by omega) hangular hangular_int
      (Ra := radialWeight) (Rb := radialWeight)
      hradial hradial hradial_inv hradial_inv hradial_int hradial_int
      hradial_nn hradial_nn)

/-- The signed source bound of `scratch_projectedHermite_signed_source_bound_noncollinear` for
almost every Gaussian source pair, with constants uniform in the pair; only the null set of zero
or parallel pairs is excluded. -/
lemma scratch_ae_projectedHermite_signed_source_bound_nge3
    {N k : ℕ} (hN : 0 < N) :
    ∃ C₀ K₂ K₁ : ℝ, 0 < C₀ ∧ 0 < K₂ ∧ 0 < K₁ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∀ᵐ p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
          ‖(Real.pi / (2 * ε ^ 2)) *
              ∫ θ : Fin (N + 2) → ℝ,
                (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
                  ∑ I : Fin k → Fin (N + 2),
                    applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                      applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
                 else 0) ∂(sphereLaw (N + 2)) -
            (Real.sqrt (2 * Real.pi) / ε) *
              ∫ θ : Fin (N + 2) → ℝ,
                (if |p.1 ⬝ᵥ θ| ≤ ε then
                  ∑ I : Fin k → Fin (N + 2),
                    applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                      applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
                 else 0) ∂(sphereLaw (N + 2)) +
            ∫ θ : Fin (N + 2) → ℝ,
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
              ∂(sphereLaw (N + 2))‖ ≤
            C₀ * (1 + radialNorm p.1) ^ k * (1 + radialNorm p.2) ^ k *
              (Real.pi / 2 *
                  (K₂ / (radialNorm p.1 * radialNorm p.2 *
                    Real.sqrt (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2))) +
                Real.sqrt (2 * Real.pi) * (K₁ / radialNorm p.1) + 1) := by
  obtain ⟨C₀, hC₀, hgrowth⟩ :=
    scratch_projectedHermite_kernel_radial_growth
      (n := N + 2) (k := k) (by omega)
  obtain ⟨K₂, K₁, hK₂, hK₁, hbound_all⟩ :=
    scratch_sphere_signed_quadratic_bound_of_noncollinear hN
  refine ⟨C₀, K₂, K₁, hC₀, hK₂, hK₁, ?_⟩
  intro ε hε hεhalf
  have hpair : ∀ᵐ p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)
      ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
        (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2 < 1 := by
    have hset : MeasurableSet
        {p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) |
          p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2 < 1} := by
      have hdot : Measurable (fun p :
          (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          normalizePi p.1 ⬝ᵥ normalizePi p.2) := by
        simp only [dotProduct]
        exact Finset.measurable_sum Finset.univ (fun i hi => by
          exact
            ((measurable_pi_apply i).comp
              (measurable_normalizePi.comp measurable_fst)).mul
            ((measurable_pi_apply i).comp
              (measurable_normalizePi.comp measurable_snd)))
      have hleft : MeasurableSet
          {p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) | p.1 = 0} :=
        measurableSet_eq_fun measurable_fst measurable_const
      have hright : MeasurableSet
          {p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) | p.2 = 0} :=
        measurableSet_eq_fun measurable_snd measurable_const
      have hlt : MeasurableSet
          {p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) |
            (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2 < 1} :=
        measurableSet_lt (hdot.pow_const 2) measurable_const
      convert hleft.compl.inter (hright.compl.inter hlt) using 1
      ext p
      simp
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := N + 2) (by omega)] with x hx
    filter_upwards [ae_ne_zero_gaussianPi (n := N + 2) (by omega),
      scratch_ae_normalized_pair_sq_lt_one (by omega) hx] with y hy hxy
    exact ⟨hx, hy, hxy⟩
  filter_upwards [hpair] with p hp
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
  have hG : Measurable G := by
    dsimp [G]
    exact measurable_projectedHermiteKernel_integrand p.1 p.2
  let C : ℝ := C₀ * (1 + radialNorm p.1) ^ k * (1 + radialNorm p.2) ^ k
  have hC : 0 ≤ C := by
    dsimp [C]
    have hr₁ : 0 ≤ radialNorm p.1 := Real.sqrt_nonneg _
    have hr₂ : 0 ≤ radialNorm p.2 := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg (le_of_lt hC₀)
      (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _)
  have hGbound : ∀ᵐ θ ∂(sphereLaw (N + 2)), ‖G θ‖ ≤ C := by
    filter_upwards [ae_abs_le_one_sphereLaw (n := N + 2) (by omega)] with θ hθ
    exact hgrowth θ p.1 p.2 hθ
  have hbound := hbound_all hp.1 hp.2.1 hp.2.2 hε hεhalf hG hC hGbound
  simpa [G, C] using hbound

/-- The scalar majorization step: the three source-growth terms are bounded by one integrable
inverse-radial weight, with the angular correlation left in the singular angular factor. -/
lemma scratch_radial_signed_majorant_ineq
    {k : ℕ} {r s δ A B : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (1 + r) ^ k * (1 + s) ^ k *
        (A / (r * s * δ) + B / r + 1) ≤
      (A + B + 1) * δ⁻¹ *
        ((1 + r) ^ (2 * (k + 1)) / r) *
        ((1 + s) ^ (2 * (k + 1)) / s) := by
  have hrbase : 1 ≤ 1 + r := by linarith
  have hsbase : 1 ≤ 1 + s := by linarith
  have hrpow : (1 + r) ^ k ≤ (1 + r) ^ (2 * (k + 1)) := by
    apply pow_le_pow_right₀ hrbase
    omega
  have hspow : (1 + s) ^ k ≤ (1 + s) ^ (2 * (k + 1)) := by
    apply pow_le_pow_right₀ hsbase
    omega
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hRr : 0 ≤ (1 + r) ^ (2 * (k + 1)) := by positivity
  have hRs : 0 ≤ (1 + s) ^ (2 * (k + 1)) := by positivity
  have hRrdiv : (1 + r) ^ k / r ≤
      (1 + r) ^ (2 * (k + 1)) / r :=
    div_le_div_of_nonneg_right hrpow hr.le
  have hRsdiv : (1 + s) ^ k / s ≤
      (1 + s) ^ (2 * (k + 1)) / s :=
    div_le_div_of_nonneg_right hspow hs.le
  have hRrzero : (1 + r) ^ k ≤
      (1 + r) ^ (2 * (k + 1)) / r := by
    apply (le_div_iff₀ hr).2
    calc
      (1 + r) ^ k * r ≤ (1 + r) ^ k * (1 + r) := by
        gcongr
        linarith
      _ = (1 + r) ^ (k + 1) := by rw [pow_succ]
      _ ≤ (1 + r) ^ (2 * (k + 1)) := by
        apply pow_le_pow_right₀ hrbase
        omega
  have hRszero : (1 + s) ^ k ≤
      (1 + s) ^ (2 * (k + 1)) / s := by
    apply (le_div_iff₀ hs).2
    calc
      (1 + s) ^ k * s ≤ (1 + s) ^ k * (1 + s) := by
        gcongr
        linarith
      _ = (1 + s) ^ (k + 1) := by rw [pow_succ]
      _ ≤ (1 + s) ^ (2 * (k + 1)) := by
        apply pow_le_pow_right₀ hsbase
        omega
  have hproddiv :
      (1 + r) ^ k / r * ((1 + s) ^ k / s) ≤
        ((1 + r) ^ (2 * (k + 1)) / r) *
          ((1 + s) ^ (2 * (k + 1)) / s) := by
    exact mul_le_mul hRrdiv hRsdiv
      (div_nonneg (pow_nonneg (by linarith) _) hs.le)
      (div_nonneg hRr hr.le)
  have hprodzero :
      (1 + r) ^ k * (1 + s) ^ k ≤
        ((1 + r) ^ (2 * (k + 1)) / r) *
          ((1 + s) ^ (2 * (k + 1)) / s) := by
    exact mul_le_mul hRrzero hRszero
      (pow_nonneg (by linarith) _) (div_nonneg hRr hr.le)
  let R : ℝ :=
      ((1 + r) ^ (2 * (k + 1)) / r) *
        ((1 + s) ^ (2 * (k + 1)) / s)
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (div_nonneg hRr hr.le) (div_nonneg hRs hs.le)
  have hδR : R ≤ δ⁻¹ * R := by
    calc
      R = 1 * R := by ring
      _ ≤ δ⁻¹ * R := mul_le_mul_of_nonneg_right hδinv hRnonneg
  have hdouble :
      (1 + r) ^ k * (1 + s) ^ k / (r * s * δ) ≤ δ⁻¹ * R := by
    calc
      (1 + r) ^ k * (1 + s) ^ k / (r * s * δ) =
          δ⁻¹ * ((1 + r) ^ k / r * ((1 + s) ^ k / s)) := by
            field_simp [ne_of_gt hr, ne_of_gt hs, ne_of_gt hδ]
      _ ≤ δ⁻¹ * R :=
        mul_le_mul_of_nonneg_left hproddiv (inv_nonneg.mpr hδ.le)
  have hone :
      (1 + r) ^ k * (1 + s) ^ k / r ≤ δ⁻¹ * R := by
    have hbase :
        (1 + r) ^ k * (1 + s) ^ k / r ≤ R := by
      calc
        (1 + r) ^ k * (1 + s) ^ k / r =
            ((1 + r) ^ k / r) * (1 + s) ^ k := by ring
        _ ≤ R := by
          exact mul_le_mul hRrdiv hRszero
            (pow_nonneg (by linarith) _) (div_nonneg hRr hr.le)
    exact le_trans hbase hδR
  have hzero :
      (1 + r) ^ k * (1 + s) ^ k ≤ δ⁻¹ * R :=
    le_trans hprodzero hδR
  calc
    (1 + r) ^ k * (1 + s) ^ k *
        (A / (r * s * δ) + B / r + 1) =
      A * ((1 + r) ^ k * (1 + s) ^ k / (r * s * δ)) +
        B * ((1 + r) ^ k * (1 + s) ^ k / r) +
        ((1 + r) ^ k * (1 + s) ^ k) := by
          field_simp
    _ ≤ A * (δ⁻¹ * R) + B * (δ⁻¹ * R) + (δ⁻¹ * R) := by
          gcongr
    _ = (A + B + 1) * δ⁻¹ *
        ((1 + r) ^ (2 * (k + 1)) / r) *
        ((1 + s) ^ (2 * (k + 1)) / s) := by
          dsimp [R]
          ring

/-- For `n ≥ 3` the pointwise canonical two-slab limit is integrable against `f x f y`. This
concerns the limit only, not a bound uniform in `ε`. -/
lemma scratch_integrable_canonical_h1_limit
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    Integrable
      (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        |f p.1| * |f p.2| *
          (((N + 2 : ℕ) : ℝ) *
            ‖MvPolynomial.eval
              (canonicalCoordinates (radialNorm p.1)
                (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
                (radialNorm p.2 *
                  Real.sqrt (max
                    (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2) 0)))
              (canonicalH1Polynomial (N := N) (k := k))‖ /
            (radialNorm p.1 * radialNorm p.2 *
              Real.sqrt (max
                (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2) 0))))
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
  let ρ : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => normalizePi p.1 ⬝ᵥ normalizePi p.2
  let δ : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => Real.sqrt (max (1 - (ρ p) ^ 2) 0)
  let pEval : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => MvPolynomial.eval
      (canonicalCoordinates (radialNorm p.1)
        (radialNorm p.2 * ρ p) (radialNorm p.2 * δ p))
      (canonicalH1Polynomial (N := N) (k := k))
  let angular : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
    fun θ φ => |f θ| * |f φ| *
      (Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹
  let radialWeight : (Fin (N + 2) → ℝ) → ℝ :=
    fun x => (1 + radialNorm x) ^ (2 * k) / radialNorm x
  let majorant : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => angular (normalizePi p.1) (normalizePi p.2) *
      radialWeight p.1 * radialWeight p.2
  let targetNorm : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => |f (normalizePi p.1)| * |f (normalizePi p.2)| *
      ((((N + 2 : ℕ) : ℝ) * ‖pEval p‖) /
        (radialNorm p.1 * radialNorm p.2 * δ p))
  have hρ : Measurable
      (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        normalizePi p.1 ⬝ᵥ normalizePi p.2) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp
      (measurable_normalizePi.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp
        (measurable_normalizePi.comp measurable_snd))
  have hδ : Measurable δ := by
    dsimp [δ]
    exact (Real.continuous_sqrt.measurable.comp
      ((measurable_const.sub (hρ.pow_const 2)).max measurable_const))
  have hpEval : Measurable pEval := by
    have hrad1 : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => radialNorm p.1) :=
      measurable_radialNorm.comp measurable_fst
    have hrad2 : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => radialNorm p.2) :=
      measurable_radialNorm.comp measurable_snd
    have hcoord : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          canonicalCoordinates (radialNorm p.1)
            (radialNorm p.2 * ρ p) (radialNorm p.2 * δ p)) := by
      apply Measurable.of_eval
      intro i
      by_cases h0 : i = (0 : Fin 3)
      · subst i
        simpa only [canonicalCoordinates_zero] using hrad1
      by_cases h1 : i = (1 : Fin 3)
      · subst i
        convert hrad2.mul hρ using 1; rfl
      have h2 : i = (2 : Fin 3) := by
        apply Fin.ext
        have hi := i.isLt
        omega
      subst i
      convert hrad2.mul hδ using 1; rfl
    exact (MvPolynomial.continuous_eval
      (canonicalH1Polynomial (N := N) (k := k))).measurable.comp hcoord
  have hangular : Measurable (fun p :
      (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => angular p.1 p.2) := by
    have hdot : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          p.2 ⬝ᵥ p.1) := by
      unfold dotProduct
      apply Finset.measurable_sum
      intro i hi
      exact ((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
    have hs : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          (Real.sqrt (max (1 - (p.2 ⬝ᵥ p.1) ^ 2) 0))⁻¹) := by
      exact (Real.continuous_sqrt.measurable.comp
        ((measurable_const.sub (hdot.pow_const 2)).max measurable_const)).inv
    have hf1 : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => |f p.1|) :=
      measurable_abs.comp (hfmeas.comp measurable_fst)
    have hf2 : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => |f p.2|) :=
      measurable_abs.comp (hfmeas.comp measurable_snd)
    have h := (hf1.mul hf2).mul hs
    convert h using 1
  have hfsphere : MemLp f 2 (sphereLaw (N + 2)) :=
    memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
      (n := N + 2) (by omega) f hf hfmeas hhom
  have hfsq : Integrable (fun u : Fin (N + 2) → ℝ => |f u| ^ 2)
      (sphereLaw (N + 2)) := by
    simpa [sq_abs] using hfsphere.integrable_sq
  have hangular_int : Integrable (fun p :
      (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) => angular p.1 p.2)
      ((sphereLaw (N + 2)).prod (sphereLaw (N + 2))) := by
    simpa [angular] using
      (integrable_sphere_double_schur_singular_kernel
        (m := N + 1) (by omega) hfmeas hfsq)
  have hradial : Measurable radialWeight := by
    dsimp [radialWeight]
    exact ((measurable_const.add measurable_radialNorm).pow_const (2 * k)).div
      measurable_radialNorm
  have hradial_int : Integrable radialWeight (gaussianPi (N + 2)) := by
    simpa [radialWeight] using
      (scratch_integrable_radial_weight (N := N + 2) (k := k) (by omega))
  have hradial_nn : ∀ x, 0 ≤ radialWeight x := by
    intro x
    dsimp [radialWeight]
    have hbase : 0 ≤ 1 + radialNorm x := by
      have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
      linarith
    exact div_nonneg (pow_nonneg hbase _) (Real.sqrt_nonneg _)
  have hradial_inv : ∀ Q : Matrix.orthogonalGroup (Fin (N + 2)) ℝ, ∀ x,
      radialWeight ((Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ).transpose *ᵥ x) =
        radialWeight x := by
    intro Q x
    have hQ : IsCoIsometry (Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin (N + 2)) ℝ).1 Q.2
    have hQT : IsCoIsometry
        (Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ).transpose :=
      isCoIsometry_transpose hQ
    dsimp [radialWeight]
    rw [radialNorm_mulVec hQT]
  have hmajorant : Integrable majorant
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    simpa [majorant] using
      (scratch_integrable_prod_normalizePi_mul_radialWeight
        (N := N + 2) (G := angular) (by omega) hangular hangular_int
        (Ra := radialWeight) (Rb := radialWeight)
        hradial hradial hradial_inv hradial_inv hradial_int hradial_int
        hradial_nn hradial_nn)
  have hρsq : ∀ p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ), ρ p ^ 2 ≤ 1 := by
    intro p
    by_cases hx : p.1 = 0
    · simp [ρ, hx, normalizePi]
    by_cases hy : p.2 = 0
    · simp [ρ, hy, normalizePi]
    exact Gaussian.sq_dotProduct_le_one_of_unit
      (dotProduct_self_normalizePi hx) (dotProduct_self_normalizePi hy)
  obtain ⟨C, hC, hgrowth⟩ :=
    scratch_canonical_h1_separable_growth (N := N) (k := k)
  have htarget_meas : Measurable targetNorm := by
    have hf1 : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          |f (normalizePi p.1)|) :=
      measurable_abs.comp (hfmeas.comp
        (measurable_normalizePi.comp measurable_fst))
    have hf2 : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          |f (normalizePi p.2)|) :=
      measurable_abs.comp (hfmeas.comp
        (measurable_normalizePi.comp measurable_snd))
    have hden : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          radialNorm p.1 * radialNorm p.2 * δ p) := by
      have h := ((measurable_radialNorm.comp measurable_fst).mul
        (measurable_radialNorm.comp measurable_snd)).mul hδ
      convert h using 1; rfl
    have hquot : Measurable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          (((N + 2 : ℕ) : ℝ) * ‖pEval p‖) /
            (radialNorm p.1 * radialNorm p.2 * δ p)) := by
      have hnum : Measurable
          (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
            (((N + 2 : ℕ) : ℝ) * ‖pEval p‖)) := by
        exact measurable_const.mul hpEval.norm
      exact hnum.div hden
    have h := (hf1.mul hf2).mul hquot
    convert h using 1
  have htarget_nn : ∀ p, 0 ≤ targetNorm p := by
    intro p
    dsimp [targetNorm]
    have hr : 0 ≤ radialNorm p.1 := Real.sqrt_nonneg _
    have hs : 0 ≤ radialNorm p.2 := Real.sqrt_nonneg _
    have hδnn : 0 ≤ δ p := by
      dsimp [δ]
      positivity
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (div_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
        (mul_nonneg (mul_nonneg hr hs) hδnn))
  have hmajorant_nn : ∀ p, 0 ≤ majorant p := by
    intro p
    have hs : 0 ≤ (Real.sqrt
        (max (1 - (normalizePi p.2 ⬝ᵥ normalizePi p.1) ^ 2) 0))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    have ha : 0 ≤ angular (normalizePi p.1) (normalizePi p.2) := by
      dsimp [angular]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hs
    exact mul_nonneg (mul_nonneg ha (hradial_nn p.1)) (hradial_nn p.2)
  have htarget_le : ∀ p, ‖targetNorm p‖ ≤
      (((N + 2 : ℕ) : ℝ) * C) * majorant p := by
    intro p
    have hr : 0 ≤ radialNorm p.1 := Real.sqrt_nonneg _
    have hs : 0 ≤ radialNorm p.2 := Real.sqrt_nonneg _
    have hδnn : 0 ≤ δ p := by
      dsimp [δ]
      positivity
    have hA : 0 ≤ (1 + radialNorm p.1) ^ (2 * k) := by positivity
    have hB : 0 ≤ (1 + radialNorm p.2) ^ (2 * k) := by positivity
    rw [Real.norm_of_nonneg (htarget_nn p)]
    have hright : 0 ≤ (((N + 2 : ℕ) : ℝ) * C) * majorant p :=
      mul_nonneg (by positivity) (hmajorant_nn p)
    by_cases hr0 : radialNorm p.1 = 0
    · simp [targetNorm, hr0, majorant, radialWeight]
    by_cases hs0 : radialNorm p.2 = 0
    · simp [targetNorm, hs0, majorant, radialWeight]
    by_cases hδ0 : δ p = 0
    · simpa [targetNorm, hδ0] using hright
    have hrpos : 0 < radialNorm p.1 := lt_of_le_of_ne hr (Ne.symm hr0)
    have hspos : 0 < radialNorm p.2 := lt_of_le_of_ne hs (Ne.symm hs0)
    have hδpos : 0 < δ p := lt_of_le_of_ne hδnn (Ne.symm hδ0)
    have hE : ‖pEval p‖ ≤ C * (1 + radialNorm p.1) ^ (2 * k) *
        (1 + radialNorm p.2) ^ (2 * k) := by
      simpa [pEval, δ, abs_of_nonneg hr, abs_of_nonneg hs] using
        hgrowth (radialNorm p.1) (radialNorm p.2) (ρ p) (hρsq p)
    have hnum : (((N + 2 : ℕ) : ℝ) * ‖pEval p‖) ≤
        (((N + 2 : ℕ) : ℝ) *
          (C * (1 + radialNorm p.1) ^ (2 * k) *
            (1 + radialNorm p.2) ^ (2 * k))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have hdenpos : 0 < radialNorm p.1 * radialNorm p.2 * δ p :=
      mul_pos (mul_pos hrpos hspos) hδpos
    have hdiv : (((N + 2 : ℕ) : ℝ) * ‖pEval p‖) /
          (radialNorm p.1 * radialNorm p.2 * δ p) ≤
        (((N + 2 : ℕ) : ℝ) *
          (C * (1 + radialNorm p.1) ^ (2 * k) *
            (1 + radialNorm p.2) ^ (2 * k))) /
          (radialNorm p.1 * radialNorm p.2 * δ p) :=
      div_le_div_of_nonneg_right hnum hdenpos.le
    have heq :
        |f (normalizePi p.1)| * |f (normalizePi p.2)| *
            ((((N + 2 : ℕ) : ℝ) *
              (C * (1 + radialNorm p.1) ^ (2 * k) *
                (1 + radialNorm p.2) ^ (2 * k))) /
              (radialNorm p.1 * radialNorm p.2 * δ p)) =
          (((N + 2 : ℕ) : ℝ) * C) * majorant p := by
      dsimp [majorant, angular, radialWeight, δ, ρ]
      rw [dotProduct_comm]
      field_simp [ne_of_gt hrpos, ne_of_gt hspos, ne_of_gt hδpos]
    dsimp [targetNorm]
    calc
      |f (normalizePi p.1)| * |f (normalizePi p.2)| *
          ((((N + 2 : ℕ) : ℝ) * ‖pEval p‖) /
            (radialNorm p.1 * radialNorm p.2 * δ p)) ≤
        |f (normalizePi p.1)| * |f (normalizePi p.2)| *
          ((((N + 2 : ℕ) : ℝ) *
            (C * (1 + radialNorm p.1) ^ (2 * k) *
              (1 + radialNorm p.2) ^ (2 * k))) /
            (radialNorm p.1 * radialNorm p.2 * δ p)) := by
              gcongr
      _ = (((N + 2 : ℕ) : ℝ) * C) * majorant p := heq
  have htarget_int : Integrable targetNorm
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    have hmajorant' : Integrable
        (fun p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
          (((N + 2 : ℕ) : ℝ) * C) * majorant p)
        ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) :=
      hmajorant.const_mul (((N + 2 : ℕ) : ℝ) * C)
    exact hmajorant'.mono' htarget_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall htarget_le)
  let target : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => |f p.1| * |f p.2| *
      ((((N + 2 : ℕ) : ℝ) * ‖pEval p‖) /
        (radialNorm p.1 * radialNorm p.2 * δ p))
  have hzero : ∀ᵐ p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)
      ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
      p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have hset : MeasurableSet
        {p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) |
          p.1 ≠ 0 ∧ p.2 ≠ 0} := by measurability
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [ae_ne_zero_gaussianPi (n := N + 2) (by omega)] with x hx
    filter_upwards [ae_ne_zero_gaussianPi (n := N + 2) (by omega)] with y hy
    exact ⟨hx, hy⟩
  have htae : target =ᵐ[
      (gaussianPi (N + 2)).prod (gaussianPi (N + 2))] targetNorm := by
    filter_upwards [hzero] with p hp
    dsimp [target, targetNorm]
    rw [hhom.comp_normalizePi hp.1, hhom.comp_normalizePi hp.2]
  have htarget' : Integrable target
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) :=
    htarget_int.congr htae.symm
  simpa [target, pEval, ρ, δ] using htarget'

/-- The signed source combination of Proposition 6.2.1 factors as a product of two signed slab
factors, for a symmetric kernel. Symmetry identifies the two orientations of the one-slab cross
term. -/
lemma scratch_signed_source_factorization_of_symmetric_kernel
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ : Measure α} {μ : Measure β} [SFinite σ] [SFinite μ]
    (W : α → β → β → ℝ) (a : α → β → ℝ) (c : ℝ)
    (hsym : ∀ θ x y, W θ x y = W θ y x)
    (h00 : Integrable
      (fun z : α × (β × β) => W z.1 z.2.1 z.2.2)
      (σ.prod (μ.prod μ)))
    (h10 : Integrable
      (fun z : α × (β × β) => W z.1 z.2.1 z.2.2 * a z.1 z.2.1)
      (σ.prod (μ.prod μ)))
    (h01 : Integrable
      (fun z : α × (β × β) => W z.1 z.2.1 z.2.2 * a z.1 z.2.2)
      (σ.prod (μ.prod μ)))
    (h11 : Integrable
      (fun z : α × (β × β) =>
        W z.1 z.2.1 z.2.2 * (a z.1 z.2.1 * a z.1 z.2.2))
      (σ.prod (μ.prod μ))) :
    c ^ 2 *
          ∫ z : α × (β × β),
            W z.1 z.2.1 z.2.2 *
              (a z.1 z.2.1 * a z.1 z.2.2)
              ∂(σ.prod (μ.prod μ)) -
      2 * c *
          ∫ z : α × (β × β),
            W z.1 z.2.1 z.2.2 * a z.1 z.2.1
              ∂(σ.prod (μ.prod μ)) +
      ∫ z : α × (β × β), W z.1 z.2.1 z.2.2
          ∂(σ.prod (μ.prod μ)) =
      ∫ z : α × (β × β),
        W z.1 z.2.1 z.2.2 *
          (c * a z.1 z.2.1 - 1) *
          (c * a z.1 z.2.2 - 1)
          ∂(σ.prod (μ.prod μ)) := by
  let F00 : α × (β × β) → ℝ := fun z =>
    W z.1 z.2.1 z.2.2
  let F10 : α × (β × β) → ℝ := fun z =>
    W z.1 z.2.1 z.2.2 * a z.1 z.2.1
  let F01 : α × (β × β) → ℝ := fun z =>
    W z.1 z.2.1 z.2.2 * a z.1 z.2.2
  let F11 : α × (β × β) → ℝ := fun z =>
    W z.1 z.2.1 z.2.2 * (a z.1 z.2.1 * a z.1 z.2.2)
  have hcross :
      (∫ z : α × (β × β), F01 z ∂(σ.prod (μ.prod μ))) =
        ∫ z : α × (β × β), F10 z ∂(σ.prod (μ.prod μ)) := by
    rw [integral_prod _ h01, integral_prod _ h10]
    apply integral_congr_ae
    filter_upwards [h01.prod_right_ae, h10.prod_right_ae] with θ hθ01 hθ10
    calc
      (∫ z : β × β, F01 (θ, z) ∂(μ.prod μ)) =
          ∫ x : β, ∫ y : β, F01 (θ, (x, y)) ∂μ ∂μ :=
        by simpa [F01] using
          (integral_prod (fun z : β × β => F01 (θ, z)) hθ01)
      _ = ∫ y : β, ∫ x : β, F01 (θ, (x, y)) ∂μ ∂μ :=
        integral_integral_swap hθ01
      _ = ∫ y : β, ∫ x : β, F10 (θ, (y, x)) ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [F01, F10]
        rw [hsym θ y x]
      _ = ∫ x : β, ∫ y : β, F10 (θ, (x, y)) ∂μ ∂μ := by
        rfl
      _ = ∫ z : β × β, F10 (θ, z) ∂(μ.prod μ) :=
        by simpa [F10] using
          (integral_prod (fun z : β × β => F10 (θ, z)) hθ10).symm
  have hA : Integrable
      (fun z => c ^ 2 * F11 z - c * F10 z)
      (σ.prod (μ.prod μ)) :=
    (h11.const_mul (c ^ 2)).sub (h10.const_mul c)
  have hB : Integrable
      (fun z => c * F01 z)
      (σ.prod (μ.prod μ)) :=
    h01.const_mul c
  have hC : Integrable
      (fun z => (c ^ 2 * F11 z - c * F10 z) - c * F01 z)
      (σ.prod (μ.prod μ)) :=
    hA.sub hB
  have hD : Integrable
      (fun z => ((c ^ 2 * F11 z - c * F10 z) - c * F01 z) + F00 z)
      (σ.prod (μ.prod μ)) :=
    hC.add h00
  calc
    c ^ 2 * ∫ z : α × (β × β), F11 z ∂(σ.prod (μ.prod μ)) -
          2 * c * ∫ z : α × (β × β), F10 z ∂(σ.prod (μ.prod μ)) +
          ∫ z : α × (β × β), F00 z ∂(σ.prod (μ.prod μ)) =
        c ^ 2 * ∫ z : α × (β × β), F11 z ∂(σ.prod (μ.prod μ)) -
          c * ∫ z : α × (β × β), F10 z ∂(σ.prod (μ.prod μ)) -
          c * ∫ z : α × (β × β), F01 z ∂(σ.prod (μ.prod μ)) +
          ∫ z : α × (β × β), F00 z ∂(σ.prod (μ.prod μ)) := by
      rw [hcross]
      ring
    _ = ∫ z : α × (β × β),
          ((c ^ 2 * F11 z - c * F10 z) - c * F01 z) + F00 z
          ∂(σ.prod (μ.prod μ)) := by
      have hAint := integral_sub (h11.const_mul (c ^ 2)) (h10.const_mul c)
      have hCint := integral_sub hA hB
      have hDint := integral_add' hC h00
      simp only [Pi.add_apply] at hAint hCint hDint
      rw [hDint, hCint, hAint, integral_const_mul, integral_const_mul,
        integral_const_mul]
    _ = ∫ z : α × (β × β),
          W z.1 z.2.1 z.2.2 *
            (c * a z.1 z.2.1 - 1) *
            (c * a z.1 z.2.2 - 1)
          ∂(σ.prod (μ.prod μ)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp [F00, F10, F01, F11]
      ring

/-- The projected-Hermite overlap at two source points, weighted by their values under `f`. -/
noncomputable def projectedHermiteWeightedSource {n k : ℕ}
    (f : (Fin n → ℝ) → ℝ) (θ x y : Fin n → ℝ) : ℝ :=
  (∑ I : Fin k → Fin n,
    applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) * (f x * f y)

/-- The weighted projected-Hermite kernel is integrable under the sphere and Gaussian product measures. -/
lemma integrable_projectedHermite_source_kernel
    {n k : ℕ} (hn : 0 < n) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    Integrable (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      projectedHermiteWeightedSource (k := k) f z.1 z.2.1 z.2.2)
      ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin k → Fin n) → (Fin k → Fin n) → ℝ := fun θ I J L =>
    (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
      ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ := fun J x =>
    f x * hermiteTensorEntry x J
  have hsource_int (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    change Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) (multIdx J) x)
      (gaussianPi n)
    exact hf.integrable_mul
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (n := n) (multIdx J))
  have hcoeff_meas (I J L : Fin k → Fin n) :
      Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
    dsimp [coeff]
    exact (Finset.measurable_prod _ (fun r _ =>
      (measurable_matrix_entry (J r) (I r)).comp measurable_projPerpMatrix)).mul
      (Finset.measurable_prod _ (fun r _ =>
        (measurable_matrix_entry (L r) (I r)).comp measurable_projPerpMatrix))
  have hcoeff_bound (I J L : Fin k → Fin n) :
      ∀ᵐ θ ∂(sphereLaw n), ‖coeff θ I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hentry (u v : Fin n) :
        ‖projPerpMatrix θ u v‖ ≤ (2 : ℝ) := by
      rw [projPerpMatrix_apply]
      calc
        ‖(if u = v then (1 : ℝ) else 0) - θ u * θ v‖ ≤
            ‖(if u = v then (1 : ℝ) else 0)‖ + ‖θ u * θ v‖ :=
          norm_sub_le _ _
        _ ≤ 1 + (‖θ u‖ * ‖θ v‖) := by
          gcongr
          · by_cases huv : u = v <;> simp [huv]
          · rw [norm_mul]
        _ ≤ 1 + 1 * 1 := by
          gcongr <;> simpa [Real.norm_eq_abs] using hθ _
        _ = 2 := by norm_num
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hentry (K r) (I r))
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hcoeff_bound_prod (I J L : Fin k → Fin n) :
      ∀ᵐ z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))
        ∂((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))),
        ‖coeff z.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hcoeff_bound I J L] with θ hθ
      exact Filter.Eventually.of_forall (fun z => hθ)
    · exact measurableSet_le
        ((hcoeff_meas I J L).comp measurable_fst).norm
          measurable_const
  have hterm (I J L : Fin k → Fin n) :
      Integrable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          coeff z.1 I J L * (source J z.2.1 * source L z.2.2))
        ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) := by
    have hxy : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => source J z.1 * source L z.2)
        ((gaussianPi n).prod (gaussianPi n)) :=
      (hsource_int J).mul_prod (hsource_int L)
    have hxy' := hxy.comp_snd (sphereLaw n)
    have hcm : Measurable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          coeff z.1 I J L) := (hcoeff_meas I J L).comp measurable_fst
    exact hxy'.bdd_mul hcm.aestronglyMeasurable (hcoeff_bound_prod I J L)
  have hsum : Integrable
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
          coeff z.1 I J L * (source J z.2.1 * source L z.2.2))
      ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) := by
    apply integrable_finsetSum
    intro I hI
    apply integrable_finsetSum
    intro J hJ
    apply integrable_finsetSum
    intro L hL
    exact hterm I J L
  refine hsum.congr (ae_of_all _ fun z => ?_)
  symm
  dsimp only [projectedHermiteWeightedSource, coeff, source]
  simp only [applyTensor, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J hJ
  apply Finset.sum_congr rfl
  intro L hL
  ring

/-- Multiplying by either of two bounded masks, or both of them, preserves integrability. -/
lemma integrable_mul_norm_le_one_pair {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure (A × (B × B))} {F : A × (B × B) → ℝ} (hF : Integrable F μ)
    (a : A × B → ℝ) (ha : Measurable a) (ha_le : ∀ z, ‖a z‖ ≤ 1) :
    Integrable (fun z => F z * a (z.1, z.2.1)) μ ∧
      Integrable (fun z => F z * a (z.1, z.2.2)) μ ∧
      Integrable (fun z => F z * (a (z.1, z.2.1) * a (z.1, z.2.2))) μ := by
  have hl : Measurable (fun z : A × (B × B) => a (z.1, z.2.1)) :=
    ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hr : Measurable (fun z : A × (B × B) => a (z.1, z.2.2)) :=
    ha.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine ⟨hF.mul_bdd hl.aestronglyMeasurable (ae_of_all _ fun z => ha_le (z.1, z.2.1)),
    hF.mul_bdd hr.aestronglyMeasurable (ae_of_all _ fun z => ha_le (z.1, z.2.2)),
    hF.mul_bdd (hl.mul hr).aestronglyMeasurable (c := 1) (ae_of_all _ fun z => ?_)⟩
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ha_le (z.1, z.2.2)) |>.trans
    (ha_le (z.1, z.2.1))

lemma measurable_slab_source_mask {n : ℕ} (ε : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      if |z.2 ⬝ᵥ z.1| ≤ ε then (1 : ℝ) else 0) := by
  have hdot : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    exact Finset.measurable_fun_sum Finset.univ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
  exact Measurable.ite (measurableSet_le hdot.abs measurable_const)
    measurable_const measurable_const

/-- The factorization `scratch_signed_source_factorization_of_symmetric_kernel` applied to the
projected-Hermite source kernel; the remaining work is the Gaussian integrability of the finite
tensor expansion. -/
lemma scratch_projectedHermite_signed_source_factorization
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (ε : ℝ) :
    let c : ℝ := Real.sqrt (2 * Real.pi) / (2 * ε)
    let a : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ x =>
      if |x ⬝ᵥ θ| ≤ ε then 1 else 0
    let W := projectedHermiteWeightedSource (k := k) f
    c ^ 2 *
          ∫ z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)),
            W z.1 z.2.1 z.2.2 *
              (a z.1 z.2.1 * a z.1 z.2.2)
              ∂((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) -
      2 * c *
          ∫ z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)),
            W z.1 z.2.1 z.2.2 * a z.1 z.2.1
              ∂((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) +
      ∫ z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)),
          W z.1 z.2.1 z.2.2
          ∂((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) =
      ∫ z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)),
        W z.1 z.2.1 z.2.2 *
          (c * a z.1 z.2.1 - 1) *
          (c * a z.1 z.2.2 - 1)
          ∂((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) := by
  classical
  intro c a W
  have h00 : Integrable (fun z => W z.1 z.2.1 z.2.2)
      ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) :=
    integrable_projectedHermite_source_kernel (k := k) hn f hf
  have hsym : ∀ θ x y, W θ x y = W θ y x := by
    intro θ x y
    dsimp only [W, projectedHermiteWeightedSource]
    exact (calc
      (∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) *
            (f x * f y) =
          (∑ I : Fin k → Fin n,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) *
            (f y * f x) := by
        apply congrArg₂ (fun a b : ℝ => a * b)
        · exact Finset.sum_congr rfl fun I _ => mul_comm _ _
        · exact mul_comm (f x) (f y))
  have ha : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => a z.1 z.2) :=
    measurable_slab_source_mask ε
  have ha_le (z : (Fin n → ℝ) × (Fin n → ℝ)) : ‖a z.1 z.2‖ ≤ 1 := by
    dsimp only [a]
    split <;> simp
  obtain ⟨h10, h01, h11⟩ := integrable_mul_norm_le_one_pair h00 _ ha ha_le
  exact scratch_signed_source_factorization_of_symmetric_kernel
    (W := W) (a := a) c hsym h00 h10 h01 h11

/-- The signed limit for a fixed nonzero, nonparallel source pair, obtained by combining the two
slab limits: the form of Proposition 6.2.1 before integration over the sources. -/
lemma scratch_projectedHermite_signed_pair_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
      ∑ I : Fin k → Fin (N + 2),
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
    let H₁ : ℝ :=
      ((N : ℝ) /
        (radialNorm x * radialNorm y *
          Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm x)
            (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
            (radialNorm y * Real.sqrt
              (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
          (canonicalH1Polynomial (N := N) (k := k))
    let H₂ : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ → ℝ := fun Q =>
      (Real.sqrt (2 * Real.pi) / radialNorm x) *
        ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (Q.transpose *ᵥ y)
              (equatorialProjectedHermiteSectionPolynomial (k := k)
                (Fin.last (N + 1))
                (canonicalAxisVector (Fin.last (N + 1)) (radialNorm x))))
    ∃ Q₁ Q₂ : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
      IsCoIsometry Q₁ ∧
        Q₁ *ᵥ Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) = normalizePi x ∧
        Q₁ *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
            (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = normalizePi y ∧
      IsCoIsometry Q₂ ∧
        Q₂ *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ) = normalizePi x ∧
      Tendsto
        (fun ε : ℝ =>
          (Real.pi / (2 * ε ^ 2)) *
              ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw (N + 2)) -
          (Real.sqrt (2 * Real.pi) / ε) *
              ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw (N + 2)) +
          ∫ θ, G θ ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (H₁ - H₂ Q₂ + ∫ θ, G θ ∂(sphereLaw (N + 2)))) := by
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  let H₁ : ℝ :=
    ((N : ℝ) /
      (radialNorm x * radialNorm y *
        Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm x)
          (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
          (radialNorm y * Real.sqrt
            (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
        (canonicalH1Polynomial (N := N) (k := k))
  let H₂ : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ → ℝ := fun Q =>
    (Real.sqrt (2 * Real.pi) / radialNorm x) *
      ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
        (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
          MvPolynomial.eval
            (Q.transpose *ᵥ y)
            (equatorialProjectedHermiteSectionPolynomial (k := k)
              (Fin.last (N + 1))
              (canonicalAxisVector (Fin.last (N + 1)) (radialNorm x))))
  change ∃ Q₁ Q₂ : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
    IsCoIsometry Q₁ ∧
      Q₁ *ᵥ Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) = normalizePi x ∧
      Q₁ *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
          (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = normalizePi y ∧
    IsCoIsometry Q₂ ∧
      Q₂ *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ) = normalizePi x ∧
    Tendsto
      (fun ε : ℝ =>
        (Real.pi / (2 * ε ^ 2)) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)) +
        ∫ θ, G θ ∂(sphereLaw (N + 2)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (H₁ - H₂ Q₂ + ∫ θ, G θ ∂(sphereLaw (N + 2))))
  obtain ⟨Q₁, hQ₁, hQ₁x, hQ₁y, hlim₁⟩ :=
    test_canonical_h1_limit (N := N) (k := k) hN hx hy hxy
  obtain ⟨Q₂, hQ₂, hQ₂x, hlim₂⟩ :=
    test_h2_section_limit (N := N + 1) (k := k) (by omega) hx (x := x) (y := y)
  have hlim₁' :
      Tendsto
        (fun ε : ℝ =>
          (Real.pi / (2 * ε ^ 2)) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 H₁) := by
    simpa [G, H₁] using hlim₁
  have hlim₂' :
      Tendsto
        (fun ε : ℝ =>
          (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (H₂ Q₂)) := by
    simpa [G, H₂] using hlim₂
  have hlim₀ :
      Tendsto (fun _ε : ℝ => ∫ θ, G θ ∂(sphereLaw (N + 2)))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (∫ θ, G θ ∂(sphereLaw (N + 2)))) :=
    tendsto_const_nhds
  refine ⟨Q₁, Q₂, hQ₁, hQ₁x, hQ₁y, hQ₂, hQ₂x, ?_⟩
  simpa only [sub_eq_add_neg] using (hlim₁'.sub hlim₂').add hlim₀

/-- A one-slab probability bound on the sphere, uniform in the unit normal `u`. -/
lemma scratch_sphere_one_slab_probability_bound
    {N : ℕ} (hN : 0 < N) {u : Fin (N + 1) → ℝ}
    (hu : u ⬝ᵥ u = 1) {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
        (if |θ ⬝ᵥ u| ≤ η then (1 : ℝ) else 0)
          ∂(sphereLaw (N + 1)) ≤
      4 * (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ y : Fin N → ℝ, radialNorm y ∂(gaussianPi N)) := by
  let e : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (1 : ℝ)
  have he : e ⬝ᵥ e = 1 := by
    simp [e]
  have hF : Measurable (fun t : ℝ => if |t| ≤ η then (1 : ℝ) else 0) := by
    have hset : MeasurableSet {t : ℝ | |t| ≤ η} :=
      measurableSet_le measurable_abs measurable_const
    exact Measurable.ite hset measurable_const measurable_const
  have hrot := integral_comp_dotProduct_sphereLaw
    (n := N + 1) (F := fun t : ℝ => if |t| ≤ η then (1 : ℝ) else 0)
    hF hu he
  have hcoord := sphere_coordinate_slab_probability_bound hN hη hηhalf
  have heval : ∀ θ : Fin (N + 1) → ℝ, θ ⬝ᵥ e = θ (Fin.last N) := by
    intro θ
    simp [e]
  calc
    (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
        (if |θ ⬝ᵥ u| ≤ η then (1 : ℝ) else 0)
          ∂(sphereLaw (N + 1)) =
        (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
          (if |θ ⬝ᵥ e| ≤ η then (1 : ℝ) else 0)
            ∂(sphereLaw (N + 1)) := by
      rw [show (fun θ : Fin (N + 1) → ℝ =>
          if |θ ⬝ᵥ u| ≤ η then (1 : ℝ) else 0) =
        (fun θ : Fin (N + 1) → ℝ =>
          (fun t : ℝ => if |t| ≤ η then (1 : ℝ) else 0) (θ ⬝ᵥ u)) by
            funext θ
            rfl]
      rw [show (fun θ : Fin (N + 1) → ℝ =>
          if |θ ⬝ᵥ e| ≤ η then (1 : ℝ) else 0) =
        (fun θ : Fin (N + 1) → ℝ =>
          (fun t : ℝ => if |t| ≤ η then (1 : ℝ) else 0) (θ ⬝ᵥ e)) by
            funext θ
            rfl]
      rw [hrot]
    _ = (1 / η) * ∫ θ : Fin (N + 1) → ℝ,
        (if |θ (Fin.last N)| ≤ η then (1 : ℝ) else 0)
          ∂(sphereLaw (N + 1)) := by
      apply congrArg (fun z : ℝ => (1 / η) * z)
      apply integral_congr_ae
      filter_upwards [] with θ
      rw [heval θ]
    _ ≤ 4 * (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ y : Fin N → ℝ, radialNorm y ∂(gaussianPi N)) := hcoord

/-! ### Dimension two

In ambient dimension two, two nonparallel slab normals have disjoint slabs on the unit circle once
the slabs are small enough. This gives the pointwise `K₂` limit for `n = 2`; the source-level
cancellation is treated separately below. -/
lemma scratch_fin2_det_sq
    {p q : Fin 2 → ℝ}
    (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1) :
    (p 0 * q 1 - p 1 * q 0) ^ 2 =
      1 - (p ⬝ᵥ q) ^ 2 := by
  have hring :
      (p 0 * q 1 - p 1 * q 0) ^ 2 +
          (p 0 * q 0 + p 1 * q 1) ^ 2 =
        (p 0 ^ 2 + p 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) := by
    ring
  simp only [dotProduct, Fin.sum_univ_two] at hp hq ⊢
  nlinarith

lemma scratch_fin2_det_ne
    {p q : Fin 2 → ℝ}
    (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hρ : (p ⬝ᵥ q) ^ 2 < 1) :
    p 0 * q 1 - p 1 * q 0 ≠ 0 := by
  intro hdet
  have hsq := scratch_fin2_det_sq hp hq
  rw [hdet] at hsq
  nlinarith

lemma scratch_normalized_fin2_det_ne
    {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    normalizePi x 0 * normalizePi y 1 -
        normalizePi x 1 * normalizePi y 0 ≠ 0 := by
  exact scratch_fin2_det_ne
    (dotProduct_self_normalizePi hx)
    (dotProduct_self_normalizePi hy)
    hxy

lemma scratch_fin2_no_small_slab
    {p q θ : Fin 2 → ℝ}
    (hθ : θ ⬝ᵥ θ = 1)
    (hdet : p 0 * q 1 - p 1 * q 0 ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε <
      |p 0 * q 1 - p 1 * q 0| /
        (2 * (1 + |p 0| + |p 1| + |q 0| + |q 1|)))
    (hP : |p ⬝ᵥ θ| ≤ ε) (hQ : |q ⬝ᵥ θ| ≤ ε) :
    False := by
  let det : ℝ := p 0 * q 1 - p 1 * q 0
  let K : ℝ := 1 + |p 0| + |p 1| + |q 0| + |q 1|
  have hdetpos : 0 < |det| := abs_pos.mpr (by simpa [det] using hdet)
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  have hsmall' : K * ε < |det| / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp
      (by simpa [det, K] using hsmall)
    nlinarith
  have hP' : p ⬝ᵥ θ = p 0 * θ 0 + p 1 * θ 1 := by
    simp only [dotProduct, Fin.sum_univ_two]
  have hQ' : q ⬝ᵥ θ = q 0 * θ 0 + q 1 * θ 1 := by
    simp only [dotProduct, Fin.sum_univ_two]
  have hdet0 :
      det * θ 0 = q 1 * (p ⬝ᵥ θ) - p 1 * (q ⬝ᵥ θ) := by
    dsimp [det]
    rw [hP', hQ']
    ring
  have hdet1 :
      det * θ 1 = p 0 * (q ⬝ᵥ θ) - q 0 * (p ⬝ᵥ θ) := by
    dsimp [det]
    rw [hP', hQ']
    ring
  have hbound0 :
      |det| * |θ 0| ≤ (|q 1| + |p 1|) * ε := by
    calc
      |det| * |θ 0| = |det * θ 0| := by rw [abs_mul]
      _ = |q 1 * (p ⬝ᵥ θ) - p 1 * (q ⬝ᵥ θ)| := by rw [hdet0]
      _ ≤ |q 1 * (p ⬝ᵥ θ) - 0| + |0 - p 1 * (q ⬝ᵥ θ)| := by
        exact abs_sub_le _ _ _
      _ = |q 1| * |p ⬝ᵥ θ| + |p 1| * |q ⬝ᵥ θ| := by
        rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul]
      _ ≤ (|q 1| + |p 1|) * ε := by
        calc
          |q 1| * |p ⬝ᵥ θ| + |p 1| * |q ⬝ᵥ θ| ≤
              |q 1| * ε + |p 1| * ε := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hQ (abs_nonneg _))
          _ = (|q 1| + |p 1|) * ε := by ring
  have hbound1 :
      |det| * |θ 1| ≤ (|p 0| + |q 0|) * ε := by
    calc
      |det| * |θ 1| = |det * θ 1| := by rw [abs_mul]
      _ = |p 0 * (q ⬝ᵥ θ) - q 0 * (p ⬝ᵥ θ)| := by rw [hdet1]
      _ ≤ |p 0 * (q ⬝ᵥ θ) - 0| + |0 - q 0 * (p ⬝ᵥ θ)| := by
        exact abs_sub_le _ _ _
      _ = |p 0| * |q ⬝ᵥ θ| + |q 0| * |p ⬝ᵥ θ| := by
        rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul]
      _ ≤ (|p 0| + |q 0|) * ε := by
        calc
          |p 0| * |q ⬝ᵥ θ| + |q 0| * |p ⬝ᵥ θ| ≤
              |p 0| * ε + |q 0| * ε := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hQ (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
          _ = (|p 0| + |q 0|) * ε := by ring
  have hcoef0 : |q 1| + |p 1| ≤ K := by
    dsimp [K]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (q 0),
      abs_nonneg (q 1)]
  have hcoef1 : |p 0| + |q 0| ≤ K := by
    dsimp [K]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (q 0),
      abs_nonneg (q 1)]
  have hbound0' : |det| * |θ 0| < |det| / 2 := by
    exact lt_of_le_of_lt (le_trans hbound0
      (mul_le_mul_of_nonneg_right hcoef0 (le_of_lt hε))) hsmall'
  have hbound1' : |det| * |θ 1| < |det| / 2 := by
    exact lt_of_le_of_lt (le_trans hbound1
      (mul_le_mul_of_nonneg_right hcoef1 (le_of_lt hε))) hsmall'
  have hθ0 : |θ 0| < (1 : ℝ) / 2 := by
    have h := lt_of_mul_lt_mul_left hbound0' (le_of_lt hdetpos)
    nlinarith
  have hθ1 : |θ 1| < (1 : ℝ) / 2 := by
    have h := lt_of_mul_lt_mul_left hbound1' (le_of_lt hdetpos)
    nlinarith
  have hθsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    simpa [pow_two] using hθ
  have hθ0sq : θ 0 ^ 2 < (1 : ℝ) / 4 := by
    have hs := (sq_lt_sq₀ (abs_nonneg (θ 0))
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)).2 hθ0
    norm_num at hs ⊢
    exact hs
  have hθ1sq : θ 1 ^ 2 < (1 : ℝ) / 4 := by
    have hs := (sq_lt_sq₀ (abs_nonneg (θ 1))
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)).2 hθ1
    norm_num at hs ⊢
    exact hs
  nlinarith

lemma scratch_fin2_two_slab_eventually_empty
    {p q : Fin 2 → ℝ}
    (hdet : p 0 * q 1 - p 1 * q 0 ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ {ε : ℝ}, 0 < ε → ε < η →
      ∀ θ : Fin 2 → ℝ, θ ⬝ᵥ θ = 1 →
        ¬ (|p ⬝ᵥ θ| ≤ ε ∧ |q ⬝ᵥ θ| ≤ ε) := by
  let det : ℝ := p 0 * q 1 - p 1 * q 0
  let K : ℝ := 1 + |p 0| + |p 1| + |q 0| + |q 1|
  have hdetpos : 0 < |det| := abs_pos.mpr (by simpa [det] using hdet)
  have hKpos : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨|det| / (2 * K), by positivity, ?_⟩
  intro ε hε hεsmall θ hθ hslab
  apply scratch_fin2_no_small_slab hθ hdet hε
  · simpa [det, K] using hεsmall
  · exact hslab.1
  · exact hslab.2

lemma scratch_fin2_two_slab_integral_tendsto_zero
    {p q : Fin 2 → ℝ}
    (hdet : p 0 * q 1 - p 1 * q 0 ≠ 0)
    {G : (Fin 2 → ℝ) → ℝ} :
    Filter.Tendsto
      (fun ε : ℝ =>
        (1 / ε ^ 2) *
          ∫ θ : Fin 2 → ℝ,
            (if |p ⬝ᵥ θ| ≤ ε ∧ |q ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw 2))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨η, hη, hempty⟩ := scratch_fin2_two_slab_eventually_empty hdet
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have hsmall : ∀ᶠ ε in l, ε < η := by
    exact (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε in l, 0 < ε := self_mem_nhdsWithin
  have hzero : ∀ᶠ ε in l,
      (1 / ε ^ 2) *
          ∫ θ : Fin 2 → ℝ,
            (if |p ⬝ᵥ θ| ≤ ε ∧ |q ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw 2) = 0 := by
    filter_upwards [hpos, hsmall] with ε hε hεsmall
    have hint :
        (∫ θ : Fin 2 → ℝ,
          (if |p ⬝ᵥ θ| ≤ ε ∧ |q ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw 2)) = 0 := by
      calc
        (∫ θ : Fin 2 → ℝ,
          (if |p ⬝ᵥ θ| ≤ ε ∧ |q ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw 2)) = ∫ _θ : Fin 2 → ℝ, (0 : ℝ) ∂(sphereLaw 2) := by
              apply integral_congr_ae
              filter_upwards [ae_dotProduct_self_sphereLaw (n := 2) (by norm_num)]
                with θ hθ
              exact ite_eq_right (hempty hε hεsmall θ hθ)
         _ = 0 := integral_zero (Fin 2 → ℝ) ℝ
    rw [hint]
    ring
  change Tendsto (fun ε : ℝ =>
      (1 / ε ^ 2) *
        ∫ θ : Fin 2 → ℝ,
          (if |p ⬝ᵥ θ| ≤ ε ∧ |q ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw 2)) l (𝓝 0)
  exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0)).congr'
    (hzero.mono fun _ h => h.symm)

/-- In dimension two the signed limit for a fixed nonparallel source pair: the two-slab event is
eventually empty, so only the one-slab limit contributes. -/
lemma scratch_projectedHermite_signed_pair_limit_fin2
    {k : ℕ} {x y : Fin 2 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    let G : (Fin 2 → ℝ) → ℝ := fun θ =>
      ∑ I : Fin k → Fin 2,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
    let H₂ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun Q =>
      (Real.sqrt (2 * Real.pi) / radialNorm x) *
        ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ z : Fin 1 → ℝ, radialNorm z ∂(gaussianPi 1)) *
            MvPolynomial.eval
              (Q.transpose *ᵥ y)
              (equatorialProjectedHermiteSectionPolynomial (k := k)
                (Fin.last 1)
                (canonicalAxisVector (Fin.last 1) (radialNorm x))))
    ∃ Q₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsCoIsometry Q₂ ∧
        Q₂ *ᵥ Pi.single (Fin.last 1) (1 : ℝ) = normalizePi x ∧
      Tendsto
        (fun ε : ℝ =>
          (Real.pi / (2 * ε ^ 2)) *
              ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw 2) -
          (Real.sqrt (2 * Real.pi) / ε) *
              ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw 2) +
          ∫ θ, G θ ∂(sphereLaw 2))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (-H₂ Q₂ + ∫ θ, G θ ∂(sphereLaw 2))) := by
  let G : (Fin 2 → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin 2,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  let H₂ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun Q =>
    (Real.sqrt (2 * Real.pi) / radialNorm x) *
      ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
        (∫ z : Fin 1 → ℝ, radialNorm z ∂(gaussianPi 1)) *
          MvPolynomial.eval
            (Q.transpose *ᵥ y)
            (equatorialProjectedHermiteSectionPolynomial (k := k)
              (Fin.last 1)
              (canonicalAxisVector (Fin.last 1) (radialNorm x))))
  change ∃ Q₂ : Matrix (Fin 2) (Fin 2) ℝ,
    IsCoIsometry Q₂ ∧
      Q₂ *ᵥ Pi.single (Fin.last 1) (1 : ℝ) = normalizePi x ∧
    Tendsto
      (fun ε : ℝ =>
        (Real.pi / (2 * ε ^ 2)) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw 2) -
        (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw 2) +
        ∫ θ, G θ ∂(sphereLaw 2))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (-H₂ Q₂ + ∫ θ, G θ ∂(sphereLaw 2)))
  obtain ⟨Q₂, hQ₂, hQ₂x, hlim₂⟩ :=
    test_h2_section_limit (N := 1) (k := k) (by norm_num) hx (x := x) (y := y)
  have hxrad : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hyrad : radialNorm y • normalizePi y = y := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
  have hradx : 0 < radialNorm x :=
    Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hrady : 0 < radialNorm y :=
    Real.sqrt_pos.2 (dotProduct_self_pos hy)
  have hx0 : x 0 = radialNorm x * normalizePi x 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hxrad 0).symm
  have hx1 : x 1 = radialNorm x * normalizePi x 1 := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hxrad 1).symm
  have hy0 : y 0 = radialNorm y * normalizePi y 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hyrad 0).symm
  have hy1 : y 1 = radialNorm y * normalizePi y 1 := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hyrad 1).symm
  have hdetnorm := scratch_normalized_fin2_det_ne hx hy hxy
  have hdet : x 0 * y 1 - x 1 * y 0 ≠ 0 := by
    intro h
    have hprod :
        (radialNorm x * radialNorm y) *
            (normalizePi x 0 * normalizePi y 1 -
              normalizePi x 1 * normalizePi y 0) = 0 := by
      calc
        (radialNorm x * radialNorm y) *
              (normalizePi x 0 * normalizePi y 1 -
                normalizePi x 1 * normalizePi y 0) =
            x 0 * y 1 - x 1 * y 0 := by
              rw [hx0, hx1, hy0, hy1]
              ring
        _ = 0 := h
    exact hdetnorm ((mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (ne_of_gt hradx) (ne_of_gt hrady)))
  have hlimK :=
    scratch_fin2_two_slab_integral_tendsto_zero (p := x) (q := y) (G := G) hdet
  have hlim₁ :
      Tendsto
        (fun ε : ℝ =>
          (Real.pi / (2 * ε ^ 2)) *
            ∫ θ : Fin 2 → ℝ,
              (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw 2))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 0) := by
    have hscaled :
        Tendsto
          (fun ε : ℝ =>
            (Real.pi / 2) *
              ((1 / ε ^ 2) *
                ∫ θ : Fin 2 → ℝ,
                  (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
                    ∂(sphereLaw 2)))
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 0) := by
      simpa using Filter.Tendsto.const_mul (Real.pi / 2) hlimK
    exact hscaled.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      field_simp [ne_of_gt hε'])
  have hlim₂' :
      Tendsto
        (fun ε : ℝ =>
          (Real.sqrt (2 * Real.pi) / ε) *
            ∫ θ : Fin 2 → ℝ,
              (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw 2))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) (𝓝 (H₂ Q₂)) := by
    simpa [G, H₂] using hlim₂
  have hlim₀ :
      Tendsto (fun _ε : ℝ => ∫ θ : Fin 2 → ℝ, G θ ∂(sphereLaw 2))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 (∫ θ : Fin 2 → ℝ, G θ ∂(sphereLaw 2))) :=
    tendsto_const_nhds
  refine ⟨Q₂, hQ₂, hQ₂x, ?_⟩
  simpa only [zero_sub] using (hlim₁.sub hlim₂').add hlim₀

/-- For a bounded continuous `F`, `(1/ε) ∫_{|x_last| ≤ ε} F dγ` converges as `ε → 0⁺` to the
transverse Gaussian integral of `2 φ(0) F(y, 0)`, where `φ` is the standard normal density. The
bound on `F` gives an envelope independent of `ε`. -/
lemma scratch_tendsto_gaussian_coordinate_slab_integral
    {N : ℕ} {F : (Fin (N + 1) → ℝ) → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (hFb : ∀ x, ‖F x‖ ≤ C) :
    Filter.Tendsto
      (fun ε : ℝ =>
        (1 / ε) * ∫ x,
          (if |x (Fin.last N)| ≤ ε then F x else 0)
            ∂(gaussianPi (N + 1)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (∫ y,
        2 * F (Slice.HarmonicDecomp.extendLast y 0) *
          ProbabilityTheory.gaussianPDFReal 0 1 0
        ∂(gaussianPi N))) := by
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let Fε : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
    (1 / ε) * ∫ t,
      (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)
        ∂(gaussianReal 0 1)
  have hpath : Measurable
      (fun p : (Fin N → ℝ) × ℝ =>
        Slice.HarmonicDecomp.extendLast p.1 p.2) := by
    refine Measurable.of_eval (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simpa [Slice.HarmonicDecomp.extendLast_last] using
        (measurable_snd : Measurable (fun p : (Fin N → ℝ) × ℝ => p.2))
    · intro i
      have hi : Measurable (fun p : (Fin N → ℝ) × ℝ => p.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      simpa [Slice.HarmonicDecomp.extendLast_castSucc] using hi
  have hpair_meas : ∀ ε : ℝ, Measurable
      (fun p : (Fin N → ℝ) × ℝ =>
        if |p.2| ≤ ε then
          F (Slice.HarmonicDecomp.extendLast p.1 p.2) else 0) := by
    intro ε
    have hcond : MeasurableSet
        {p : (Fin N → ℝ) × ℝ | |p.2| ≤ ε} := by
      exact measurableSet_le (measurable_abs.comp measurable_snd) measurable_const
    exact Measurable.ite hcond (hF.measurable.comp hpath) measurable_const
  have hFmeas : ∀ ε : ℝ, AEStronglyMeasurable (Fε ε) (gaussianPi N) := by
    intro ε
    have hpair := (hpair_meas ε).aestronglyMeasurable
      (μ := (gaussianPi N).prod (gaussianReal 0 1))
    have hinner := hpair.integral_prod_right'
    have hscaled := hinner.const_mul (1 / ε)
    simpa [Fε, Function.comp_def] using hscaled
  have hinterval : ∀ {ε : ℝ}, 0 < ε → ∀ y : Fin N → ℝ,
      (∫ t,
        (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)
          ∂(gaussianReal 0 1)) =
        ∫ t in -ε..ε,
          F (Slice.HarmonicDecomp.extendLast y t) *
            ProbabilityTheory.gaussianPDFReal 0 1 t := by
    intro ε hε y
    let h : ℝ → ℝ := fun t =>
      F (Slice.HarmonicDecomp.extendLast y t) *
        ProbabilityTheory.gaussianPDFReal 0 1 t
    have hpdf :
        (∫ t, (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)
            ∂(gaussianReal 0 1)) =
          ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t *
            (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)
              ∂(volume) := by
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [smul_eq_mul]
    have hfun : (fun t : ℝ =>
        ProbabilityTheory.gaussianPDFReal 0 1 t *
          (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)) =
        (Set.Icc (-ε) ε).indicator h := by
      funext t
      by_cases ht : |t| ≤ ε
      · have hti : t ∈ Set.Icc (-ε) ε := (abs_le.mp ht)
        simp [h, ht, hti, mul_comm]
      · have hti : t ∉ Set.Icc (-ε) ε := by
          intro hti
          exact ht (abs_le.mpr hti)
        simp [h, ht, hti]
    calc
      (∫ t, (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)
          ∂(gaussianReal 0 1)) =
          ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t *
            (if |t| ≤ ε then F (Slice.HarmonicDecomp.extendLast y t) else 0)
              ∂(volume) := hpdf
      _ = ∫ t, (Set.Icc (-ε) ε).indicator h t := by rw [hfun]
      _ = ∫ t in Set.Icc (-ε) ε, h t := integral_indicator measurableSet_Icc
      _ = ∫ t in Set.Ioc (-ε) ε, h t := integral_Icc_eq_integral_Ioc
      _ = ∫ t in -ε..ε, h t := by
        rw [intervalIntegral.integral_of_le (a := -ε) (b := ε) (by linarith)]
      _ = ∫ t in -ε..ε,
          F (Slice.HarmonicDecomp.extendLast y t) *
            ProbabilityTheory.gaussianPDFReal 0 1 t := by rfl
  have hpoint : ∀ y : Fin N → ℝ,
      Filter.Tendsto (fun ε : ℝ => Fε ε y) l
        (𝓝 (2 * F (Slice.HarmonicDecomp.extendLast y 0) *
          ProbabilityTheory.gaussianPDFReal 0 1 0)) := by
    intro y
    let φ : ℝ → ℝ := fun t =>
      F (Slice.HarmonicDecomp.extendLast y t) *
        ProbabilityTheory.gaussianPDFReal 0 1 t
    have hφ : Continuous φ := by
      have hext : Continuous (fun t : ℝ =>
          Slice.HarmonicDecomp.extendLast y t) := by
        refine continuous_pi (fun j => ?_)
        refine Fin.lastCases ?_ ?_ j
        · convert (continuous_id : Continuous (id : ℝ → ℝ)) using 1
          ext t
          simp [Slice.HarmonicDecomp.extendLast]
        · intro i
          simpa [Slice.HarmonicDecomp.extendLast_castSucc] using
            (continuous_const : Continuous (fun _ : ℝ => y i))
      have hpdf : Continuous (fun t : ℝ =>
          ProbabilityTheory.gaussianPDFReal 0 1 t) := by
        unfold ProbabilityTheory.gaussianPDFReal
        continuity
      convert (hF.comp hext).mul hpdf using 1
      ext t
      rfl
    have ha0 : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ha_pos : ∀ᶠ ε in l, 0 < ε := by
      exact self_mem_nhdsWithin
    have haratio : Tendsto (fun ε : ℝ => ε / ε) l (𝓝 (1 : ℝ)) := by
      refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      field_simp [ne_of_gt hε']
    have hmain := tendsto_variable_symmetric_slab_integral_of_continuous
      (a := fun ε : ℝ => ε) (r := (1 : ℝ)) hφ ha0 ha_pos haratio
    have hmain' : Tendsto (fun ε : ℝ => (1 / ε) * ∫ t in -ε..ε, φ t) l
        (𝓝 (2 * F (Slice.HarmonicDecomp.extendLast y 0) *
          ProbabilityTheory.gaussianPDFReal 0 1 0)) := by
      simpa [l, φ, mul_assoc] using hmain
    refine hmain'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    dsimp [Fε, φ]
    rw [hinterval hε']
  have hbound : ∀ᶠ ε in l, ∀ᵐ y ∂(gaussianPi N),
      ‖Fε ε y‖ ≤ 2 * C * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hp0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [] with y
    dsimp [Fε]
    rw [hinterval hε y]
    let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hφ : ∀ t : ℝ,
        ‖F (Slice.HarmonicDecomp.extendLast y t) *
            ProbabilityTheory.gaussianPDFReal 0 1 t‖ ≤ C * p0 := by
      intro t
      rw [norm_mul]
      have hpdfnorm :
          ‖ProbabilityTheory.gaussianPDFReal 0 1 t‖ =
            ProbabilityTheory.gaussianPDFReal 0 1 t := by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)]
      rw [hpdfnorm]
      exact mul_le_mul (hFb _) (by
        simpa [p0] using gaussianPDFReal_standard_le_at_zero t)
        (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t) hC
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -ε) (b := ε) (C := C * p0)
      (f := fun t : ℝ => F (Slice.HarmonicDecomp.extendLast y t) *
        ProbabilityTheory.gaussianPDFReal 0 1 t) (by
          intro t ht
          exact hφ t)
    calc
      ‖(1 / ε) * ∫ t in -ε..ε,
          F (Slice.HarmonicDecomp.extendLast y t) *
            ProbabilityTheory.gaussianPDFReal 0 1 t‖ =
          (1 / ε) * ‖∫ t in -ε..ε,
            F (Slice.HarmonicDecomp.extendLast y t) *
              ProbabilityTheory.gaussianPDFReal 0 1 t‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]
      _ ≤ (1 / ε) * ((C * p0) * |ε - -ε|) := by
        exact mul_le_mul_of_nonneg_left hI (one_div_nonneg.mpr hε.le)
      _ = 2 * C * p0 := by
        have hε' : 0 < ε := hε
        have h2ε : 0 < 2 * ε := by positivity
        rw [show ε - -ε = 2 * ε by ring, abs_of_pos h2ε]
        field_simp [ne_of_gt hε']

  have hbound_int : Integrable
      (fun _ : Fin N → ℝ => 2 * C * (Real.sqrt (2 * Real.pi))⁻¹)
      (gaussianPi N) := integrable_const _
  have hlim : ∀ᵐ y ∂(gaussianPi N),
      Tendsto (fun ε : ℝ => Fε ε y) l
        (𝓝 (2 * F (Slice.HarmonicDecomp.extendLast y 0) *
          ProbabilityTheory.gaussianPDFReal 0 1 0)) := by
    exact Filter.Eventually.of_forall hpoint
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Fin N → ℝ => 2 * C * (Real.sqrt (2 * Real.pi))⁻¹)
    (by filter_upwards [] with ε; exact hFmeas ε)
    hbound hbound_int hlim
  have hslab_int : ∀ ε : ℝ, Integrable
      (fun x : Fin (N + 1) → ℝ =>
        if |x (Fin.last N)| ≤ ε then F x else 0)
      (gaussianPi (N + 1)) := by
    intro ε
    have hcoord : Measurable
        (fun x : Fin (N + 1) → ℝ => x (Fin.last N)) :=
      measurable_pi_apply (Fin.last N)
    have hcond : MeasurableSet
        {x : Fin (N + 1) → ℝ | |x (Fin.last N)| ≤ ε} := by
      exact measurableSet_le (measurable_abs.comp hcoord) measurable_const
    have hmeas : Measurable (fun x : Fin (N + 1) → ℝ =>
        if |x (Fin.last N)| ≤ ε then F x else 0) :=
      Measurable.ite hcond hF.measurable measurable_const
    refine (integrable_const C).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [] with x
    by_cases hx : |x (Fin.last N)| ≤ ε
    · simp [hx]
      exact hFb x
    · simp [hx, hC]
  have hEq : ∀ ε : ℝ,
      (1 / ε) * ∫ x,
          (if |x (Fin.last N)| ≤ ε then F x else 0)
            ∂(gaussianPi (N + 1)) =
        ∫ y, Fε ε y ∂(gaussianPi N) := by
    intro ε
    let H : (Fin (N + 1) → ℝ) → ℝ := fun x =>
      if |x (Fin.last N)| ≤ ε then F x else 0
    let φ : (Fin N → ℝ) × ℝ → Fin (N + 1) → ℝ :=
      (Gaussian.splitLast N).symm
    have hH : Integrable H (gaussianPi (N + 1)) := by
      simpa [H] using hslab_int ε
    have hmp : MeasurePreserving φ
        ((gaussianPi N).prod (gaussianReal 0 1))
        (gaussianPi (N + 1)) := by
      refine ⟨(Gaussian.splitLast N).symm.measurable, ?_⟩
      exact Gaussian.gaussianPi_map_splitLast_symm N
    have hmap : Integrable (H ∘ φ)
        ((gaussianPi N).prod (gaussianReal 0 1)) := by
      have hmeas : AEStronglyMeasurable H
          (((gaussianPi N).prod (gaussianReal 0 1)).map φ) := by
        rw [hmp.map_eq]
        exact hH.aestronglyMeasurable
      rw [← integrable_map_measure hmeas hmp.measurable.aemeasurable, hmp.map_eq]
      exact hH
    have hprod := integral_prod (H ∘ φ) hmap
    have hprod' :
        ∫ p, H (φ p) ∂((gaussianPi N).prod (gaussianReal 0 1)) =
          ∫ y, ∫ t, H (φ (y, t))
            ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
      simpa only [Function.comp_apply] using hprod
    calc
      (1 / ε) * ∫ x, H x ∂(gaussianPi (N + 1)) =
          (1 / ε) * ∫ p, H (φ p)
            ∂((gaussianPi N).prod (gaussianReal 0 1)) := by
        congr 1
        exact (hmp.integral_comp (Gaussian.splitLast N).symm.measurableEmbedding H).symm
      _ = (1 / ε) * ∫ y, ∫ t, H (φ (y, t))
          ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
        rw [hprod']
      _ = ∫ y, Fε ε y ∂(gaussianPi N) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [Fε, H, φ]
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        simp [Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases]
  refine hDCT.congr' ?_
  filter_upwards [] with ε
  exact (hEq ε).symm

/-- A factorized form of the coordinate slab limit, for the coefficient in which the projected
Hermite factor does not depend on the normal coordinate: that factor stays outside the shrinking
one-dimensional average. Only the spherical source factor needs to be bounded; the transverse
factor need only be Gaussian-integrable. -/
lemma scratch_tendsto_gaussian_split_slab_integral_factorized
    {N : ℕ} (hN : 0 < N)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G)
    {H : (Fin N → ℝ) → ℝ} (hH : Measurable H)
    (hHint : Integrable H (gaussianPi N)) :
    Tendsto
      (fun ε : ℝ =>
        ∫ y, H y * ((1 / ε) * ∫ t,
          (if |t| ≤ ε then
            G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
            ∂(gaussianReal 0 1)) ∂(gaussianPi N))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (∫ y, H y *
        (2 * G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
          gaussianPDFReal 0 1 0) ∂(gaussianPi N))) := by
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  let l : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  let A : ℝ → (Fin N → ℝ) → ℝ := fun ε y =>
    (1 / ε) * ∫ t,
      (if |t| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
        ∂(gaussianReal 0 1)
  let F : ℝ → (Fin N → ℝ) → ℝ := fun ε y => H y * A ε y
  let L : (Fin N → ℝ) → ℝ := fun y => H y *
    (2 * G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
      gaussianPDFReal 0 1 0)
  have hpath : Measurable
      (fun p : (Fin N → ℝ) × ℝ =>
        Slice.HarmonicDecomp.extendLast p.1 p.2) := by
    refine Measurable.of_eval (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simpa [Slice.HarmonicDecomp.extendLast_last] using
        (measurable_snd : Measurable (fun p : (Fin N → ℝ) × ℝ => p.2))
    · intro i
      have hi : Measurable (fun p : (Fin N → ℝ) × ℝ => p.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      simpa [Slice.HarmonicDecomp.extendLast_castSucc] using hi
  have hpair_meas : ∀ ε : ℝ, Measurable
      (fun p : (Fin N → ℝ) × ℝ =>
        if |p.2| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2)) else 0) := by
    intro ε
    have hcond : MeasurableSet {p : (Fin N → ℝ) × ℝ | |p.2| ≤ ε} :=
      measurableSet_le (measurable_abs.comp measurable_snd) measurable_const
    exact Measurable.ite hcond
      (hG.measurable.comp (measurable_normalizePi.comp hpath)) measurable_const
  have hAmeas : ∀ ε : ℝ, AEStronglyMeasurable (A ε) (gaussianPi N) := by
    intro ε
    have hpair := (hpair_meas ε).aestronglyMeasurable
      (μ := (gaussianPi N).prod (gaussianReal 0 1))
    have hinner := hpair.integral_prod_right'
    simpa [A, Function.comp_def] using hinner.const_mul (1 / ε)
  have hFmeas : ∀ ε : ℝ, AEStronglyMeasurable (F ε) (gaussianPi N) := by
    intro ε
    exact hH.aestronglyMeasurable.mul (hAmeas ε)
  have hinterval : ∀ {ε : ℝ}, 0 < ε → ∀ y : Fin N → ℝ,
      (∫ t,
        (if |t| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
          ∂(gaussianReal 0 1)) =
        ∫ t in -ε..ε,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t := by
    intro ε hε y
    let φ : ℝ → ℝ := fun t =>
      G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
        gaussianPDFReal 0 1 t
    have hpdf :
        (∫ t, (if |t| ≤ ε then
            G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
            ∂(gaussianReal 0 1)) =
          ∫ t, gaussianPDFReal 0 1 t *
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0) := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      congr 1
    have hfun : (fun t : ℝ => gaussianPDFReal 0 1 t *
        (if |t| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)) =
        (Set.Icc (-ε) ε).indicator φ := by
      funext t
      by_cases ht : |t| ≤ ε
      · have hti : t ∈ Set.Icc (-ε) ε := abs_le.mp ht
        simp [φ, ht, hti, mul_comm]
      · have hti : t ∉ Set.Icc (-ε) ε := by
          intro hti
          exact ht (abs_le.mpr hti)
        simp [φ, ht, hti]
    calc
      (∫ t, (if |t| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
          ∂(gaussianReal 0 1)) =
          ∫ t, gaussianPDFReal 0 1 t *
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0) := hpdf
      _ = ∫ t, (Set.Icc (-ε) ε).indicator φ t := by rw [hfun]
      _ = ∫ t in Set.Icc (-ε) ε, φ t :=
        integral_indicator measurableSet_Icc
      _ = ∫ t in Set.Ioc (-ε) ε, φ t := integral_Icc_eq_integral_Ioc
      _ = ∫ t in -ε..ε, φ t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫ t in -ε..ε,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t := by rfl
  have hAlim : ∀ᵐ y ∂(gaussianPi N),
      Tendsto (fun ε => A ε y) l
        (𝓝 (2 * G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
          gaussianPDFReal 0 1 0)) := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    let φ : ℝ → ℝ := fun t =>
      G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
        gaussianPDFReal 0 1 t
    have hφ : Continuous φ := by
      have hnorm := continuous_normalize_extendLast hy
      have hpdf : Continuous (fun t : ℝ => gaussianPDFReal 0 1 t) := by
        unfold gaussianPDFReal
        continuity
      exact (hG.comp hnorm).mul hpdf
    have ha0 : Tendsto (fun ε : ℝ => ε) l (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hapos : ∀ᶠ ε in l, 0 < ε := self_mem_nhdsWithin
    have haratio : Tendsto (fun ε : ℝ => ε / ε) l (𝓝 (1 : ℝ)) := by
      refine (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) l (𝓝 1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      field_simp [ne_of_gt hε']
    have hmain := tendsto_variable_symmetric_slab_integral_of_continuous
      (a := fun ε : ℝ => ε) (r := (1 : ℝ)) hφ ha0 hapos haratio
    have hmain' : Tendsto
        (fun ε : ℝ => (1 / ε) * ∫ t in -ε..ε, φ t) l
        (𝓝 (2 * G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
          gaussianPDFReal 0 1 0)) := by
      simpa [φ, mul_assoc] using hmain
    refine hmain'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp [A, φ]
    rw [hinterval hε]
  have hFlim : ∀ᵐ y ∂(gaussianPi N),
      Tendsto (fun ε => F ε y) l (𝓝 (L y)) := by
    filter_upwards [hAlim] with y hy
    exact hy.const_mul (H y)
  have hAbound : ∀ᶠ ε in l, ∀ᵐ y ∂(gaussianPi N),
      ‖A ε y‖ ≤ 2 * C * (Real.sqrt (2 * Real.pi))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    filter_upwards [] with y
    dsimp [A]
    rw [hinterval hε' y]
    let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hp0 : 0 ≤ p0 := by
      dsimp [p0]
      positivity
    have hφ : ∀ t : ℝ,
        ‖G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t‖ ≤ C * p0 := by
      intro t
      have hpdfnorm : ‖gaussianPDFReal 0 1 t‖ = gaussianPDFReal 0 1 t := by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      rw [norm_mul, hpdfnorm]
      exact mul_le_mul (hGb _) (by
        simpa [p0] using gaussianPDFReal_standard_le_at_zero t)
        (gaussianPDFReal_nonneg 0 1 t) hC
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -ε) (b := ε) (C := C * p0)
      (f := fun t : ℝ =>
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t) (fun t ht => hφ t)
    calc
      ‖(1 / ε) * ∫ t in -ε..ε,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t‖ =
          (1 / ε) * ‖∫ t in -ε..ε,
            G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
              gaussianPDFReal 0 1 t‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]
      _ ≤ (1 / ε) * ((C * p0) * |ε - -ε|) :=
        mul_le_mul_of_nonneg_left hI (one_div_nonneg.mpr hε'.le)
      _ = 2 * C * p0 := by
        have h2ε : 0 < 2 * ε := by positivity
        rw [show ε - -ε = 2 * ε by ring, abs_of_pos h2ε]
        field_simp [ne_of_gt hε']
      _ = 2 * C * (Real.sqrt (2 * Real.pi))⁻¹ := by rfl
  let B : (Fin N → ℝ) → ℝ := fun y =>
    (2 * C * (Real.sqrt (2 * Real.pi))⁻¹) * ‖H y‖
  have hBint : Integrable B (gaussianPi N) := by
    exact hHint.norm.const_mul (2 * C * (Real.sqrt (2 * Real.pi))⁻¹)
  have hFbound : ∀ᶠ ε in l, ∀ᵐ y ∂(gaussianPi N), ‖F ε y‖ ≤ B y := by
    filter_upwards [hAbound] with ε hε
    filter_upwards [hε] with y hy
    dsimp [F, B]
    rw [abs_mul]
    calc
      |H y| * |A ε y| ≤
          |H y| * (2 * C * (Real.sqrt (2 * Real.pi))⁻¹) :=
        mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _ = 2 * C * (Real.sqrt (2 * Real.pi))⁻¹ * |H y| := by ring
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    B (by filter_upwards [] with ε; exact hFmeas ε) hFbound hBint hFlim
  simpa [F, A, L, l] using hDCT

/-- The projected Hermite entry with the last coordinate set to zero is Gaussian-integrable on the
transverse space; splitting the Hermite multi-index at its last coordinate shows it is a
polynomial. -/
lemma scratch_integrable_projectedHermite_extendLast_zero
    {N k : ℕ} (I : Fin k → Fin (N + 1)) :
    Integrable
      (fun y : Fin N → ℝ =>
        applyTensor
          (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
          (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I)
      (gaussianPi N) := by
  classical
  unfold applyTensor
  apply integrable_finsetSum
  intro J hJ
  apply Integrable.mul_const
  let α : Fin (N + 1) → ℕ := multIdx J
  let β : Fin N → ℕ := fun i => α i.castSucc
  let c : ℝ := Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α (Fin.last N)))
  have heq :
      (fun y : Fin N → ℝ =>
        hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0) J) =
      (fun y => Gaussian.hermiteMulti β y * c) := by
    funext y
    change Gaussian.hermiteMulti α (Slice.HarmonicDecomp.extendLast y 0) =
      Gaussian.hermiteMulti β y * c
    unfold Gaussian.hermiteMulti
    rw [Fin.prod_univ_castSucc]
    simp [β, c, Slice.HarmonicDecomp.extendLast_castSucc,
      Slice.HarmonicDecomp.extendLast_last]
  rw [heq]
  have hint : Integrable (Gaussian.hermiteMulti β) (gaussianPi N) :=
    (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi β).integrable (by norm_num)
  exact hint.mul_const c

/-- Projection orthogonal to the last axis removes the last coordinate before the Hermite tensor is
evaluated. This is the coefficient-level use of equation (15) of the paper; it avoids a
dominated-convergence argument with polynomial growth on the slab. -/
lemma scratch_projectedHermite_extendLast_fiber
    {N k : ℕ} (y : Fin N → ℝ) (t : ℝ) (I : Fin k → Fin (N + 1)) :
    applyTensor
        (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
        (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y t)) I =
      applyTensor
        (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
        (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I := by
  have hleaf := congrFun
    (applyTensor_hermiteTensorEntry_projPerp (k := k)
      (dotProduct_self_single_one (Fin.last N))
      (Slice.HarmonicDecomp.extendLast y t)) I
  rw [← hleaf]
  congr 3
  rw [projPerpMatrix_single_mulVec]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Slice.HarmonicDecomp.extendLast_last]
  · simp [Slice.HarmonicDecomp.extendLast_castSucc]

/-- For a continuous spherical source, the normalized Gaussian slab coefficient in the
coordinate-normal frame converges to the transverse Gaussian coefficient. The normalization is
`sqrt (2π) / (2ε)`: the density at zero cancels it in the two-sided one-dimensional slab
limit. -/
lemma scratch_tendsto_projectedHermite_gaussian_coordinate_slab
    {N k : ℕ} (hN : 0 < N)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G)
    (I : Fin k → Fin (N + 1)) :
    Tendsto
      (fun ε : ℝ =>
        (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x (Fin.last N)| ≤ ε then
            G (normalizePi x) *
              applyTensor
                (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
                (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi (N + 1)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (∫ y,
        G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
          applyTensor
            (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
            (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I
        ∂(gaussianPi N))) := by
  classical
  let pmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ))
  let H : (Fin N → ℝ) → ℝ := fun y =>
    applyTensor pmat
      (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I
  have hext0 : Measurable
      (fun y : Fin N → ℝ => Slice.HarmonicDecomp.extendLast y 0) := by
    refine Measurable.of_eval (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simp [Slice.HarmonicDecomp.extendLast_last]
    · intro i
      simpa [Slice.HarmonicDecomp.extendLast_castSucc] using
        (measurable_pi_apply i : Measurable (fun y : Fin N → ℝ => y i))
  have hHmeas : Measurable H := by
    dsimp [H, pmat]
    unfold applyTensor
    apply Finset.measurable_sum
    intro J hJ
    exact ((measurable_hermiteTensorEntry J).comp hext0).mul measurable_const
  have hHint : Integrable H (gaussianPi N) := by
    simpa [H, pmat] using
      (scratch_integrable_projectedHermite_extendLast_zero I)
  have hlim := scratch_tendsto_gaussian_split_slab_integral_factorized
    hN hG hHmeas hHint
  have hpdf : gaussianPDFReal 0 1 0 =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Gaussian.gaussianPDFReal_standard_eq]
    norm_num
  have hlim' := hlim.const_mul (Real.sqrt (2 * Real.pi) / 2)
  have htarget :
      (Real.sqrt (2 * Real.pi) / 2) *
          (∫ y, H y *
            (2 * G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
              gaussianPDFReal 0 1 0) ∂(gaussianPi N)) =
        ∫ y, G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) * H y
          ∂(gaussianPi N) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hpdf]
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp [ne_of_gt hsqrt]
  rw [htarget] at hlim'
  have hEq : ∀ ε : ℝ,
      (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x (Fin.last N)| ≤ ε then
            G (normalizePi x) * applyTensor pmat (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi (N + 1)) =
        (Real.sqrt (2 * Real.pi) / 2) *
          ∫ y, H y * ((1 / ε) * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
              ∂(gaussianReal 0 1)) ∂(gaussianPi N) := by
    intro ε
    let S : (Fin (N + 1) → ℝ) → ℝ := fun x =>
      if |x (Fin.last N)| ≤ ε then
        G (normalizePi x) * applyTensor pmat (hermiteTensorEntry x) I
      else 0
    have hKint : Integrable
        (fun x : Fin (N + 1) → ℝ =>
          applyTensor pmat (hermiteTensorEntry x) I)
        (gaussianPi (N + 1)) := by
      unfold applyTensor
      apply integrable_finsetSum
      intro J hJ
      exact
        ((Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx J)).integrable
          (by norm_num)).mul_const _
    obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
    have hGKint : Integrable
        (fun x : Fin (N + 1) → ℝ =>
          G (normalizePi x) * applyTensor pmat (hermiteTensorEntry x) I)
        (gaussianPi (N + 1)) := by
      exact hKint.bdd_mul
        (hG.measurable.comp measurable_normalizePi).aestronglyMeasurable
        (ae_of_all _ hGb)
    have hSmeas : Measurable S := by
      have hcond : MeasurableSet
          {x : Fin (N + 1) → ℝ | |x (Fin.last N)| ≤ ε} :=
        measurableSet_le
          (measurable_abs.comp (measurable_pi_apply (Fin.last N))) measurable_const
      exact Measurable.ite hcond
        ((hG.measurable.comp measurable_normalizePi).mul
          (by
            unfold applyTensor
            apply Finset.measurable_sum
            intro J hJ
            exact (measurable_hermiteTensorEntry J).mul measurable_const))
        measurable_const
    have hSint : Integrable S (gaussianPi (N + 1)) := by
      apply hGKint.mono hSmeas.aestronglyMeasurable
      filter_upwards [] with x
      by_cases hx : |x (Fin.last N)| ≤ ε
      · simp [S, hx]
      · simp only [S, hx, ite_false, norm_zero]
        exact norm_nonneg _
    let φ : (Fin N → ℝ) × ℝ → Fin (N + 1) → ℝ :=
      (Gaussian.splitLast N).symm
    have hmp : MeasurePreserving φ
        ((gaussianPi N).prod (gaussianReal 0 1))
        (gaussianPi (N + 1)) :=
      ⟨(Gaussian.splitLast N).symm.measurable,
        Gaussian.gaussianPi_map_splitLast_symm N⟩
    have hmap : Integrable (S ∘ φ)
        ((gaussianPi N).prod (gaussianReal 0 1)) := by
      have hmeas : AEStronglyMeasurable S
          (((gaussianPi N).prod (gaussianReal 0 1)).map φ) := by
        rw [hmp.map_eq]
        exact hSint.aestronglyMeasurable
      rw [← integrable_map_measure hmeas hmp.measurable.aemeasurable, hmp.map_eq]
      exact hSint
    have hprod := integral_prod (S ∘ φ) hmap
    have hprod' :
        ∫ p, S (φ p) ∂((gaussianPi N).prod (gaussianReal 0 1)) =
          ∫ y, ∫ t, S (Slice.HarmonicDecomp.extendLast y t)
            ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
      simpa [Function.comp_apply, φ, Gaussian.splitLast] using hprod
    have hreindex :
        ∫ x, S x ∂(gaussianPi (N + 1)) =
          ∫ y, ∫ t, S (Slice.HarmonicDecomp.extendLast y t)
            ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
      calc
        ∫ x, S x ∂(gaussianPi (N + 1)) =
            ∫ p, S (φ p)
              ∂((gaussianPi N).prod (gaussianReal 0 1)) := by
          exact (hmp.integral_comp
            (Gaussian.splitLast N).symm.measurableEmbedding S).symm
        _ = _ := hprod'
    rw [hreindex]
    have hinner : ∀ y : Fin N → ℝ,
        (∫ t, S (Slice.HarmonicDecomp.extendLast y t)
            ∂(gaussianReal 0 1)) =
          H y * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
              ∂(gaussianReal 0 1) := by
      intro y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [S, H, pmat]
      rw [Slice.HarmonicDecomp.extendLast_last]
      by_cases ht : |t| ≤ ε
      · simp only [ht, ite_true]
        rw [scratch_projectedHermite_extendLast_fiber y t I]
        ring
      · simp [ht]
    simp only [hinner]
    calc
      (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ y, H y * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
              ∂(gaussianReal 0 1) ∂(gaussianPi N) =
        ∫ y, (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          (H y * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
              ∂(gaussianReal 0 1)) ∂(gaussianPi N) := by
          rw [integral_const_mul]
      _ = ∫ y, (Real.sqrt (2 * Real.pi) / 2) *
          (H y * ((1 / ε) * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
              ∂(gaussianReal 0 1))) ∂(gaussianPi N) := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring
      _ = (Real.sqrt (2 * Real.pi) / 2) *
          ∫ y, H y * ((1 / ε) * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
              ∂(gaussianReal 0 1)) ∂(gaussianPi N) := by
          rw [integral_const_mul]
  refine hlim'.congr' ?_
  filter_upwards [] with ε
  exact (hEq ε).symm

/-- A bound on each projected-Hermite slab coefficient independent of the slab width, from the same
normal-coordinate factorization. This is the domination input for passing the finite tensor sum
through the spherical integral. -/
lemma scratch_abs_projectedHermite_gaussian_coordinate_slab_le
    {N k : ℕ}
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G)
    {C : ℝ} (hC : 0 ≤ C)
    (hGb : ∀ x, ‖G (normalizePi x)‖ ≤ C)
    (I : Fin k → Fin (N + 1)) {ε : ℝ} (hε : 0 < ε) :
    |(Real.sqrt (2 * Real.pi) / (2 * ε)) *
        ∫ x, (if |x (Fin.last N)| ≤ ε then
          G (normalizePi x) *
            applyTensor
              (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
              (hermiteTensorEntry x) I
        else 0) ∂(gaussianPi (N + 1))| ≤
      C * ∫ y : Fin N → ℝ,
        |applyTensor
          (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
          (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I|
        ∂(gaussianPi N) := by
  classical
  let pmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ))
  let H : (Fin N → ℝ) → ℝ := fun y =>
    applyTensor pmat
      (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I
  let A : (Fin N → ℝ) → ℝ := fun y =>
    (1 / ε) * ∫ t,
      (if |t| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
        ∂(gaussianReal 0 1)
  have hHint : Integrable H (gaussianPi N) := by
    dsimp [H, pmat]
    unfold applyTensor
    apply integrable_finsetSum
    intro J hJ
    apply Integrable.mul_const
    let α : Fin (N + 1) → ℕ := multIdx J
    let β : Fin N → ℕ := fun i => α i.castSucc
    let c : ℝ := Polynomial.aeval (0 : ℝ)
      (Polynomial.hermite (α (Fin.last N)))
    have heq :
        (fun y : Fin N → ℝ =>
          hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0) J) =
        (fun y => Gaussian.hermiteMulti β y * c) := by
      funext y
      change Gaussian.hermiteMulti α (Slice.HarmonicDecomp.extendLast y 0) =
        Gaussian.hermiteMulti β y * c
      unfold Gaussian.hermiteMulti
      rw [Fin.prod_univ_castSucc]
      simp [β, c, Slice.HarmonicDecomp.extendLast_castSucc,
        Slice.HarmonicDecomp.extendLast_last]
    rw [heq]
    exact ((Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi β).integrable
      (by norm_num)).mul_const c
  have hfiber (y : Fin N → ℝ) (t : ℝ) :
      applyTensor pmat
          (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y t)) I =
        H y := by
    have hleaf := congrFun
      (applyTensor_hermiteTensorEntry_projPerp (k := k)
        (dotProduct_self_single_one (Fin.last N))
        (Slice.HarmonicDecomp.extendLast y t)) I
    rw [← hleaf]
    dsimp [H, pmat]
    congr 3
    rw [projPerpMatrix_single_mulVec]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Slice.HarmonicDecomp.extendLast_last]
    · simp [Slice.HarmonicDecomp.extendLast_castSucc]
  have hpath : Measurable (fun p : (Fin N → ℝ) × ℝ =>
      Slice.HarmonicDecomp.extendLast p.1 p.2) := by
    refine Measurable.of_eval (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simpa [Slice.HarmonicDecomp.extendLast_last] using
        (measurable_snd : Measurable (fun p : (Fin N → ℝ) × ℝ => p.2))
    · intro i
      have hi : Measurable (fun p : (Fin N → ℝ) × ℝ => p.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      simpa [Slice.HarmonicDecomp.extendLast_castSucc] using hi
  have hpair : Measurable (fun p : (Fin N → ℝ) × ℝ =>
      if |p.2| ≤ ε then
        G (normalizePi (Slice.HarmonicDecomp.extendLast p.1 p.2)) else 0) := by
    have hcond : MeasurableSet
        {p : (Fin N → ℝ) × ℝ | |p.2| ≤ ε} :=
      measurableSet_le (measurable_abs.comp measurable_snd) measurable_const
    exact Measurable.ite hcond
      (hG.measurable.comp (measurable_normalizePi.comp hpath)) measurable_const
  have hAmeas : AEStronglyMeasurable A (gaussianPi N) := by
    have hpair' := hpair.aestronglyMeasurable
      (μ := (gaussianPi N).prod (gaussianReal 0 1))
    have hinner := hpair'.integral_prod_right'
    have hscaled := hinner.const_mul (1 / ε)
    simpa [A, Function.comp_def] using hscaled
  have hinterval (y : Fin N → ℝ) :
      (∫ t,
        (if |t| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
          ∂(gaussianReal 0 1)) =
        ∫ t in -ε..ε,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t := by
    let q : ℝ → ℝ := fun t =>
      G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
        gaussianPDFReal 0 1 t
    have hpdf :
        (∫ t, (if |t| ≤ ε then
            G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
            ∂(gaussianReal 0 1)) =
          ∫ t, gaussianPDFReal 0 1 t *
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
            ∂volume := by
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [smul_eq_mul]
    have hfun : (fun t : ℝ => gaussianPDFReal 0 1 t *
        (if |t| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)) =
        (Set.Icc (-ε) ε).indicator q := by
      funext t
      by_cases ht : |t| ≤ ε
      · have hti : t ∈ Set.Icc (-ε) ε := abs_le.mp ht
        simp [q, ht, hti, mul_comm]
      · have hti : t ∉ Set.Icc (-ε) ε := by
          intro hti
          exact ht (abs_le.mpr hti)
        simp [q, ht, hti]
    calc
      (∫ t, (if |t| ≤ ε then
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
          ∂(gaussianReal 0 1)) =
          ∫ t, gaussianPDFReal 0 1 t *
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
            ∂volume := hpdf
      _ = ∫ t, (Set.Icc (-ε) ε).indicator q t := by rw [hfun]
      _ = ∫ t in Set.Icc (-ε) ε, q t :=
        integral_indicator measurableSet_Icc
      _ = ∫ t in Set.Ioc (-ε) ε, q t := integral_Icc_eq_integral_Ioc
      _ = ∫ t in -ε..ε, q t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫ t in -ε..ε,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t := by rfl
  have hAbound (y : Fin N → ℝ) :
      |A y| ≤ 2 * C * (Real.sqrt (2 * Real.pi))⁻¹ := by
    dsimp [A]
    rw [hinterval y]
    let p0 : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hq : ∀ t : ℝ,
        ‖G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t‖ ≤ C * p0 := by
      intro t
      rw [norm_mul]
      have hpdfnorm : ‖gaussianPDFReal 0 1 t‖ = gaussianPDFReal 0 1 t := by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      rw [hpdfnorm]
      exact mul_le_mul (hGb _) (by
        simpa [p0] using gaussianPDFReal_standard_le_at_zero t)
        (gaussianPDFReal_nonneg 0 1 t) hC
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -ε) (b := ε) (C := C * p0)
      (f := fun t : ℝ =>
        G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
          gaussianPDFReal 0 1 t) (fun t ht => hq t)
    have h2ε : 0 < 2 * ε := by positivity
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hε)]
    calc
      (1 / ε) * |∫ t in -ε..ε,
          G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) *
            gaussianPDFReal 0 1 t| ≤
          (1 / ε) * ((C * p0) * |ε - -ε|) :=
        mul_le_mul_of_nonneg_left hI (one_div_nonneg.mpr hε.le)
      _ = 2 * C * p0 := by
        rw [show ε - -ε = 2 * ε by ring, abs_of_pos h2ε]
        field_simp [ne_of_gt hε]
  have hHAint : Integrable (fun y => H y * A y) (gaussianPi N) := by
    simpa only [mul_comm] using
      hHint.bdd_mul hAmeas (ae_of_all _ fun y => by
        simpa [Real.norm_eq_abs] using hAbound y)
  have hsourceInt : Integrable (fun x : Fin (N + 1) → ℝ =>
      if |x (Fin.last N)| ≤ ε then
        G (normalizePi x) * applyTensor pmat (hermiteTensorEntry x) I
      else 0) (gaussianPi (N + 1)) := by
    have hKint : Integrable (fun x : Fin (N + 1) → ℝ =>
        applyTensor pmat (hermiteTensorEntry x) I) (gaussianPi (N + 1)) := by
      unfold applyTensor
      apply integrable_finsetSum
      intro J hJ
      exact
        ((Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx J)).integrable
          (by norm_num)).mul_const _
    have hprod := hKint.bdd_mul
      (hG.measurable.comp measurable_normalizePi).aestronglyMeasurable
      (ae_of_all _ hGb)
    have hcoord : Measurable (fun x : Fin (N + 1) → ℝ => x (Fin.last N)) :=
      measurable_pi_apply (Fin.last N)
    have hcond : MeasurableSet
        {x : Fin (N + 1) → ℝ | |x (Fin.last N)| ≤ ε} :=
      measurableSet_le (measurable_abs.comp hcoord) measurable_const
    apply hprod.mono
      (Measurable.ite hcond
        ((hG.measurable.comp measurable_normalizePi).mul
          (by
            unfold applyTensor
            apply Finset.measurable_sum
            intro J hJ
            exact (measurable_hermiteTensorEntry J).mul measurable_const))
        measurable_const).aestronglyMeasurable
    filter_upwards [] with x
    by_cases hx : |x (Fin.last N)| ≤ ε
    · simp [hx]
    · simp only [hx, ite_false, norm_zero]
      exact norm_nonneg _
  have hfactor :
      (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x (Fin.last N)| ≤ ε then
            G (normalizePi x) * applyTensor pmat (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi (N + 1)) =
        (Real.sqrt (2 * Real.pi) / 2) *
          ∫ y, H y * A y ∂(gaussianPi N) := by
    let S : (Fin (N + 1) → ℝ) → ℝ := fun x =>
      if |x (Fin.last N)| ≤ ε then
        G (normalizePi x) * applyTensor pmat (hermiteTensorEntry x) I
      else 0
    let φ : (Fin N → ℝ) × ℝ → Fin (N + 1) → ℝ :=
      (Gaussian.splitLast N).symm
    have hmp : MeasurePreserving φ
        ((gaussianPi N).prod (gaussianReal 0 1))
        (gaussianPi (N + 1)) :=
      ⟨(Gaussian.splitLast N).symm.measurable,
        Gaussian.gaussianPi_map_splitLast_symm N⟩
    have hS : Integrable S (gaussianPi (N + 1)) := by
      simpa [S] using hsourceInt
    have hmap : Integrable (S ∘ φ)
        ((gaussianPi N).prod (gaussianReal 0 1)) := by
      have hmeas : AEStronglyMeasurable S
          (((gaussianPi N).prod (gaussianReal 0 1)).map φ) := by
        rw [hmp.map_eq]
        exact hS.aestronglyMeasurable
      rw [← integrable_map_measure hmeas hmp.measurable.aemeasurable,
        hmp.map_eq]
      exact hS
    have hprod := integral_prod (S ∘ φ) hmap
    have hreindex :
        (∫ x, S x ∂(gaussianPi (N + 1))) =
          ∫ y, ∫ t, S (Slice.HarmonicDecomp.extendLast y t)
            ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
      calc
        (∫ x, S x ∂(gaussianPi (N + 1))) =
            ∫ p, S (φ p)
              ∂((gaussianPi N).prod (gaussianReal 0 1)) := by
          exact (hmp.integral_comp
            (Gaussian.splitLast N).symm.measurableEmbedding S).symm
        _ = _ := by
          simpa [Function.comp_apply, φ, Gaussian.splitLast] using hprod
    rw [hreindex]
    have hinner (y : Fin N → ℝ) :
        (∫ t, S (Slice.HarmonicDecomp.extendLast y t)
            ∂(gaussianReal 0 1)) =
          H y * ∫ t,
            (if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0)
            ∂(gaussianReal 0 1) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp [S, H, pmat]
      rw [Slice.HarmonicDecomp.extendLast_last]
      by_cases ht : |t| ≤ ε
      · simp only [ht, ite_true]
        rw [hfiber y t]
        ring
      · simp [ht]
    simp only [hinner]
    calc
      (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ y, H y *
            (∫ t, if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0
              ∂(gaussianReal 0 1)) ∂(gaussianPi N) =
        ∫ y, (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          (H y *
            (∫ t, if |t| ≤ ε then
              G (normalizePi (Slice.HarmonicDecomp.extendLast y t)) else 0
              ∂(gaussianReal 0 1))) ∂(gaussianPi N) := by
        rw [integral_const_mul]
      _ = ∫ y, (Real.sqrt (2 * Real.pi) / 2) *
          (H y * A y) ∂(gaussianPi N) := by
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [A]
        field_simp [ne_of_gt hε]
      _ = (Real.sqrt (2 * Real.pi) / 2) *
          ∫ y, H y * A y ∂(gaussianPi N) := by
        rw [integral_const_mul]
  have hmajorant : Integrable
      (fun y : Fin N → ℝ =>
        (2 * C * (Real.sqrt (2 * Real.pi))⁻¹) * |H y|)
      (gaussianPi N) :=
    hHint.norm.const_mul _
  have hnorm :
      |∫ y, H y * A y ∂(gaussianPi N)| ≤
        ∫ y, (2 * C * (Real.sqrt (2 * Real.pi))⁻¹) * |H y|
          ∂(gaussianPi N) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hmajorant
    filter_upwards [] with y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hAbound y) (abs_nonneg (H y))
  rw [hfactor, abs_mul, abs_of_pos (by positivity :
    0 < Real.sqrt (2 * Real.pi) / 2)]
  calc
    (Real.sqrt (2 * Real.pi) / 2) *
        |∫ y, H y * A y ∂(gaussianPi N)| ≤
      (Real.sqrt (2 * Real.pi) / 2) *
        ∫ y, (2 * C * (Real.sqrt (2 * Real.pi))⁻¹) * |H y|
          ∂(gaussianPi N) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = C * ∫ y, |H y| ∂(gaussianPi N) := by
      rw [integral_const_mul]
      have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp
    _ = C * ∫ y : Fin N → ℝ,
        |applyTensor
          (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
          (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I|
          ∂(gaussianPi N) := by rfl

/-- A Hermite monomial remains Gaussian-integrable after one coordinate is set to zero; used for
the hyperplane barycenter `barycenterHyperplane`. -/
lemma scratch_integrable_hermiteMulti_update_axis_zero
    {n : ℕ} (l : Fin n) (α : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ =>
      Gaussian.hermiteMulti α (Function.update x l 0)) (gaussianPi n) := by
  let α' : Fin n → ℕ := Function.update α l 0
  let c : ℝ := Polynomial.aeval (0 : ℝ) (Polynomial.hermite (α l))
  have hprod (x : Fin n → ℝ) :
      Gaussian.hermiteMulti α' x =
        ∏ i ∈ Finset.univ.erase l,
          Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
    dsimp [α']
    unfold Gaussian.hermiteMulti
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    simp [Function.update]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_erase] at hi
    simp [hi.1]
  have heq : (fun x : Fin n → ℝ =>
      Gaussian.hermiteMulti α (Function.update x l 0)) =
      (fun x => c * Gaussian.hermiteMulti α' x) := by
    funext x
    rw [hermiteMulti_update_eq l x α 0]
    dsimp [c]
    rw [hprod]
  rw [heq]
  have hint : Integrable (Gaussian.hermiteMulti α') (gaussianPi n) :=
    (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi α').integrable (by norm_num)
  exact hint.const_mul c

/-- Setting the last coordinate of a standard Gaussian vector to zero leaves the
`N`-dimensional transverse Gaussian integral. This connects the slab limit above to
`gaussianHyperplane`. -/
lemma scratch_integral_update_last_zero_eq_extendLast_zero
    {N : ℕ} {F : (Fin (N + 1) → ℝ) → ℝ}
    (hFint : Integrable
      (fun x => F (Function.update x (Fin.last N) 0))
      (gaussianPi (N + 1))) :
    (∫ x, F (Function.update x (Fin.last N) 0) ∂(gaussianPi (N + 1))) =
      ∫ y, F (Slice.HarmonicDecomp.extendLast y 0) ∂(gaussianPi N) := by
  let Q : (Fin (N + 1) → ℝ) → ℝ := fun x =>
    F (Function.update x (Fin.last N) 0)
  let φ : (Fin N → ℝ) × ℝ → Fin (N + 1) → ℝ :=
    (Gaussian.splitLast N).symm
  have hmp : MeasurePreserving φ
      ((gaussianPi N).prod (gaussianReal 0 1))
      (gaussianPi (N + 1)) :=
    ⟨(Gaussian.splitLast N).symm.measurable,
      Gaussian.gaussianPi_map_splitLast_symm N⟩
  have hmap : Integrable (Q ∘ φ)
      ((gaussianPi N).prod (gaussianReal 0 1)) := by
    have hmeas : AEStronglyMeasurable Q
        (((gaussianPi N).prod (gaussianReal 0 1)).map φ) := by
      rw [hmp.map_eq]
      exact hFint.aestronglyMeasurable
    rw [← integrable_map_measure hmeas hmp.measurable.aemeasurable, hmp.map_eq]
    exact hFint
  have hprod := integral_prod (Q ∘ φ) hmap
  calc
    (∫ x, F (Function.update x (Fin.last N) 0)
        ∂(gaussianPi (N + 1))) =
      ∫ p, Q (φ p) ∂((gaussianPi N).prod (gaussianReal 0 1)) := by
        exact (hmp.integral_comp
          (Gaussian.splitLast N).symm.measurableEmbedding Q).symm
    _ = ∫ y, ∫ t, Q (φ (y, t))
          ∂(gaussianReal 0 1) ∂(gaussianPi N) := by
        simpa only [Function.comp_apply] using hprod
    _ = ∫ y, F (Slice.HarmonicDecomp.extendLast y 0) ∂(gaussianPi N) := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hupd : ∀ t : ℝ,
          Function.update (Slice.HarmonicDecomp.extendLast y t) (Fin.last N) 0 =
            Slice.HarmonicDecomp.extendLast y 0 := by
        intro t
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Slice.HarmonicDecomp.extendLast_last]
        · simp [Slice.HarmonicDecomp.extendLast_castSucc]
      simp [Q, φ, Gaussian.splitLast, hupd]

/-- The transverse coefficient produced by the coordinate slab limit is the projected hyperplane
barycenter, so the slab calculation and the paper's definition give the same coefficient. -/
lemma scratch_applyTensor_barycenterHyperplane_normalized_continuous_single
    {N k : ℕ} {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G)
    (I : Fin k → Fin (N + 1)) :
    applyTensor
        (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
        (barycenterHyperplane k (Pi.single (Fin.last N) (1 : ℝ))
          (fun x => G (normalizePi x))) I =
      ∫ y, G (normalizePi (Slice.HarmonicDecomp.extendLast y 0)) *
        applyTensor
          (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
          (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I
        ∂(gaussianPi N) := by
  classical
  let e : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (1 : ℝ)
  let pmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := projPerpMatrix e
  let f : (Fin (N + 1) → ℝ) → ℝ := fun x => G (normalizePi x)
  have hf : Measurable f := hG.measurable.comp measurable_normalizePi
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hupdate : Measurable
      (fun x : Fin (N + 1) → ℝ =>
        Function.update x (Fin.last N) 0) := by
    refine Measurable.of_eval (fun i => ?_)
    by_cases hi : i = Fin.last N
    · subst i
      simp [Function.update]
    · simpa [Function.update_of_ne hi] using
        (measurable_pi_apply i :
          Measurable (fun x : Fin (N + 1) → ℝ => x i))
  have hfP : ∀ α : Fin (N + 1) → ℕ,
      Integrable (fun x => restrictPerp e f x *
        Gaussian.hermiteMulti α (pmat *ᵥ x)) (gaussianPi (N + 1)) := by
    intro α
    have hbase := scratch_integrable_hermiteMulti_update_axis_zero
      (Fin.last N) α
    have hmul := hbase.bdd_mul
      ((hf.comp hupdate).aestronglyMeasurable)
      (ae_of_all _ (fun x => hGb (Function.update x (Fin.last N) 0)))
    simpa [restrictPerp, f, pmat, e, projPerpMatrix_single_mulVec] using hmul
  rw [applyTensor_barycenterHyperplane_apply pmat e hf hfP I]
  let F : (Fin (N + 1) → ℝ) → ℝ := fun x =>
    f x * applyTensor pmat (hermiteTensorEntry x) I
  have hPint : Integrable
      (fun x : Fin (N + 1) → ℝ =>
        applyTensor pmat
          (hermiteTensorEntry (Function.update x (Fin.last N) 0)) I)
      (gaussianPi (N + 1)) := by
    unfold applyTensor
    apply integrable_finsetSum
    intro J hJ
    exact
      (scratch_integrable_hermiteMulti_update_axis_zero
        (Fin.last N) (multIdx J)).mul_const _
  have hFint : Integrable
      (fun x : Fin (N + 1) → ℝ =>
        F (Function.update x (Fin.last N) 0))
      (gaussianPi (N + 1)) := by
    have hmul := hPint.bdd_mul
      ((hf.comp hupdate).aestronglyMeasurable)
      (ae_of_all _ (fun x => hGb (Function.update x (Fin.last N) 0)))
    simpa [F] using hmul
  have hreindex :=
    scratch_integral_update_last_zero_eq_extendLast_zero hFint
  simpa [F, f, pmat, e, restrictPerp, projPerpMatrix_single_mulVec] using hreindex

/-- The coordinate form of the coefficient limit, with the transverse integral written as the
projected hyperplane barycenter. -/
lemma scratch_tendsto_projectedHermite_gaussian_coordinate_slab_barycenter
    {N k : ℕ} (hN : 0 < N)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G)
    (I : Fin k → Fin (N + 1)) :
    Tendsto
      (fun ε : ℝ =>
        (Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x (Fin.last N)| ≤ ε then
            G (normalizePi x) *
              applyTensor
                (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
                (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi (N + 1)))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (applyTensor
        (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
        (barycenterHyperplane k (Pi.single (Fin.last N) (1 : ℝ))
          (fun x => G (normalizePi x))) I)) := by
  rw [scratch_applyTensor_barycenterHyperplane_normalized_continuous_single hG I]
  exact scratch_tendsto_projectedHermite_gaussian_coordinate_slab hN hG I

/-- The squared coefficients, summed over the full tensor index, converge to the squared projected
hyperplane barycenter (a step in the proof of Proposition 6.2.1). -/
lemma scratch_tendsto_sum_sq_projectedHermite_gaussian_coordinate_slab_barycenter
    {N k : ℕ} (hN : 0 < N)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        ∑ I : Fin k → Fin (N + 1),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
            ∫ x, (if |x (Fin.last N)| ≤ ε then
              G (normalizePi x) *
                applyTensor
                  (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
                  (hermiteTensorEntry x) I
            else 0) ∂(gaussianPi (N + 1))) ^ 2)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (∑ I : Fin k → Fin (N + 1),
        (applyTensor
          (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
          (barycenterHyperplane k (Pi.single (Fin.last N) (1 : ℝ))
            (fun x => G (normalizePi x))) I) ^ 2)) := by
  apply tendsto_finsetSum
  intro I hI
  exact
    (scratch_tendsto_projectedHermite_gaussian_coordinate_slab_barycenter
      hN hG I).pow 2

/-- Subtracting the projected barycenter after the slab limit gives the coordinate-normal defect
`hsNormSqDefect`. The subtraction is done at coefficient level and the square formed
afterwards. -/
lemma scratch_tendsto_sum_sq_projectedHermite_gaussian_coordinate_slab_defect
    {N k : ℕ} (hN : 0 < N)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        ∑ I : Fin k → Fin (N + 1),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x (Fin.last N)| ≤ ε then
                G (normalizePi x) *
                  applyTensor
                    (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
                    (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi (N + 1)) -
            applyTensor
              (projPerpMatrix (Pi.single (Fin.last N) (1 : ℝ)))
              (barycenter k (fun x => G (normalizePi x))) I) ^ 2)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝 (hsNormSqDefect k (fun x => G (normalizePi x))
        (Pi.single (Fin.last N) (1 : ℝ)))) := by
  unfold hsNormSqDefect
  apply tendsto_finsetSum
  intro I hI
  exact
    ((scratch_tendsto_projectedHermite_gaussian_coordinate_slab_barycenter
      hN hG I).sub tendsto_const_nhds).pow 2

/-- Covariance of the projected Hermite coefficient tensor under an orthogonal `Q`, as a tensor
identity. -/
lemma scratch_projectedHermite_mulVec_covariant
    {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (θ x : Fin n → ℝ) :
    applyTensor (projPerpMatrix (Q *ᵥ θ))
        (hermiteTensorEntry (k := k) (Q *ᵥ x)) =
      applyTensor Q.transpose
        (applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x)) := by
  have hconj :
      Q * projPerpMatrix θ * Q.transpose =
        projPerpMatrix (Q *ᵥ θ) := by
    simpa [Matrix.transpose_transpose] using
      (transpose_mul_projPerpMatrix_mul
        (Q := Q.transpose) (isCoIsometry_transpose hQ) θ)
  have hmat :
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
        projPerpMatrix θ * Q.transpose := by
    calc
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
          Q.transpose * (Q * projPerpMatrix θ * Q.transpose) := by rw [hconj]
      _ = (Q.transpose * Q) * projPerpMatrix θ * Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = projPerpMatrix θ * Q.transpose := by
        rw [mul_eq_one_comm.1 hQ, Matrix.one_mul]
  rw [hermiteTensorEntry_mulVec_transpose hQ x]
  rw [applyTensor_comp]
  rw [hmat]
  rw [← applyTensor_comp]

/-- Rotating a finite Gaussian slab rotates its projected-Hermite coefficient tensor by `Qᵀ`. The
source and the normal are transported together, and the finite tensor sum is moved through the
integral once its Gaussian integrability is established. -/
lemma scratch_normalized_slab_coefficient_mulVec
    {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (θ : Fin n → ℝ) {G : (Fin n → ℝ) → ℝ} (hG : Continuous G)
    (ε : ℝ) :
    (fun I : Fin k → Fin n =>
      (Real.sqrt (2 * Real.pi) / (2 * ε)) *
        ∫ x, (if |x ⬝ᵥ (Q *ᵥ θ)| ≤ ε then
          G (normalizePi x) *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry x) I
        else 0) ∂(gaussianPi n)) =
      applyTensor Q.transpose
        (fun J : Fin k → Fin n =>
          (Real.sqrt (2 * Real.pi) / (2 * ε)) *
            ∫ y, (if |y ⬝ᵥ θ| ≤ ε then
              G (Q *ᵥ normalizePi y) *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry y) J
            else 0) ∂(gaussianPi n)) := by
  classical
  let c : ℝ := Real.sqrt (2 * Real.pi) / (2 * ε)
  let T : (Fin n → ℝ) → (Fin k → Fin n) → ℝ := fun y =>
    applyTensor (projPerpMatrix θ) (hermiteTensorEntry y)
  let V : (Fin k → Fin n) → (Fin n → ℝ) → ℝ := fun J y =>
    if |y ⬝ᵥ θ| ≤ ε then G (Q *ᵥ normalizePi y) * T y J else 0
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hdotmeas : Measurable (fun y : Fin n → ℝ => y ⬝ᵥ θ) :=
    measurable_dotProduct_right θ
  have hcond : MeasurableSet {y : Fin n → ℝ | |y ⬝ᵥ θ| ≤ ε} :=
    measurableSet_le (measurable_abs.comp hdotmeas) measurable_const
  have hTmeas (J : Fin k → Fin n) : Measurable (fun y => T y J) := by
    dsimp [T]
    unfold applyTensor
    apply Finset.measurable_sum
    intro L hL
    exact (measurable_hermiteTensorEntry L).mul measurable_const
  have hTint (J : Fin k → Fin n) :
      Integrable (fun y => T y J) (gaussianPi n) := by
    dsimp [T]
    unfold applyTensor
    apply integrable_finsetSum
    intro L hL
    exact
      ((Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx L)).integrable
        (by norm_num)).mul_const _
  have hsourceMeas : Measurable (fun y : Fin n → ℝ =>
      G (Q *ᵥ normalizePi y)) :=
    hG.measurable.comp ((measurable_mulVec Q).comp measurable_normalizePi)
  have hVmeas (J : Fin k → Fin n) : Measurable (V J) :=
    Measurable.ite hcond (hsourceMeas.mul (hTmeas J)) measurable_const
  have hVint (J : Fin k → Fin n) : Integrable (V J) (gaussianPi n) := by
    have hprod := (hTint J).bdd_mul hsourceMeas.aestronglyMeasurable
      (ae_of_all _ (fun y => by
        rw [← normalizePi_mulVec hQ y]
        exact hGb (Q *ᵥ y)))
    apply hprod.mono (hVmeas J).aestronglyMeasurable
    filter_upwards [] with y
    by_cases hy : |y ⬝ᵥ θ| ≤ ε
    · simp [V, hy]
    · simp only [V, hy, ite_false, norm_zero]
      exact norm_nonneg _
  funext I
  let F : (Fin n → ℝ) → ℝ := fun x =>
    if |x ⬝ᵥ (Q *ᵥ θ)| ≤ ε then
      G (normalizePi x) *
        applyTensor (projPerpMatrix (Q *ᵥ θ)) (hermiteTensorEntry x) I
    else 0
  have hFmeas : Measurable F := by
    have hdot : Measurable (fun x : Fin n → ℝ => x ⬝ᵥ (Q *ᵥ θ)) :=
      measurable_dotProduct_right (Q *ᵥ θ)
    have hs : MeasurableSet
        {x : Fin n → ℝ | |x ⬝ᵥ (Q *ᵥ θ)| ≤ ε} :=
      measurableSet_le (measurable_abs.comp hdot) measurable_const
    exact Measurable.ite hs
      ((hG.measurable.comp measurable_normalizePi).mul
        (by
          unfold applyTensor
          apply Finset.measurable_sum
          intro L hL
          exact (measurable_hermiteTensorEntry L).mul measurable_const))
      measurable_const
  have hrot := integral_comp_mulVec hQ F hFmeas.aestronglyMeasurable
  have hrewrite :
      (∫ x, F x ∂(gaussianPi n)) =
        ∫ y, (if |y ⬝ᵥ θ| ≤ ε then
          G (Q *ᵥ normalizePi y) * applyTensor Q.transpose (T y) I
        else 0) ∂(gaussianPi n) := by
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with y
    have hdot :
        (Q *ᵥ y) ⬝ᵥ (Q *ᵥ θ) = y ⬝ᵥ θ :=
      dotProduct_mulVec_mulVec hQ y θ
    have hnorm := normalizePi_mulVec hQ y
    have hproj := congrFun (scratch_projectedHermite_mulVec_covariant
      (k := k) hQ θ y) I
    by_cases hy : |y ⬝ᵥ θ| ≤ ε
    · simp [F, hdot, hnorm, hy, T, hproj]
    · simp [F, hdot, hy]
  change c * ∫ x, F x ∂(gaussianPi n) = _
  rw [hrewrite]
  have hsumfun :
      (fun y : Fin n → ℝ =>
        (if |y ⬝ᵥ θ| ≤ ε then
          G (Q *ᵥ normalizePi y) * applyTensor Q.transpose (T y) I else 0)) =
      (fun y => ∑ J : Fin k → Fin n,
        V J y * ∏ j : Fin k, Q.transpose (J j) (I j)) := by
    funext y
    by_cases hy : |y ⬝ᵥ θ| ≤ ε
    · simp only [hy, ite_true, V]
      rw [applyTensor, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      ring
    · simp [hy, V]
  rw [hsumfun]
  rw [integral_finsetSum (Finset.univ : Finset (Fin k → Fin n))]
  · rw [Finset.mul_sum]
    unfold applyTensor
    apply Finset.sum_congr rfl
    intro J hJ
    rw [integral_mul_const]
    change c * ((∫ a, V J a ∂(gaussianPi n)) *
        ∏ j : Fin k, Q.transpose (J j) (I j)) =
      (c * ∫ y, V J y ∂(gaussianPi n)) *
        ∏ j : Fin k, Q.transpose (J j) (I j)
    ring
  · intro J hJ
    exact (hVint J).mul_const _

/-- The projected barycenter has the same tensor covariance as the finite slab coefficient. -/
lemma scratch_projected_barycenter_normalized_mulVec
    {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (θ : Fin n → ℝ) {G : (Fin n → ℝ) → ℝ} (hG : Continuous G) :
    applyTensor (projPerpMatrix (Q *ᵥ θ))
        (barycenter k (fun x => G (normalizePi x))) =
      applyTensor Q.transpose
        (applyTensor (projPerpMatrix θ)
          (barycenter k (fun y => G (Q *ᵥ normalizePi y)))) := by
  classical
  let f₀ : (Fin n → ℝ) → ℝ := fun y => G (Q *ᵥ normalizePi y)
  have hf₀ : Measurable f₀ :=
    hG.measurable.comp ((measurable_mulVec Q).comp measurable_normalizePi)
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hfull : ∀ α : Fin n → ℕ,
      Integrable (fun y => f₀ y * Gaussian.hermiteMulti (n := n) α y) (gaussianPi n) := by
    intro α
    have hbase :=
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi α).integrable (by norm_num)
    have hmul := hbase.bdd_mul hf₀.aestronglyMeasurable
      (ae_of_all _ (fun y => by
        dsimp [f₀]
        rw [← normalizePi_mulVec hQ y]
        exact hGb (Q *ᵥ y)))
    simpa [mul_comm] using hmul
  have hsource :
      (fun x : Fin n → ℝ => f₀ (Q.transpose *ᵥ x)) =
        (fun x => G (normalizePi x)) := by
    funext x
    dsimp [f₀]
    rw [normalizePi_mulVec (isCoIsometry_transpose hQ),
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hbary :
      barycenter k (fun x : Fin n → ℝ => G (normalizePi x)) =
        applyTensor Q.transpose (barycenter k f₀) := by
    rw [← hsource]
    funext I
    rw [barycenter_comp_transpose_mulVec hQ hf₀ hfull I]
    simp [applyTensor, Matrix.transpose_apply]
  have hproj :
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
        projPerpMatrix θ * Q.transpose := by
    have hconj :
        Q * projPerpMatrix θ * Q.transpose =
          projPerpMatrix (Q *ᵥ θ) := by
      exact transpose_mul_projPerpMatrix_mul
        (isCoIsometry_transpose hQ) θ
    calc
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
          Q.transpose * (Q * projPerpMatrix θ * Q.transpose) := by rw [hconj]
      _ = (Q.transpose * Q) * projPerpMatrix θ * Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = projPerpMatrix θ * Q.transpose := by
        rw [mul_eq_one_comm.1 hQ, Matrix.one_mul]
  rw [hbary, applyTensor_comp, applyTensor_comp, hproj]

/-- Simultaneous rotation preserves the squared finite-slab defect. Coefficient and barycenter are
transported before subtraction, and invariance of the tensor norm is applied afterwards. -/
lemma scratch_normalized_slab_defect_sum_sq_mulVec
    {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (θ : Fin n → ℝ) {G : (Fin n → ℝ) → ℝ} (hG : Continuous G)
    (ε : ℝ) :
    (∑ I : Fin k → Fin n,
      ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x ⬝ᵥ (Q *ᵥ θ)| ≤ ε then
            G (normalizePi x) *
              applyTensor (projPerpMatrix (Q *ᵥ θ))
                (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi n) -
        applyTensor (projPerpMatrix (Q *ᵥ θ))
          (barycenter k (fun x => G (normalizePi x))) I) ^ 2) =
      ∑ I : Fin k → Fin n,
        ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
            ∫ y, (if |y ⬝ᵥ θ| ≤ ε then
              G (Q *ᵥ normalizePi y) *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry y) I
            else 0) ∂(gaussianPi n) -
          applyTensor (projPerpMatrix θ)
            (barycenter k (fun y => G (Q *ᵥ normalizePi y))) I) ^ 2 := by
  classical
  let Sθ : (Fin k → Fin n) → ℝ := fun I =>
    (Real.sqrt (2 * Real.pi) / (2 * ε)) *
      ∫ x, (if |x ⬝ᵥ (Q *ᵥ θ)| ≤ ε then
        G (normalizePi x) *
          applyTensor (projPerpMatrix (Q *ᵥ θ))
            (hermiteTensorEntry x) I
      else 0) ∂(gaussianPi n)
  let S₀ : (Fin k → Fin n) → ℝ := fun I =>
    (Real.sqrt (2 * Real.pi) / (2 * ε)) *
      ∫ y, (if |y ⬝ᵥ θ| ≤ ε then
        G (Q *ᵥ normalizePi y) *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
      else 0) ∂(gaussianPi n)
  let Bθ : (Fin k → Fin n) → ℝ :=
    applyTensor (projPerpMatrix (Q *ᵥ θ))
      (barycenter k (fun x => G (normalizePi x)))
  let B₀ : (Fin k → Fin n) → ℝ :=
    applyTensor (projPerpMatrix θ)
      (barycenter k (fun y => G (Q *ᵥ normalizePi y)))
  have hS : Sθ = applyTensor Q.transpose S₀ := by
    simpa [Sθ, S₀] using
      (scratch_normalized_slab_coefficient_mulVec
        (k := k) hQ θ hG ε)
  have hB : Bθ = applyTensor Q.transpose B₀ := by
    simpa [Bθ, B₀] using
      (scratch_projected_barycenter_normalized_mulVec
        (k := k) hQ θ hG)
  let T : (Fin k → Fin n) → ℝ := fun I => S₀ I - B₀ I
  have hlin (U V : (Fin k → Fin n) → ℝ) :
      (fun I => applyTensor Q.transpose U I - applyTensor Q.transpose V I) =
        applyTensor Q.transpose (fun I => U I - V I) := by
    funext I
    simp only [applyTensor]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    ring
  have hdef : (fun I => Sθ I - Bθ I) = applyTensor Q.transpose T := by
    rw [hS, hB]
    exact hlin S₀ B₀
  change (∑ I, (Sθ I - Bθ I) ^ 2) = ∑ I, (S₀ I - B₀ I) ^ 2
  calc
    (∑ I, (Sθ I - Bθ I) ^ 2) =
        ∑ I, (applyTensor Q.transpose T I) ^ 2 := by
      apply Finset.sum_congr rfl
      intro I hI
      exact congrArg (fun z : ℝ => z ^ 2) (congrFun hdef I)
    _ = ∑ I, (T I) ^ 2 := norm_sq_applyTensor_transpose hQ T
    _ = ∑ I, (S₀ I - B₀ I) ^ 2 := by rfl

/-- The slab-to-hyperplane limit of Proposition 6.2.1 for a bounded continuous source and an
arbitrary unit normal, obtained from the coordinate case by orthogonal transport of the finite
defect tensor. -/
lemma scratch_tendsto_sum_sq_projectedHermite_gaussian_slab_defect
    {N k : ℕ} (hN : 0 < N)
    {θ : Fin (N + 1) → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) :
    Tendsto
      (fun ε : ℝ =>
        ∑ I : Fin k → Fin (N + 1),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                G (normalizePi x) *
                  applyTensor (projPerpMatrix θ)
                    (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi (N + 1)) -
            applyTensor (projPerpMatrix θ)
              (barycenter k (fun x => G (normalizePi x))) I) ^ 2)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (hsNormSqDefect k (fun x => G (normalizePi x)) θ)) := by
  classical
  let e : Fin (N + 1) → ℝ := Pi.single (Fin.last N) (1 : ℝ)
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact dotProduct_self_single_one (Fin.last N)
  obtain ⟨Q, hQ, hQe⟩ := exists_rotation_map hθ he
  let G₀ : (Fin (N + 1) → ℝ) → ℝ := fun y => G (Q *ᵥ y)
  have hmulVec : Continuous (fun y : Fin (N + 1) → ℝ => Q *ᵥ y) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (continuous_apply j))
  have hG₀ : Continuous G₀ := hG.comp hmulVec
  have hcoord :=
    scratch_tendsto_sum_sq_projectedHermite_gaussian_coordinate_slab_defect
      (k := k) hN hG₀
  have hfinite :
      (fun ε : ℝ =>
        ∑ I : Fin k → Fin (N + 1),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ y, (if |y (Fin.last N)| ≤ ε then
                G₀ (normalizePi y) *
                  applyTensor (projPerpMatrix e)
                    (hermiteTensorEntry y) I
              else 0) ∂(gaussianPi (N + 1)) -
            applyTensor (projPerpMatrix e)
              (barycenter k (fun y => G₀ (normalizePi y))) I) ^ 2) =
        (fun ε : ℝ =>
          ∑ I : Fin k → Fin (N + 1),
            ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
                ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                  G (normalizePi x) *
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry x) I
                else 0) ∂(gaussianPi (N + 1)) -
              applyTensor (projPerpMatrix θ)
                (barycenter k (fun x => G (normalizePi x))) I) ^ 2) := by
    funext ε
    simpa [G₀, e, hQe, dotProduct_single_one] using
      (scratch_normalized_slab_defect_sum_sq_mulVec
        (k := k) hQ e hG ε).symm
  let f₀ : (Fin (N + 1) → ℝ) → ℝ := fun y => G₀ (normalizePi y)
  have hf₀ : Measurable f₀ := hG₀.measurable.comp measurable_normalizePi
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG₀
  have hfull : ∀ α : Fin (N + 1) → ℕ,
      Integrable (fun y => f₀ y * Gaussian.hermiteMulti α y)
        (gaussianPi (N + 1)) := by
    intro α
    have hbase :=
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi α).integrable (by norm_num)
    have hmul := hbase.bdd_mul hf₀.aestronglyMeasurable
      (ae_of_all _ (fun y => hGb y))
    simpa [mul_comm] using hmul
  have hupdate : Measurable
      (fun y : Fin (N + 1) → ℝ =>
        Function.update y (Fin.last N) 0) := by
    refine Measurable.of_eval (fun i => ?_)
    by_cases hi : i = Fin.last N
    · subst i
      simp [Function.update]
    · simpa [Function.update_of_ne hi] using
        (measurable_pi_apply i :
          Measurable (fun y : Fin (N + 1) → ℝ => y i))
  have hplane : ∀ I : Fin k → Fin (N + 1),
      Integrable (fun y => f₀ y * hermiteTensorEntry y I)
        (gaussianHyperplane e) := by
    intro I
    have hfunMeas : Measurable
        (fun y => f₀ y * hermiteTensorEntry y I) :=
      hf₀.mul (measurable_hermiteTensorEntry I)
    dsimp [e]
    rw [gaussianHyperplane_single (Fin.last N)]
    apply (integrable_map_measure hfunMeas.aestronglyMeasurable
      hupdate.aemeasurable).2
    have hentry := integrable_hermiteTensorEntry_update_axis (Fin.last N) I
    have hsourceMeas : Measurable
        (fun y => f₀ (Function.update y (Fin.last N) 0)) :=
      hf₀.comp hupdate
    have hmul := hentry.bdd_mul hsourceMeas.aestronglyMeasurable
      (ae_of_all _ (fun y => hGb (Function.update y (Fin.last N) 0)))
    simpa [Function.comp_def] using hmul
  have hsource :
      (fun x : Fin (N + 1) → ℝ => f₀ (Q.transpose *ᵥ x)) =
        (fun x => G (normalizePi x)) := by
    funext x
    dsimp [f₀, G₀]
    rw [normalizePi_mulVec (isCoIsometry_transpose hQ),
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have htarget :=
    hsNormSqDefect_comp_transpose_mulVec
      (k := k) hQ hf₀ hfull hplane
  rw [hsource, hQe] at htarget
  have htransport := hcoord.congr' (Filter.Eventually.of_forall
    (fun ε => congrFun hfinite ε))
  rw [← htarget] at htransport
  simpa [G₀, f₀, e] using htransport

/-- For fixed sources, the projected-Hermite kernel is integrable over the sphere, by
Cauchy–Schwarz over the full tensor followed by contraction of the projection. -/
lemma scratch_integrable_projectedHermite_sphere_kernel
    {n k : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    Integrable
      (fun θ : Fin n → ℝ =>
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I)
      (sphereLaw n) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_projectedHermiteKernel_le k
  apply integrable_of_ae_bound
    (measurable_projectedHermiteKernel_integrand x y)
    (C := C *
      Real.sqrt (((∑ i : Fin n, x i ^ 2) + n) ^ k) *
      Real.sqrt (((∑ i : Fin n, y i ^ 2) + n) ^ k))
  filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
  rw [Real.norm_eq_abs]
  exact hbound (projPerpMatrix θ) x y (transpose_projPerpMatrix θ)
    (projPerpMatrix_mul_self hθ)

/-- The source-level coefficient difference whose square is the finite-slab defect in
Proposition 6.2.1: the normalized slab-restricted term minus the unrestricted term. -/
def gaussianFiniteSlabSourceDefect {n k : ℕ}
    (f : (Fin n → ℝ) → ℝ) (ε : ℝ) (θ : Fin n → ℝ)
    (I : Fin k → Fin n) (x : Fin n → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) / (2 * ε)) *
      (if |x ⬝ᵥ θ| ≤ ε then
        f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
      else 0) -
    f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I

lemma scratch_gaussian_finite_slab_defect_integrable_and_fubini
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    let finiteDefect := fun θ : Fin n → ℝ =>
        ∑ I : Fin k → Fin n,
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi n) -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
    let finiteSource := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∫ θ, ∑ I : Fin k → Fin n,
        gaussianFiniteSlabSourceDefect f ε θ I p.1 *
          gaussianFiniteSlabSourceDefect f ε θ I p.2
        ∂(sphereLaw n)
    Integrable finiteDefect (sphereLaw n) ∧
      Integrable finiteSource ((gaussianPi n).prod (gaussianPi n)) ∧
        (∫ θ, finiteDefect θ ∂(sphereLaw n)) =
          ∫ x, ∫ y, ∫ θ,
            ∑ I : Fin k → Fin n,
              gaussianFiniteSlabSourceDefect f ε θ I x *
                gaussianFiniteSlabSourceDefect f ε θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  dsimp only
  let c : ℝ := Real.sqrt (2 * Real.pi) / (2 * ε)
  let p : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I x =>
      f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
  let d : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I x => c * (if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0) - p θ I x
  have hfull : ∀ α : Fin n → ℕ,
      Integrable (fun x => f x * Gaussian.hermiteMulti α x) (gaussianPi n) := by
    intro α
    exact hf.integrable_mul
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi α)
  have hpint (θ : Fin n → ℝ) (I : Fin k → Fin n) :
      Integrable (p θ I) (gaussianPi n) := by
    dsimp [p]
    unfold applyTensor
    have hsum : Integrable
        (fun x => ∑ J : Fin k → Fin n,
          f x * (hermiteTensorEntry x J *
            ∏ j : Fin k, projPerpMatrix θ (J j) (I j)))
        (gaussianPi n) := by
      apply integrable_finsetSum
      intro J hJ
      simpa [hermiteTensorEntry, mul_assoc] using
        (hfull (multIdx J)).mul_const
          (∏ j : Fin k, projPerpMatrix θ (J j) (I j))
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hslabint (θ : Fin n → ℝ) (I : Fin k → Fin n) :
      Integrable (fun x => if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0)
        (gaussianPi n) := by
    have hdot : Measurable (fun x : Fin n → ℝ => x ⬝ᵥ θ) :=
      measurable_dotProduct_right θ
    have hs : MeasurableSet {x : Fin n → ℝ | |x ⬝ᵥ θ| ≤ ε} :=
      measurableSet_le (measurable_abs.comp hdot) measurable_const
    have hpmeas : Measurable (p θ I) := by
      dsimp [p]
      apply hfmeas.mul
      unfold applyTensor
      apply Finset.measurable_sum
      intro J hJ
      exact (measurable_hermiteTensorEntry J).mul
        (Finset.measurable_prod _ (fun j hj => measurable_const))
    apply (hpint θ I).mono
      (Measurable.ite hs hpmeas measurable_const).aestronglyMeasurable
    filter_upwards [] with x
    by_cases hx : |x ⬝ᵥ θ| ≤ ε
    · simp [hx]
    · simp [hx]
  have hdint (θ : Fin n → ℝ) (I : Fin k → Fin n) :
      Integrable (d θ I) (gaussianPi n) := by
    exact ((hslabint θ I).const_mul c).sub (hpint θ I)
  have hdotJoint : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hprojJoint (a b : Fin n) : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        projPerpMatrix z.1 a b) :=
    (measurable_matrix_entry a b).comp
      (measurable_projPerpMatrix.comp measurable_fst)
  have hpJoint (I : Fin k → Fin n) : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => p z.1 I z.2) := by
    dsimp [p]
    apply (hfmeas.comp measurable_snd).mul
    unfold applyTensor
    apply Finset.measurable_sum
    intro J hJ
    exact ((measurable_hermiteTensorEntry J).comp measurable_snd).mul
      (Finset.measurable_prod _ (fun j hj => hprojJoint (J j) (I j)))
  have hdJoint (I : Fin k → Fin n) : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => d z.1 I z.2) := by
    have hs : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.2 ⬝ᵥ z.1| ≤ ε} :=
      measurableSet_le (measurable_abs.comp hdotJoint) measurable_const
    exact (Measurable.const_mul
      (Measurable.ite hs (hpJoint I) measurable_const) c).sub (hpJoint I)
  let M : (Fin n → ℝ) → ℝ := fun x =>
    ∑ J : Fin k → Fin n, ‖f x * hermiteTensorEntry x J‖ * (2 : ℝ) ^ k
  have hMint : Integrable M (gaussianPi n) := by
    dsimp [M]
    apply integrable_finsetSum
    intro J hJ
    simpa [hermiteTensorEntry] using
      (hfull (multIdx J)).norm.mul_const ((2 : ℝ) ^ k)
  have hMnonneg (x : Fin n → ℝ) : 0 ≤ M x := by
    dsimp [M]
    positivity
  have hprojBound {θ : Fin n → ℝ} (hθ : ∀ i, |θ i| ≤ 1)
      (a b : Fin n) : ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
          ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ := norm_sub_le _ _
      _ ≤ 1 + 1 * 1 := by
        rw [norm_mul]
        gcongr
        · by_cases hab : a = b <;> simp [hab]
        · simpa [Real.norm_eq_abs] using hθ a
        · simpa [Real.norm_eq_abs] using hθ b
      _ = 2 := by norm_num
  have hpBound {θ : Fin n → ℝ} (hθ : ∀ i, |θ i| ≤ 1)
      (I : Fin k → Fin n) (x : Fin n → ℝ) : ‖p θ I x‖ ≤ M x := by
    have hprod (J : Fin k → Fin n) :
        ‖∏ j : Fin k, projPerpMatrix θ (J j) (I j)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ j : Fin k, ‖projPerpMatrix θ (J j) (I j)‖ ≤
            ∏ _j : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
            (fun j hj => hprojBound hθ (J j) (I j))
        _ = (2 : ℝ) ^ k := by simp
    dsimp [p]
    rw [applyTensor, Finset.mul_sum]
    calc
      ‖∑ J : Fin k → Fin n,
          f x * (hermiteTensorEntry x J *
            ∏ j : Fin k, projPerpMatrix θ (J j) (I j))‖ ≤
          ∑ J : Fin k → Fin n,
            ‖f x * (hermiteTensorEntry x J *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ J : Fin k → Fin n,
          ‖f x * hermiteTensorEntry x J‖ * (2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro J hJ
        rw [← mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_left (hprod J) (norm_nonneg _)
      _ = M x := by rfl
  let M' : (Fin n → ℝ) → ℝ := fun x => (‖c‖ + 1) * M x
  have hM'int : Integrable M' (gaussianPi n) := by
    exact hMint.const_mul (‖c‖ + 1)
  have hM'nonneg (x : Fin n → ℝ) : 0 ≤ M' x := by
    dsimp [M']
    positivity
  have hdBound {θ : Fin n → ℝ} (hθ : ∀ i, |θ i| ≤ 1)
      (I : Fin k → Fin n) (x : Fin n → ℝ) : ‖d θ I x‖ ≤ M' x := by
    have hp := hpBound hθ I x
    have hslab : ‖if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0‖ ≤ M x := by
      by_cases hx : |x ⬝ᵥ θ| ≤ ε
      · simpa [hx] using hp
      · simp [hx, hMnonneg x]
    dsimp [d, M']
    calc
      ‖c * (if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0) - p θ I x‖ ≤
          ‖c * (if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0)‖ + ‖p θ I x‖ :=
        norm_sub_le _ _
      _ ≤ ‖c‖ * M x + M x := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hslab (norm_nonneg c)) hp
      _ = (‖c‖ + 1) * M x := by ring
  have hθprod :
      ∀ᵐ z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
        ∂(((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)),
        ∀ i, |z.1.1 i| ≤ 1 := by
    have hfirst : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ)
        ∂((sphereLaw n).prod (gaussianPi n)), ∀ i, |z.1 i| ≤ 1 := by
      apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
      · filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
        exact Filter.Eventually.of_forall (fun x => hθ)
      · have hset :
            {z : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, |z.1 i| ≤ 1} =
              ⋂ i : Fin n,
                {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.1 i| ≤ 1} := by
          ext z
          simp
        rw [hset]
        exact MeasurableSet.iInter (fun i => measurableSet_le
          (measurable_abs.comp
            ((measurable_pi_apply i).comp measurable_fst)) measurable_const)
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hfirst] with z hz
      exact Filter.Eventually.of_forall (fun y => hz)
    · have hset :
          {z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) |
              ∀ i, |z.1.1 i| ≤ 1} =
            ⋂ i : Fin n,
              {z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) |
                |z.1.1 i| ≤ 1} := by
        ext z
        simp
      rw [hset]
      exact MeasurableSet.iInter (fun i => measurableSet_le
        (measurable_abs.comp
          ((measurable_pi_apply i).comp
            (measurable_fst.comp measurable_fst))) measurable_const)
  have hglobal (I : Fin k → Fin n) : Integrable
      (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        d z.1.1 I z.1.2 * d z.1.1 I z.2)
      (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          M' z.1.2 * M' z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) :=
      (hM'int.comp_snd (sphereLaw n)).mul_prod hM'int
    have hleftMap : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          (z.1.1, z.1.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)
    have hrightMap : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          (z.1.1, z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hleftMeas : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          d z.1.1 I z.1.2) := by
      simpa [Function.comp_def] using (hdJoint I).comp hleftMap
    have hrightMeas : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          d z.1.1 I z.2) := by
      simpa [Function.comp_def] using (hdJoint I).comp hrightMap
    have hmeas : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          d z.1.1 I z.1.2 * d z.1.1 I z.2) :=
      hleftMeas.mul hrightMeas
    apply hbase.mono hmeas.aestronglyMeasurable
    filter_upwards [hθprod] with z hθ
    simp only [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (hM'nonneg z.1.2), abs_of_nonneg (hM'nonneg z.2)]
    exact mul_le_mul (hdBound hθ I z.1.2) (hdBound hθ I z.2)
      (abs_nonneg _) (hM'nonneg _)
  have hprodint (I : Fin k → Fin n) : Integrable
      (fun θ => (∫ x, d θ I x ∂(gaussianPi n)) *
        ∫ y, d θ I y ∂(gaussianPi n))
      (sphereLaw n) := by
    let eassoc :
        (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) ≃ᵐ
          ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
      MeasurableEquiv.prodAssoc
    have he : MeasurePreserving eassoc
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
        ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) :=
      measurePreserving_prodAssoc _ _ _
    have hassoc : Integrable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          d z.1 I z.2.1 * d z.1 I z.2.2)
        ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) := by
      apply (he.integrable_comp_emb eassoc.measurableEmbedding).mp
      exact hglobal I
    have hi := hassoc.integral_prod_left
    convert hi using 1
    funext θ
    exact (integral_prod_mul (d θ I) (d θ I)).symm
  have hsum : Integrable
      (fun θ => ∑ I : Fin k → Fin n,
        (∫ x, d θ I x ∂(gaussianPi n)) *
          ∫ y, d θ I y ∂(gaussianPi n))
      (sphereLaw n) := by
    apply integrable_finsetSum
    intro I hI
    exact hprodint I
  let eassoc :
      (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) ≃ᵐ
        ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ))) :=
    MeasurableEquiv.prodAssoc
  have heassoc : MeasurePreserving eassoc
      (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
      ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) :=
    measurePreserving_prodAssoc _ _ _
  have hassoc (I : Fin k → Fin n) : Integrable
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        d z.1 I z.2.1 * d z.1 I z.2.2)
      ((sphereLaw n).prod ((gaussianPi n).prod (gaussianPi n))) := by
    apply (heassoc.integrable_comp_emb eassoc.measurableEmbedding).mp
    exact hglobal I
  have hsourceI (I : Fin k → Fin n) : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ θ, d θ I z.1 * d θ I z.2 ∂(sphereLaw n))
      ((gaussianPi n).prod (gaussianPi n)) :=
    (hassoc I).integral_prod_right
  have hsourceSum : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ I : Fin k → Fin n,
          ∫ θ, d θ I z.1 * d θ I z.2 ∂(sphereLaw n))
      ((gaussianPi n).prod (gaussianPi n)) := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum
        (μ := (gaussianPi n).prod (gaussianPi n))
        (Finset.univ : Finset (Fin k → Fin n))
        (fun I hI => hsourceI I))
  have hsourceFiber : ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ)
      ∂((gaussianPi n).prod (gaussianPi n)),
      ∀ I : Fin k → Fin n,
        Integrable (fun θ => d θ I z.1 * d θ I z.2) (sphereLaw n) :=
    ae_all_iff.mpr (fun I => (hassoc I).prod_left_ae)
  have hsourceIntD : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ θ, ∑ I : Fin k → Fin n, d θ I z.1 * d θ I z.2
          ∂(sphereLaw n))
      ((gaussianPi n).prod (gaussianPi n)) := by
    apply hsourceSum.congr
    filter_upwards [hsourceFiber] with z hz
    exact (integral_finsetSum (μ := sphereLaw n)
      (Finset.univ : Finset (Fin k → Fin n))
      (fun I hI => hz I)).symm
  have hsourceInt : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ θ, ∑ I : Fin k → Fin n,
          gaussianFiniteSlabSourceDefect f ε θ I z.1 *
            gaussianFiniteSlabSourceDefect f ε θ I z.2
          ∂(sphereLaw n))
      ((gaussianPi n).prod (gaussianPi n)) := by
    simpa [gaussianFiniteSlabSourceDefect, d, p, c] using hsourceIntD
  have hdIntegral (θ : Fin n → ℝ) (I : Fin k → Fin n) :
      (∫ x, d θ I x ∂(gaussianPi n)) =
        c * (∫ x, if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0 ∂(gaussianPi n)) -
          applyTensor (projPerpMatrix θ) (barycenter k f) I := by
    rw [show d θ I = fun x =>
        c * (if |x ⬝ᵥ θ| ≤ ε then p θ I x else 0) - p θ I x by rfl]
    rw [integral_sub ((hslabint θ I).const_mul c) (hpint θ I),
      integral_const_mul]
    rw [applyTensor_barycenter_apply (projPerpMatrix θ) f hfull I]
  refine ⟨?_, hsourceInt, ?_⟩
  · simpa [c, p, pow_two, hdIntegral] using hsum
  · have hfubini := integral_sum_product_to_source_kernel d d hglobal
    calc
      (∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
                ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                  f x * applyTensor (projPerpMatrix θ)
                    (hermiteTensorEntry x) I
                else 0) ∂(gaussianPi n) -
              applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
          ∂(sphereLaw n)) =
          ∫ θ, ∑ I : Fin k → Fin n,
            (∫ x, d θ I x ∂(gaussianPi n)) *
              ∫ y, d θ I y ∂(gaussianPi n)
            ∂(sphereLaw n) := by
        apply integral_congr_ae
        filter_upwards [] with θ
        simp [c, p, pow_two, hdIntegral]
      _ = ∫ x, ∫ y, ∫ θ,
            ∑ I : Fin k → Fin n, d θ I x * d θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := hfubini
      _ = ∫ x, ∫ y, ∫ θ,
            ∑ I : Fin k → Fin n,
              gaussianFiniteSlabSourceDefect f ε θ I x *
                gaussianFiniteSlabSourceDefect f ε θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        simp [gaussianFiniteSlabSourceDefect, d, p, c]

/-- For every fixed slab width, the finite defect is integrable in the normal over the sphere. The
coefficient difference is kept as one source integral, and its projected Hermite tensor is
dominated by an `L¹` Hermite majorant independent of the normal. -/
lemma scratch_integrable_gaussian_finite_slab_defect
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    Integrable
      (fun θ : Fin n → ℝ =>
        ∑ I : Fin k → Fin n,
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi n) -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2)
      (sphereLaw n) := by
  exact (scratch_gaussian_finite_slab_defect_integrable_and_fubini
    hn f hf hfmeas ε).1

/-- The square expansion in Proposition 6.2.1: the integral of the finite slab defect equals the
finite-`ε` quadratic form. The separate `h₁`, `h₂`, `h₃` coefficient products are integrable
because the normalized defect square and the unrestricted square are; positivity then recovers
the slab square and the mixed product. -/
lemma scratch_integral_gaussian_finite_slab_defect_eq_finite_quadratic_form
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    (∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi n) -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n)) =
      (Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin n → ℝ,
            ∑ I : Fin k → Fin n,
              (∫ x, if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0 ∂(gaussianPi n)) *
              (∫ y, if |y ⬝ᵥ θ| ≤ ε then
                f y * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry y) I
              else 0 ∂(gaussianPi n))
            ∂(sphereLaw n) -
        ((Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin n → ℝ,
            ∑ I : Fin k → Fin n,
              (∫ x, if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0 ∂(gaussianPi n)) *
              applyTensor (projPerpMatrix θ) (barycenter k f) I
            ∂(sphereLaw n)) +
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
          ∂(sphereLaw n) := by
  classical
  let c : ℝ := Real.sqrt (2 * Real.pi) / (2 * ε)
  let A : (Fin n → ℝ) → (Fin k → Fin n) → ℝ := fun θ I =>
    ∫ x, if |x ⬝ᵥ θ| ≤ ε then
      f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
    else 0 ∂(gaussianPi n)
  let B : (Fin n → ℝ) → (Fin k → Fin n) → ℝ := fun θ I =>
    applyTensor (projPerpMatrix θ) (barycenter k f) I
  let D : (Fin n → ℝ) → (Fin k → Fin n) → ℝ := fun θ I =>
    c * A θ I - B θ I
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have hdotJoint : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hprojJoint (a b : Fin n) : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        projPerpMatrix z.1 a b) :=
    (measurable_matrix_entry a b).comp
      (measurable_projPerpMatrix.comp measurable_fst)
  have hpJoint (I : Fin k → Fin n) : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        f z.2 * applyTensor (projPerpMatrix z.1)
          (hermiteTensorEntry z.2) I) := by
    apply (hfmeas.comp measurable_snd).mul
    unfold applyTensor
    apply Finset.measurable_sum
    intro J hJ
    exact ((measurable_hermiteTensorEntry J).comp measurable_snd).mul
      (Finset.measurable_prod _ (fun j hj => hprojJoint (J j) (I j)))
  have hslabJoint (I : Fin k → Fin n) : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        if |z.2 ⬝ᵥ z.1| ≤ ε then
          f z.2 * applyTensor (projPerpMatrix z.1)
            (hermiteTensorEntry z.2) I
        else 0) := by
    have hs : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.2 ⬝ᵥ z.1| ≤ ε} :=
      measurableSet_le (measurable_abs.comp hdotJoint) measurable_const
    exact Measurable.ite hs (hpJoint I) measurable_const
  have hAmeas (I : Fin k → Fin n) : Measurable (fun θ => A θ I) := by
    dsimp [A]
    exact (hslabJoint I).stronglyMeasurable.integral_prod_right'.measurable
  have hBmeas (I : Fin k → Fin n) : Measurable (fun θ => B θ I) := by
    dsimp [B]
    exact measurable_applyTensor_projPerpMatrix _ I
  have hDmeas (I : Fin k → Fin n) : Measurable (fun θ => D θ I) :=
    (hAmeas I).const_mul c |>.sub (hBmeas I)
  have hD2int : Integrable
      (fun θ => ∑ I : Fin k → Fin n, (D θ I) ^ 2) (sphereLaw n) := by
    simpa [D, A, B, c] using
      (scratch_integrable_gaussian_finite_slab_defect hn f hf hfmeas ε)
  have hB2int : Integrable
      (fun θ => ∑ I : Fin k → Fin n, (B θ I) ^ 2) (sphereLaw n) := by
    simpa [B] using
      (scratch_integrable_gaussian_finite_slab_defect hn f hf hfmeas (0 : ℝ))
  have hDB2meas : Measurable
      (fun θ => ∑ I : Fin k → Fin n, (D θ I + B θ I) ^ 2) := by
    apply Finset.measurable_sum
    intro I hI
    exact ((hDmeas I).add (hBmeas I)).pow_const 2
  have hDB2int : Integrable
      (fun θ => ∑ I : Fin k → Fin n, (D θ I + B θ I) ^ 2)
      (sphereLaw n) := by
    have hmajor := (hD2int.add hB2int).const_mul (2 : ℝ)
    apply hmajor.mono hDB2meas.aestronglyMeasurable
    filter_upwards [] with θ
    change ‖∑ I : Fin k → Fin n, (D θ I + B θ I) ^ 2‖ ≤
      ‖2 * ((∑ I : Fin k → Fin n, (D θ I) ^ 2) +
        ∑ I : Fin k → Fin n, (B θ I) ^ 2)‖
    have hleft : 0 ≤ ∑ I : Fin k → Fin n, (D θ I + B θ I) ^ 2 := by
      positivity
    have hright : 0 ≤
        2 * ((∑ I : Fin k → Fin n, (D θ I) ^ 2) +
          ∑ I : Fin k → Fin n, (B θ I) ^ 2) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hleft, Real.norm_eq_abs,
      abs_of_nonneg hright]
    calc
      (∑ I : Fin k → Fin n, (D θ I + B θ I) ^ 2) ≤
          ∑ I : Fin k → Fin n,
            2 * ((D θ I) ^ 2 + (B θ I) ^ 2) := by
        apply Finset.sum_le_sum
        intro I hI
        nlinarith [sq_nonneg (D θ I - B θ I)]
      _ = 2 * ((∑ I : Fin k → Fin n, (D θ I) ^ 2) +
          ∑ I : Fin k → Fin n, (B θ I) ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hAeq (θ : Fin n → ℝ) :
      (∑ I : Fin k → Fin n, (A θ I) ^ 2) =
        c⁻¹ ^ 2 * ∑ I : Fin k → Fin n, (D θ I + B θ I) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    dsimp [D]
    field_simp [hc]
    ring
  have hA2int : Integrable
      (fun θ => ∑ I : Fin k → Fin n, (A θ I) ^ 2) (sphereLaw n) := by
    have hscaled := hDB2int.const_mul (c⁻¹ ^ 2)
    convert hscaled using 1
    funext θ
    exact hAeq θ
  have hABmeas : Measurable
      (fun θ => ∑ I : Fin k → Fin n, A θ I * B θ I) := by
    apply Finset.measurable_sum
    intro I hI
    exact (hAmeas I).mul (hBmeas I)
  have hABint : Integrable
      (fun θ => ∑ I : Fin k → Fin n, A θ I * B θ I) (sphereLaw n) := by
    have hmajor := (hA2int.add hB2int).const_mul (1 / 2 : ℝ)
    apply hmajor.mono hABmeas.aestronglyMeasurable
    filter_upwards [] with θ
    calc
      ‖∑ I : Fin k → Fin n, A θ I * B θ I‖ ≤
          ∑ I : Fin k → Fin n, ‖A θ I * B θ I‖ := norm_sum_le _ _
      _ ≤ ∑ I : Fin k → Fin n,
          ((A θ I) ^ 2 + (B θ I) ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro I hI
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|A θ I| - |B θ I|),
          sq_abs (A θ I), sq_abs (B θ I)]
      _ = (1 / 2 : ℝ) *
          ((∑ I : Fin k → Fin n, (A θ I) ^ 2) +
            ∑ I : Fin k → Fin n, (B θ I) ^ 2) := by
        simp only [div_eq_mul_inv]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        ring
      _ = ‖(1 / 2 : ℝ) *
          ((∑ I : Fin k → Fin n, (A θ I) ^ 2) +
            ∑ I : Fin k → Fin n, (B θ I) ^ 2)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        positivity
  have hpoint (θ : Fin n → ℝ) :
      (∑ I : Fin k → Fin n, (D θ I) ^ 2) =
        c ^ 2 * (∑ I : Fin k → Fin n, (A θ I) ^ 2) -
          (2 * c) * (∑ I : Fin k → Fin n, A θ I * B θ I) +
          ∑ I : Fin k → Fin n, (B θ I) ^ 2 := by
    calc
      (∑ I : Fin k → Fin n, (D θ I) ^ 2) =
          ∑ I : Fin k → Fin n,
            (c ^ 2 * (A θ I) ^ 2 -
              (2 * c) * (A θ I * B θ I) + (B θ I) ^ 2) := by
        apply Finset.sum_congr rfl
        intro I hI
        dsimp [D]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.mul_sum]
  have hc2 : c ^ 2 = Real.pi / (2 * ε ^ 2) := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  have h2c : 2 * c = Real.sqrt (2 * Real.pi) / ε := by
    dsimp [c]
    field_simp [ne_of_gt hε]
  calc
    (∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi n) -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n)) =
        ∫ θ, ∑ I : Fin k → Fin n, (D θ I) ^ 2 ∂(sphereLaw n) := by rfl
    _ = ∫ θ,
        (c ^ 2 * (∑ I : Fin k → Fin n, (A θ I) ^ 2) -
          (2 * c) * (∑ I : Fin k → Fin n, A θ I * B θ I) +
          ∑ I : Fin k → Fin n, (B θ I) ^ 2) ∂(sphereLaw n) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      exact hpoint θ
    _ = c ^ 2 * ∫ θ, ∑ I : Fin k → Fin n, (A θ I) ^ 2 ∂(sphereLaw n) -
        (2 * c) * ∫ θ, ∑ I : Fin k → Fin n, A θ I * B θ I ∂(sphereLaw n) +
        ∫ θ, ∑ I : Fin k → Fin n, (B θ I) ^ 2 ∂(sphereLaw n) := by
      calc
        (∫ θ,
            c ^ 2 * (∑ I : Fin k → Fin n, (A θ I) ^ 2) -
              (2 * c) * (∑ I : Fin k → Fin n, A θ I * B θ I) +
              ∑ I : Fin k → Fin n, (B θ I) ^ 2
            ∂(sphereLaw n)) =
            (∫ θ,
              c ^ 2 * (∑ I : Fin k → Fin n, (A θ I) ^ 2) -
                (2 * c) * (∑ I : Fin k → Fin n, A θ I * B θ I)
              ∂(sphereLaw n)) +
              ∫ θ, ∑ I : Fin k → Fin n, (B θ I) ^ 2 ∂(sphereLaw n) := by
          simpa only [Pi.add_apply, Pi.sub_apply] using
            integral_add ((hA2int.const_mul (c ^ 2)).sub
              (hABint.const_mul (2 * c))) hB2int
        _ = ((∫ θ, c ^ 2 *
              (∑ I : Fin k → Fin n, (A θ I) ^ 2) ∂(sphereLaw n)) -
              ∫ θ, (2 * c) *
                (∑ I : Fin k → Fin n, A θ I * B θ I) ∂(sphereLaw n)) +
              ∫ θ, ∑ I : Fin k → Fin n, (B θ I) ^ 2 ∂(sphereLaw n) := by
          rw [integral_sub (hA2int.const_mul (c ^ 2))
            (hABint.const_mul (2 * c))]
        _ = _ := by
          rw [integral_const_mul, integral_const_mul]
    _ = _ := by
      rw [hc2, h2c]
      simp only [A, B, pow_two]

/-- The source-pair kernel obtained by expanding the finite defect is the symmetrization of the
signed kernel of the paper; the two one-slab cross terms agree only after swapping the two
Gaussian source variables. -/
lemma scratch_gaussian_finite_slab_source_defect_eq_symmetrized_signed_kernel
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x y : Fin n → ℝ) :
    let signedKernel : ℝ →
        ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun ε p =>
      (Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin n → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw n) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin n → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw n) +
        projectedHermiteKernel (k := k) p.1 p.2
    (∫ θ, ∑ I : Fin k → Fin n,
        gaussianFiniteSlabSourceDefect f ε θ I x *
          gaussianFiniteSlabSourceDefect f ε θ I y
        ∂(sphereLaw n)) =
      (1 / 2 : ℝ) *
        (f x * f y * signedKernel ε (x, y) +
          f y * f x * signedKernel ε (y, x)) := by
  let signedKernel : ℝ →
      ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun ε p =>
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin n → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin n,
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw n) -
      (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin n → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin n,
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw n) +
      projectedHermiteKernel (k := k) p.1 p.2
  let c : ℝ := Real.sqrt (2 * Real.pi) / (2 * ε)
  let K : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
  let sx : (Fin n → ℝ) → ℝ := fun θ =>
    if |x ⬝ᵥ θ| ≤ ε then 1 else 0
  let sy : (Fin n → ℝ) → ℝ := fun θ =>
    if |y ⬝ᵥ θ| ≤ ε then 1 else 0
  let X : (Fin n → ℝ) → ℝ := fun θ => sx θ * K θ
  let Y : (Fin n → ℝ) → ℝ := fun θ => sy θ * K θ
  let XY : (Fin n → ℝ) → ℝ := fun θ => sx θ * sy θ * K θ
  have hdotx : Measurable (fun θ : Fin n → ℝ => x ⬝ᵥ θ) := by
    unfold dotProduct
    exact Finset.measurable_sum Finset.univ (fun i hi =>
      measurable_const.mul (measurable_pi_apply i))
  have hdoty : Measurable (fun θ : Fin n → ℝ => y ⬝ᵥ θ) := by
    unfold dotProduct
    exact Finset.measurable_sum Finset.univ (fun i hi =>
      measurable_const.mul (measurable_pi_apply i))
  have hsxSet : MeasurableSet {θ : Fin n → ℝ | |x ⬝ᵥ θ| ≤ ε} :=
    measurableSet_le (measurable_abs.comp hdotx) measurable_const
  have hsySet : MeasurableSet {θ : Fin n → ℝ | |y ⬝ᵥ θ| ≤ ε} :=
    measurableSet_le (measurable_abs.comp hdoty) measurable_const
  have hK : Integrable K (sphereLaw n) := by
    simpa [K] using scratch_integrable_projectedHermite_sphere_kernel hn x y
  have hX : Integrable X (sphereLaw n) := by
    rw [show X = {θ : Fin n → ℝ | |x ⬝ᵥ θ| ≤ ε}.indicator K by
      funext θ
      simp [X, sx, Set.indicator]]
    exact hK.indicator hsxSet
  have hY : Integrable Y (sphereLaw n) := by
    rw [show Y = {θ : Fin n → ℝ | |y ⬝ᵥ θ| ≤ ε}.indicator K by
      funext θ
      simp [Y, sy, Set.indicator]]
    exact hK.indicator hsySet
  have hXY : Integrable XY (sphereLaw n) := by
    rw [show XY =
        ({θ : Fin n → ℝ | |x ⬝ᵥ θ| ≤ ε} ∩
          {θ : Fin n → ℝ | |y ⬝ᵥ θ| ≤ ε}).indicator K by
      funext θ
      by_cases hx : |x ⬝ᵥ θ| ≤ ε
      · by_cases hy : |y ⬝ᵥ θ| ≤ ε <;>
          simp [XY, sx, sy, Set.indicator, hx, hy]
      · simp [XY, sx, sy, Set.indicator, hx]]
    exact hK.indicator (hsxSet.inter hsySet)
  have hc2 : c ^ 2 = Real.pi / (2 * ε ^ 2) := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
    field_simp
  have h2c : 2 * c = Real.sqrt (2 * Real.pi) / ε := by
    dsimp [c]
    field_simp
  have hsource (θ : Fin n → ℝ) :
      (∑ I : Fin k → Fin n,
        gaussianFiniteSlabSourceDefect f ε θ I x *
          gaussianFiniteSlabSourceDefect f ε θ I y) =
        f x * f y *
          (c ^ 2 * XY θ - c * X θ - c * Y θ + K θ) := by
    have hx (I : Fin k → Fin n) :
      gaussianFiniteSlabSourceDefect f ε θ I x =
          f x * (c * sx θ - 1) *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I := by
      dsimp [gaussianFiniteSlabSourceDefect, c, sx]
      by_cases h : |x ⬝ᵥ θ| ≤ ε
      · simp [h]
        ring
      · simp [h]
    have hy (I : Fin k → Fin n) :
        gaussianFiniteSlabSourceDefect f ε θ I y =
          f y * (c * sy θ - 1) *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I := by
      dsimp [gaussianFiniteSlabSourceDefect, c, sy]
      by_cases h : |y ⬝ᵥ θ| ≤ ε
      · simp [h]
        ring
      · simp [h]
    calc
      _ = ∑ I : Fin k → Fin n,
          (f x * (c * sx θ - 1) *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) *
            (f y * (c * sy θ - 1) *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) := by
            apply Finset.sum_congr rfl
            intro I hI
            rw [hx I, hy I]
      _ = f x * f y * ((c * sx θ - 1) * (c * sy θ - 1)) * K θ := by
            dsimp [K]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro I hI
            ring
      _ = _ := by
            dsimp [X, Y, XY, sx, sy]
            by_cases hx' : |x ⬝ᵥ θ| ≤ ε
            · by_cases hy' : |y ⬝ᵥ θ| ≤ ε
              · simp [hx', hy']
                ring
              · simp [hx', hy']
                ring
            · by_cases hy' : |y ⬝ᵥ θ| ≤ ε
              · simp [hx', hy']
                ring
              · simp [hx', hy']
  let A : (Fin n → ℝ) → ℝ := fun θ => c ^ 2 * XY θ
  let B : (Fin n → ℝ) → ℝ := fun θ => c * X θ
  let C : (Fin n → ℝ) → ℝ := fun θ => c * Y θ
  have hA : Integrable A (sphereLaw n) := by
    simpa [A] using hXY.const_mul (c ^ 2)
  have hB : Integrable B (sphereLaw n) := by
    simpa [B] using hX.const_mul c
  have hC : Integrable C (sphereLaw n) := by
    simpa [C] using hY.const_mul c
  have hlinear :
      (∫ θ, A θ - B θ - C θ + K θ ∂(sphereLaw n)) =
        (∫ θ, A θ ∂(sphereLaw n)) -
          (∫ θ, B θ ∂(sphereLaw n)) -
          (∫ θ, C θ ∂(sphereLaw n)) +
          ∫ θ, K θ ∂(sphereLaw n) := by
    calc
      _ = (∫ θ, A θ - B θ - C θ ∂(sphereLaw n)) +
          ∫ θ, K θ ∂(sphereLaw n) :=
        integral_add ((hA.sub hB).sub hC) hK
      _ = ((∫ θ, A θ - B θ ∂(sphereLaw n)) -
          ∫ θ, C θ ∂(sphereLaw n)) +
          ∫ θ, K θ ∂(sphereLaw n) := by
        congr 1
        change (∫ θ, (A - B) θ - C θ ∂(sphereLaw n)) = _
        exact integral_sub (hA.sub hB) hC
      _ = (((∫ θ, A θ ∂(sphereLaw n)) -
          ∫ θ, B θ ∂(sphereLaw n)) -
          ∫ θ, C θ ∂(sphereLaw n)) +
          ∫ θ, K θ ∂(sphereLaw n) := by
        rw [integral_sub hA hB]
  have hXYbase :
      (∫ θ : Fin n → ℝ,
        if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
          ∑ I : Fin k → Fin n,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
        else 0 ∂(sphereLaw n)) =
        ∫ θ, XY θ ∂(sphereLaw n) := by
    apply integral_congr_ae
    filter_upwards [] with θ
    by_cases hx : |x ⬝ᵥ θ| ≤ ε
    · by_cases hy : |y ⬝ᵥ θ| ≤ ε <;>
        simp [XY, sx, sy, K, hx, hy]
    · simp [XY, sx, sy, K, hx]
  have hXbase :
      (∫ θ : Fin n → ℝ,
        if |x ⬝ᵥ θ| ≤ ε then
          ∑ I : Fin k → Fin n,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
        else 0 ∂(sphereLaw n)) =
        ∫ θ, X θ ∂(sphereLaw n) := by
    apply integral_congr_ae
    filter_upwards [] with θ
    simp [X, sx, K]
  have hXYswap :
      (∫ θ : Fin n → ℝ,
        if |y ⬝ᵥ θ| ≤ ε ∧ |x ⬝ᵥ θ| ≤ ε then
          ∑ I : Fin k → Fin n,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
        else 0 ∂(sphereLaw n)) =
        ∫ θ, XY θ ∂(sphereLaw n) := by
    apply integral_congr_ae
    filter_upwards [] with θ
    by_cases hx : |x ⬝ᵥ θ| ≤ ε
    · by_cases hy : |y ⬝ᵥ θ| ≤ ε <;>
        simp [XY, sx, sy, K, hx, hy, mul_comm]
    · simp [XY, sx, sy, K, hx]
  have hYswap :
      (∫ θ : Fin n → ℝ,
        if |y ⬝ᵥ θ| ≤ ε then
          ∑ I : Fin k → Fin n,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
        else 0 ∂(sphereLaw n)) =
        ∫ θ, Y θ ∂(sphereLaw n) := by
    apply integral_congr_ae
    filter_upwards [] with θ
    simp [Y, sy, K, mul_comm]
  have hKswap :
      projectedHermiteKernel (k := k) y x =
        ∫ θ, K θ ∂(sphereLaw n) := by
    rw [projectedHermiteKernel]
    apply integral_congr_ae
    filter_upwards [] with θ
    simp [K, mul_comm]
  calc
    (∫ θ, ∑ I : Fin k → Fin n,
        gaussianFiniteSlabSourceDefect f ε θ I x *
          gaussianFiniteSlabSourceDefect f ε θ I y
        ∂(sphereLaw n)) =
        ∫ θ, f x * f y *
          (c ^ 2 * XY θ - c * X θ - c * Y θ + K θ)
          ∂(sphereLaw n) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hsource
    _ = f x * f y *
        (c ^ 2 * (∫ θ, XY θ ∂(sphereLaw n)) -
          c * (∫ θ, X θ ∂(sphereLaw n)) -
          c * (∫ θ, Y θ ∂(sphereLaw n)) +
          ∫ θ, K θ ∂(sphereLaw n)) := by
      rw [integral_const_mul]
      change f x * f y * (∫ θ, A θ - B θ - C θ + K θ ∂(sphereLaw n)) = _
      rw [hlinear]
      simp only [A, B, C, integral_const_mul]
    _ = (1 / 2 : ℝ) *
        (f x * f y * signedKernel ε (x, y) +
          f y * f x * signedKernel ε (y, x)) := by
      dsimp [signedKernel]
      rw [hXYbase, hXbase, hXYswap, hYswap, hKswap, ← h2c]
      rw [show projectedHermiteKernel (k := k) x y =
          ∫ θ, K θ ∂(sphereLaw n) by rfl]
      rw [hc2]
      ring

/-- Almost every pair of Gaussian sources consists of nonzero, nonparallel vectors. -/
lemma scratch_ae_source_pair_nondegenerate
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ)
      ∂((_root_.gaussianPi n).prod (_root_.gaussianPi n)),
      z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
        (normalizePi z.1 ⬝ᵥ normalizePi z.2) ^ 2 < 1 := by
  have hset : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) |
        z.1 ≠ 0 ∧ z.2 ≠ 0 ∧
          (normalizePi z.1 ⬝ᵥ normalizePi z.2) ^ 2 < 1} := by
    have hdot : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        normalizePi z.1 ⬝ᵥ normalizePi z.2) := by
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ (fun i hi => by
        exact
          ((measurable_pi_apply i).comp
            (measurable_normalizePi.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp
            (measurable_normalizePi.comp measurable_snd)))
    have hleft : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.1 = 0} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have hright : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.2 = 0} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have hlt : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) |
          (normalizePi z.1 ⬝ᵥ normalizePi z.2) ^ 2 < 1} :=
      measurableSet_lt (hdot.pow_const 2) measurable_const
    have hneleft : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.1 ≠ 0} := hleft.compl
    have hneright : MeasurableSet
        {z : (Fin n → ℝ) × (Fin n → ℝ) | z.2 ≠ 0} := hright.compl
    convert hneleft.inter (hneright.inter hlt) using 1
    ext z
    simp
  apply (Measure.ae_prod_iff_ae_ae hset).2
  filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega)] with x hx
  filter_upwards [ae_ne_zero_gaussianPi (n := n) (by omega),
    scratch_ae_normalized_pair_sq_lt_one hn hx] with y hy hxy
  exact ⟨hx, hy, hxy⟩

/-- For `n ≥ 3`, the source-side domination estimate: the signed kernel times `f x f y` is
dominated by an integrable function. It combines the uniform signed kernel bound with the
integrable angular/radial majorant; homogeneity replaces the two source values by their
normalized representatives on a set of full Gaussian measure. -/
lemma scratch_integrable_projectedHermite_signed_source_product_nge3
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    let signedKernel : ℝ →
        ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun ε p =>
      (Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) +
        ∫ θ : Fin (N + 2) → ℝ,
          ∑ I : Fin k → Fin (N + 2),
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
          ∂(sphereLaw (N + 2))
    let angular : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
      fun θ φ => |f θ| * |f φ| *
        (Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹
    let radialWeight : (Fin (N + 2) → ℝ) → ℝ :=
      fun x => (1 + radialNorm x) ^ (2 * (k + 1)) / radialNorm x
    let majorant : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
      fun p => angular (normalizePi p.1) (normalizePi p.2) *
        radialWeight p.1 * radialWeight p.2
    ∃ C₀ K₂ K₁ : ℝ, 0 < C₀ ∧ 0 < K₂ ∧ 0 < K₁ ∧
      Integrable majorant
        ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∀ᵐ p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
          ‖f p.1 * f p.2 * signedKernel ε p‖ ≤
            (C₀ * (Real.pi / 2 * K₂ + Real.sqrt (2 * Real.pi) * K₁ + 1)) *
              majorant p := by
  let signedKernel : ℝ →
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun ε p =>
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) -
      (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) +
      ∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
        ∂(sphereLaw (N + 2))
  let angular : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
    fun θ φ => |f θ| * |f φ| *
      (Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹
  let radialWeight : (Fin (N + 2) → ℝ) → ℝ :=
    fun x => (1 + radialNorm x) ^ (2 * (k + 1)) / radialNorm x
  let majorant : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => angular (normalizePi p.1) (normalizePi p.2) *
      radialWeight p.1 * radialWeight p.2
  change ∃ C₀ K₂ K₁ : ℝ, 0 < C₀ ∧ 0 < K₂ ∧ 0 < K₁ ∧
      Integrable majorant
        ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∀ᵐ p : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
          ‖f p.1 * f p.2 * signedKernel ε p‖ ≤
            (C₀ * (Real.pi / 2 * K₂ + Real.sqrt (2 * Real.pi) * K₁ + 1)) *
              majorant p
  have hmajorant : Integrable majorant
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    simpa [majorant, angular, radialWeight] using
      (scratch_integrable_projectedHermite_signed_source_majorant_nge3
        hN f hf hfmeas hhom)
  obtain ⟨C₀, K₂, K₁, hC₀, hK₂, hK₁, hsource_all⟩ :=
    scratch_ae_projectedHermite_signed_source_bound_nge3 hN
  refine ⟨C₀, K₂, K₁, hC₀, hK₂, hK₁, hmajorant, ?_⟩
  intro ε hε hεhalf
  have hsource := hsource_all hε hεhalf
  have hpair := scratch_ae_source_pair_nondegenerate
    (n := N + 2) (by omega)
  filter_upwards [hsource, hpair] with p hs hp
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
  let S : ℝ :=
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 2)) -
      (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 2)) +
      ∫ θ : Fin (N + 2) → ℝ, G θ ∂(sphereLaw (N + 2))
  have hS₀ : ‖S‖ ≤
      C₀ * (1 + radialNorm p.1) ^ k * (1 + radialNorm p.2) ^ k *
        (Real.pi / 2 *
            (K₂ / (radialNorm p.1 * radialNorm p.2 *
              Real.sqrt (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2))) +
          Real.sqrt (2 * Real.pi) * (K₁ / radialNorm p.1) + 1) := by
    simpa [S, G] using hs
  let r : ℝ := radialNorm p.1
  let s : ℝ := radialNorm p.2
  let ρ : ℝ := normalizePi p.1 ⬝ᵥ normalizePi p.2
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  let A : ℝ := Real.pi / 2 * K₂
  let B : ℝ := Real.sqrt (2 * Real.pi) * K₁
  have hr : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hp.1)
  have hsrad : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hp.2.1)
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hp.2.2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hδ1 : δ ≤ 1 := by
    have hδsq : δ ^ 2 = 1 - ρ ^ 2 := by
      dsimp [δ]
      rw [Real.sq_sqrt (by linarith)]
    have hδnn : 0 ≤ δ := by
      dsimp [δ]
      positivity
    nlinarith [sq_nonneg ρ]
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hrad := scratch_radial_signed_majorant_ineq
    (k := k) (r := r) (s := s) (δ := δ) (A := A) (B := B)
    hr hsrad hδ hδ1 hA hB
  have hS : ‖S‖ ≤ C₀ * (1 + r) ^ k * (1 + s) ^ k *
      (A / (r * s * δ) + B / r + 1) := by
    calc
      ‖S‖ ≤
          C₀ * (1 + radialNorm p.1) ^ k * (1 + radialNorm p.2) ^ k *
            (Real.pi / 2 *
                (K₂ / (radialNorm p.1 * radialNorm p.2 *
                  Real.sqrt (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2))) +
              Real.sqrt (2 * Real.pi) * (K₁ / radialNorm p.1) + 1) := hS₀
      _ = C₀ * (1 + r) ^ k * (1 + s) ^ k *
          (A / (r * s * δ) + B / r + 1) := by
            dsimp [r, s, ρ, δ, A, B]
            ring
  have hu : 0 ≤ |f (normalizePi p.1)| * |f (normalizePi p.2)| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnorm : ‖f p.1 * f p.2 * S‖ =
      |f (normalizePi p.1)| * |f (normalizePi p.2)| * ‖S‖ := by
    calc
      ‖f p.1 * f p.2 * S‖ = ‖f p.1‖ * ‖f p.2‖ * ‖S‖ := by
        simp only [norm_mul]
      _ = |f p.1| * |f p.2| * ‖S‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
      _ = |f (normalizePi p.1)| * |f (normalizePi p.2)| * ‖S‖ := by
        rw [hhom.comp_normalizePi hp.1, hhom.comp_normalizePi hp.2.1]
  have hmax : max (1 - (normalizePi p.2 ⬝ᵥ normalizePi p.1) ^ 2) 0 =
      1 - ρ ^ 2 := by
    rw [dotProduct_comm]
    exact max_eq_left (by simpa [ρ] using hρsq.le)
  have hfinal : ‖f p.1 * f p.2 * S‖ ≤
      (C₀ * (A + B + 1)) *
        (|f (normalizePi p.1)| * |f (normalizePi p.2)| * δ⁻¹ *
          ((1 + r) ^ (2 * (k + 1)) / r) *
          ((1 + s) ^ (2 * (k + 1)) / s)) := by
    calc
      ‖f p.1 * f p.2 * S‖ =
          |f (normalizePi p.1)| * |f (normalizePi p.2)| * ‖S‖ := hnorm
      _ ≤ |f (normalizePi p.1)| * |f (normalizePi p.2)| *
          (C₀ * (1 + r) ^ k * (1 + s) ^ k *
            (A / (r * s * δ) + B / r + 1)) := by
            exact mul_le_mul_of_nonneg_left hS hu
      _ = C₀ * (|f (normalizePi p.1)| * |f (normalizePi p.2)|) *
          ((1 + r) ^ k * (1 + s) ^ k *
            (A / (r * s * δ) + B / r + 1)) := by ring
      _ ≤ C₀ * (|f (normalizePi p.1)| * |f (normalizePi p.2)|) *
          ((A + B + 1) * δ⁻¹ *
            ((1 + r) ^ (2 * (k + 1)) / r) *
            ((1 + s) ^ (2 * (k + 1)) / s)) := by
            exact mul_le_mul_of_nonneg_left hrad
              (mul_nonneg (le_of_lt hC₀) hu)
      _ = (C₀ * (A + B + 1)) *
          (|f (normalizePi p.1)| * |f (normalizePi p.2)| * δ⁻¹ *
            ((1 + r) ^ (2 * (k + 1)) / r) *
            ((1 + s) ^ (2 * (k + 1)) / s)) := by ring
  simpa [signedKernel, S, G, majorant, angular, radialWeight, r, s, ρ, δ, A, B,
    hmax] using hfinal

/-- For `n ≥ 3`, dominated convergence in `ε` for the signed source kernel integrated against
`f x f y`. The dominating function and its constants are chosen before `ε`. -/
lemma scratch_tendsto_integral_projectedHermite_signed_source_nge3
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    let signedKernel : ℝ →
        ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun ε p =>
      (Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) +
        projectedHermiteKernel (k := k) p.1 p.2
    let limitKernel :
        ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
      ((N : ℝ) /
          (radialNorm p.1 * radialNorm p.2 *
            Real.sqrt (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2))) *
        MvPolynomial.eval
          (canonicalCoordinates (radialNorm p.1)
            (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
            (radialNorm p.2 * Real.sqrt
              (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2)))
          (canonicalH1Polynomial (N := N) (k := k)) -
        (Real.sqrt (2 * Real.pi) / radialNorm p.1) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm p.1)
                (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
                (radialNorm p.2 * Real.sqrt
                  (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2)))
              (canonicalH2Polynomial (N := N + 1) (k := k)
                (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) +
        projectedHermiteKernel (k := k) p.1 p.2
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      Integrable (fun p => f p.1 * f p.2 * signedKernel ε p)
        ((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))) ∧
      Tendsto
        (fun ε =>
          ∫ p, f p.1 * f p.2 * signedKernel ε p
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))))
        (𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ))
        (𝓝 (∫ p, f p.1 * f p.2 * limitKernel p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))))) := by
  let signedKernel : ℝ →
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun ε p =>
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) -
      (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) +
      projectedHermiteKernel (k := k) p.1 p.2
  let limitKernel :
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
    ((N : ℝ) /
        (radialNorm p.1 * radialNorm p.2 *
          Real.sqrt (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2))) *
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm p.1)
          (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
          (radialNorm p.2 * Real.sqrt
            (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2)))
        (canonicalH1Polynomial (N := N) (k := k)) -
      (Real.sqrt (2 * Real.pi) / radialNorm p.1) *
        ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm p.1)
              (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
              (radialNorm p.2 * Real.sqrt
                (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2)))
            (canonicalH2Polynomial (N := N + 1) (k := k)
              (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) +
      projectedHermiteKernel (k := k) p.1 p.2
  let angular : (Fin (N + 2) → ℝ) → (Fin (N + 2) → ℝ) → ℝ :=
    fun θ φ => |f θ| * |f φ| *
      (Real.sqrt (max (1 - (φ ⬝ᵥ θ) ^ 2) 0))⁻¹
  let radialWeight : (Fin (N + 2) → ℝ) → ℝ :=
    fun x => (1 + radialNorm x) ^ (2 * (k + 1)) / radialNorm x
  let majorant : ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ :=
    fun p => angular (normalizePi p.1) (normalizePi p.2) *
      radialWeight p.1 * radialWeight p.2
  obtain ⟨C₀, K₂, K₁, hC₀, hK₂, hK₁, hmajorant, hsource⟩ :=
    scratch_integrable_projectedHermite_signed_source_product_nge3
      hN f hf hfmeas hhom
  let B : ℝ := C₀ *
    (Real.pi / 2 * K₂ + Real.sqrt (2 * Real.pi) * K₁ + 1)
  have hbound : ∀ᶠ ε in 𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ),
      ∀ᵐ p ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
        ‖f p.1 * f p.2 * signedKernel ε p‖ ≤ B * majorant p := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [signedKernel, majorant, angular, radialWeight, B,
      projectedHermiteKernel] using
      (hsource hε.1 hε.2)
  have hBint : Integrable (fun p => B * majorant p)
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    simpa [majorant, angular, radialWeight] using hmajorant.const_mul B
  have hkernel : Measurable (fun z :
      (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
        (Fin (N + 2) → ℝ)) =>
      ∑ I : Fin k → Fin (N + 2),
        applyTensor (projPerpMatrix z.2) (hermiteTensorEntry z.1.1) I *
          applyTensor (projPerpMatrix z.2) (hermiteTensorEntry z.1.2) I) := by
    have hproj (a b : Fin (N + 2)) : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) => projPerpMatrix z.2 a b) :=
      (measurable_matrix_entry a b).comp
        (measurable_projPerpMatrix.comp measurable_snd)
    have happly₁ (I : Fin k → Fin (N + 2)) : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) =>
        applyTensor (projPerpMatrix z.2)
          (hermiteTensorEntry z.1.1) I) := by
      unfold applyTensor
      apply Finset.measurable_sum
      intro J hJ
      exact ((measurable_hermiteTensorEntry J).comp
        (measurable_fst.comp measurable_fst)).mul
        (Finset.measurable_prod _ (fun r hr => hproj (J r) (I r)))
    have happly₂ (I : Fin k → Fin (N + 2)) : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) =>
        applyTensor (projPerpMatrix z.2)
          (hermiteTensorEntry z.1.2) I) := by
      unfold applyTensor
      apply Finset.measurable_sum
      intro J hJ
      exact ((measurable_hermiteTensorEntry J).comp
        (measurable_snd.comp measurable_fst)).mul
        (Finset.measurable_prod _ (fun r hr => hproj (J r) (I r)))
    apply Finset.measurable_sum
    intro I hI
    exact (happly₁ I).mul (happly₂ I)
  have hFmeas : ∀ ε : ℝ, AEStronglyMeasurable
      (fun p => f p.1 * f p.2 * signedKernel ε p)
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    intro ε
    have hdot₁ : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) => z.1.1 ⬝ᵥ z.2) := by
      unfold dotProduct
      exact Finset.measurable_sum Finset.univ (fun i hi =>
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd))
    have hdot₂ : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) => z.1.2 ⬝ᵥ z.2) := by
      unfold dotProduct
      exact Finset.measurable_sum Finset.univ (fun i hi =>
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
          ((measurable_pi_apply i).comp measurable_snd))
    have htwo : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) =>
        if |z.1.1 ⬝ᵥ z.2| ≤ ε ∧ |z.1.2 ⬝ᵥ z.2| ≤ ε then
          ∑ I : Fin k → Fin (N + 2),
            applyTensor (projPerpMatrix z.2) (hermiteTensorEntry z.1.1) I *
              applyTensor (projPerpMatrix z.2) (hermiteTensorEntry z.1.2) I
        else 0) := by
      apply Measurable.ite
      · exact (measurableSet_le (measurable_abs.comp hdot₁) measurable_const).inter
          (measurableSet_le (measurable_abs.comp hdot₂) measurable_const)
      · exact hkernel
      · exact measurable_const
    have hone : Measurable (fun z :
        (((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) ×
          (Fin (N + 2) → ℝ)) =>
        if |z.1.1 ⬝ᵥ z.2| ≤ ε then
          ∑ I : Fin k → Fin (N + 2),
            applyTensor (projPerpMatrix z.2) (hermiteTensorEntry z.1.1) I *
              applyTensor (projPerpMatrix z.2) (hermiteTensorEntry z.1.2) I
        else 0) := by
      apply Measurable.ite
      · exact measurableSet_le (measurable_abs.comp hdot₁) measurable_const
      · exact hkernel
      · exact measurable_const
    have htwoInt : Measurable (fun p :
        (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2))) :=
      htwo.stronglyMeasurable.integral_prod_right'.measurable
    have honeInt : Measurable (fun p :
        (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2))) :=
      hone.stronglyMeasurable.integral_prod_right'.measurable
    have hzeroInt : Measurable (fun p :
        (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ) =>
        projectedHermiteKernel (k := k) p.1 p.2) := by
      simpa [projectedHermiteKernel] using
        hkernel.stronglyMeasurable.integral_prod_right'.measurable
    have hsigned : Measurable (signedKernel ε) := by
      exact ((htwoInt.const_mul (Real.pi / (2 * ε ^ 2))).sub
        (honeInt.const_mul (Real.sqrt (2 * Real.pi) / ε))).add hzeroInt
    exact (((hfmeas.comp measurable_fst).mul
      (hfmeas.comp measurable_snd)).mul hsigned).aestronglyMeasurable
  have hpair := scratch_ae_source_pair_nondegenerate
    (n := N + 2) (by omega)
  have hlim : ∀ᵐ p ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))),
      Tendsto (fun ε => f p.1 * f p.2 * signedKernel ε p)
        (𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ))
        (𝓝 (f p.1 * f p.2 * limitKernel p)) := by
    filter_upwards [hpair] with p hp
    have hkernelLimit := scratch_projectedHermite_signed_canonical_pair_limit
      (N := N) (k := k) hN hp.1 hp.2.1 hp.2.2
    have hsub : Set.Ioo (0 : ℝ) (1 / 2 : ℝ) ⊆ Set.Ioi 0 :=
      Set.Ioo_subset_Ioi_self
    have hkernelLimit' : Tendsto (fun ε => signedKernel ε p)
        (𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ))
        (𝓝 (limitKernel p)) := by
      simpa [signedKernel, limitKernel, projectedHermiteKernel] using
        hkernelLimit.mono_left (nhdsWithin_mono _ hsub)
    exact hkernelLimit'.const_mul (f p.1 * f p.2)
  have hfiniteInt : ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      Integrable (fun p => f p.1 * f p.2 * signedKernel ε p)
        ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    intro ε hε hε'
    apply hBint.mono' (hFmeas ε)
    simpa [signedKernel, majorant, angular, radialWeight, B,
      projectedHermiteKernel] using (hsource hε hε')
  refine ⟨hfiniteInt, ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence
    (fun p => B * majorant p)
    (Filter.Eventually.of_forall hFmeas) hbound hBint hlim

/-- The limit of `scratch_tendsto_integral_projectedHermite_signed_source_nge3` equals the
canonical post-limit form, defined as a single signed source integral; the two integrands differ
only on the null set of zero or parallel source pairs. -/
lemma scratch_tendsto_integral_projectedHermite_signed_source_eq_canonical_nge3
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    let signedKernel : ℝ →
        ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun ε p =>
      (Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) +
        projectedHermiteKernel (k := k) p.1 p.2
    Tendsto
      (fun ε =>
        ∫ p, f p.1 * f p.2 * signedKernel ε p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))))
      (𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ))
      (𝓝 (canonicalPostLimitQuadraticForm N k f)) := by
  let signedKernel : ℝ →
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun ε p =>
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) -
      (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) +
      projectedHermiteKernel (k := k) p.1 p.2
  let limitKernel :
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
    ((N : ℝ) /
        (radialNorm p.1 * radialNorm p.2 *
          Real.sqrt (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2))) *
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm p.1)
          (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
          (radialNorm p.2 * Real.sqrt
            (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2)))
        (canonicalH1Polynomial (N := N) (k := k)) -
      (Real.sqrt (2 * Real.pi) / radialNorm p.1) *
        ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
          (∫ z : Fin (N + 1) → ℝ, radialNorm z ∂(gaussianPi (N + 1))) *
          MvPolynomial.eval
            (canonicalCoordinates (radialNorm p.1)
              (radialNorm p.2 * (normalizePi p.1 ⬝ᵥ normalizePi p.2))
              (radialNorm p.2 * Real.sqrt
                (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2)))
            (canonicalH2Polynomial (N := N + 1) (k := k)
              (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)))) +
      projectedHermiteKernel (k := k) p.1 p.2
  have hlim : Tendsto
      (fun ε =>
        ∫ p, f p.1 * f p.2 * signedKernel ε p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))))
      (𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ))
      (𝓝 (∫ p, f p.1 * f p.2 * limitKernel p
        ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))))) := by
    simpa [signedKernel, limitKernel] using
      (scratch_tendsto_integral_projectedHermite_signed_source_nge3
        hN f hf hfmeas hhom).2
  have htarget :
      (∫ p, f p.1 * f p.2 * limitKernel p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))) =
        canonicalPostLimitQuadraticForm N k f := by
    rw [canonicalPostLimitQuadraticForm]
    apply integral_congr_ae
    filter_upwards [scratch_ae_source_pair_nondegenerate
      (n := N + 2) (by omega)] with p hp
    have hr₁ : 0 < radialNorm p.1 :=
      Real.sqrt_pos.2 (dotProduct_self_pos hp.1)
    have hr₂ : 0 < radialNorm p.2 :=
      Real.sqrt_pos.2 (dotProduct_self_pos hp.2.1)
    have hρ : normalizePi p.2 ⬝ᵥ normalizePi p.1 =
        normalizePi p.1 ⬝ᵥ normalizePi p.2 := dotProduct_comm _ _
    have hδ : 0 < Real.sqrt
        (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2) :=
      Real.sqrt_pos.2 (by linarith [hp.2.2])
    have hmax : max
        (1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2) 0 =
        1 - (normalizePi p.1 ⬝ᵥ normalizePi p.2) ^ 2 := by
      rw [max_eq_left]
      linarith [hp.2.2]
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
    dsimp [limitKernel]
    rw [hhom.comp_normalizePi hp.1, hhom.comp_normalizePi hp.2.1,
      hρ, hmax]
    field_simp [ne_of_gt hr₁, ne_of_gt hr₂, ne_of_gt hδ, ne_of_gt hsqrt]
  rw [← htarget]
  exact hlim

/-- After symmetrization in the source pair, the finite defect integral equals the single signed
source integral to which dominated convergence applies. -/
lemma scratch_integral_gaussian_finite_slab_defect_eq_signed_source_nge3
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    let signedKernel :
        ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
      (Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) -
        (Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin (N + 2) → ℝ,
            (if |p.1 ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
             else 0) ∂(sphereLaw (N + 2)) +
        projectedHermiteKernel (k := k) p.1 p.2
    (∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi (N + 2)) -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw (N + 2))) =
      ∫ p, f p.1 * f p.2 * signedKernel p
        ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
  let signedKernel :
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε ∧ |p.2 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) -
      (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin (N + 2) → ℝ,
          (if |p.1 ⬝ᵥ θ| ≤ ε then
            ∑ I : Fin k → Fin (N + 2),
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.1) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry p.2) I
           else 0) ∂(sphereLaw (N + 2)) +
      projectedHermiteKernel (k := k) p.1 p.2
  let sourceKernel :
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
    ∫ θ, ∑ I : Fin k → Fin (N + 2),
      gaussianFiniteSlabSourceDefect f ε θ I p.1 *
        gaussianFiniteSlabSourceDefect f ε θ I p.2
      ∂(sphereLaw (N + 2))
  let signedSource :
      ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) → ℝ := fun p =>
    f p.1 * f p.2 * signedKernel p
  have hfinite :=
    scratch_gaussian_finite_slab_defect_integrable_and_fubini
      (n := N + 2) (k := k) (by omega) f hf hfmeas ε
  have hsourceInt : Integrable sourceKernel
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    simpa [sourceKernel] using hfinite.2.1
  have hsignedInt : Integrable signedSource
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    have h := (scratch_tendsto_integral_projectedHermite_signed_source_nge3
      (k := k) hN f hf hfmeas hhom).1 hε hε'
    simpa [signedSource, signedKernel] using h
  have hsignedSwapInt : Integrable (fun p => signedSource p.swap)
      ((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
    simpa [Function.comp_def] using hsignedInt.swap
  have hsymm (p :
      (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) :
      sourceKernel p =
        (1 / 2 : ℝ) * (signedSource p + signedSource p.swap) := by
    simpa [sourceKernel, signedSource, signedKernel] using
      (scratch_gaussian_finite_slab_source_defect_eq_symmetrized_signed_kernel
        (n := N + 2) (k := k) (by omega) f hε p.1 p.2)
  calc
    (∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry x) I
              else 0) ∂(gaussianPi (N + 2)) -
            applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw (N + 2))) =
        ∫ x, ∫ y, sourceKernel (x, y)
          ∂(gaussianPi (N + 2)) ∂(gaussianPi (N + 2)) := by
      simpa [sourceKernel] using hfinite.2.2
    _ = ∫ p, sourceKernel p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
      exact (integral_prod sourceKernel hsourceInt).symm
    _ = ∫ p, (1 / 2 : ℝ) *
          (signedSource p + signedSource p.swap)
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hsymm
    _ = (1 / 2 : ℝ) *
          ((∫ p, signedSource p
              ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))) +
            ∫ p, signedSource p.swap
              ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))) := by
      rw [integral_const_mul,
        integral_add hsignedInt hsignedSwapInt]
    _ = ∫ p, signedSource p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
      rw [integral_prod_swap signedSource]
      ring
    _ = ∫ p, f p.1 * f p.2 * signedKernel p
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
      rfl

/-- The integrated finite Gaussian slab defect has the canonical post-limit quadratic form as
its positive-width limit. -/
lemma scratch_tendsto_integral_gaussian_finite_slab_defect_eq_canonical_nge3
    {N k : ℕ} (hN : 0 < N)
    (f : (Fin (N + 2) → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi (N + 2)))
    (hfmeas : Measurable f) (hhom : IsZeroHomogeneous f) :
    Tendsto
      (fun ε =>
        ∫ θ : Fin (N + 2) → ℝ,
          ∑ I : Fin k → Fin (N + 2),
            ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
                ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
                  f x * applyTensor (projPerpMatrix θ)
                    (hermiteTensorEntry x) I
                else 0) ∂(gaussianPi (N + 2)) -
              applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
          ∂(sphereLaw (N + 2)))
      (𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ))
      (𝓝 (canonicalPostLimitQuadraticForm N k f)) := by
  have hlim :=
    scratch_tendsto_integral_projectedHermite_signed_source_eq_canonical_nge3
      (k := k) hN f hf hfmeas hhom
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  symm
  simpa using
    (scratch_integral_gaussian_finite_slab_defect_eq_signed_source_nge3
      (k := k) hN f hf hfmeas hhom hε.1 hε.2)

/-- The first step of the proof of Proposition 6.2.1, for bounded continuous sources: by Fatou's
lemma, `Q_k` of `G ∘ normalizePi` is at most the canonical post-limit source form. The
finite-width coefficient squares are integrated over the sphere before the limit is taken. -/
lemma scratch_Qk_normalizePi_continuous_le_canonicalPostLimit
    {N k : ℕ} (hN : 0 < N)
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G) :
    Qk k (fun x => G (normalizePi x)) ≤
      canonicalPostLimitQuadraticForm N k (fun x => G (normalizePi x)) := by
  let f : (Fin (N + 2) → ℝ) → ℝ := fun x => G (normalizePi x)
  let D : ℝ → (Fin (N + 2) → ℝ) → ℝ := fun ε θ =>
    ∑ I : Fin k → Fin (N + 2),
      ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi (N + 2)) -
        applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
  let l : Filter ℝ := 𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ)
  have : l.NeBot := by
    dsimp [l]
    exact left_nhdsWithin_Ioo_neBot (by norm_num)
  have hfmeas : Measurable f :=
    hG.measurable.comp measurable_normalizePi
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  have hf : MemLp f 2 (gaussianPi (N + 2)) := by
    apply MemLp.of_bound hfmeas.aestronglyMeasurable C
    exact ae_of_all _ hGb
  have hhom : IsZeroHomogeneous f := by
    intro c hc x
    apply congrArg G
    have hdot : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hsqrt :
        Real.sqrt ((c • x) ⬝ᵥ (c • x)) =
          c * Real.sqrt (x ⬝ᵥ x) := by
      rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    funext i
    simp only [normalizePi, hsqrt, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv]
    calc
      c⁻¹ * (Real.sqrt (x ⬝ᵥ x))⁻¹ * (c * x i) =
          (c⁻¹ * c) * ((Real.sqrt (x ⬝ᵥ x))⁻¹ * x i) := by ring
      _ = (Real.sqrt (x ⬝ᵥ x))⁻¹ * x i := by
        rw [inv_mul_cancel₀ (ne_of_gt hc), one_mul]
  have hDint (ε : ℝ) : Integrable (D ε) (sphereLaw (N + 2)) := by
    simpa [D] using
      (scratch_integrable_gaussian_finite_slab_defect
        (n := N + 2) (k := k) (by omega) f hf hfmeas ε)
  have hDnonneg (ε : ℝ) :
      ∀ᵐ θ ∂(sphereLaw (N + 2)), 0 ≤ D ε θ := by
    exact ae_of_all _ fun θ => by
      dsimp [D]
      positivity
  have hDmeas (ε : ℝ) :
      AEMeasurable (fun θ => ENNReal.ofReal (D ε θ))
        (sphereLaw (N + 2)) :=
    (hDint ε).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpoint :
      ∀ᵐ θ ∂(sphereLaw (N + 2)),
        Tendsto (fun ε => ENNReal.ofReal (D ε θ)) l
          (𝓝 (ENNReal.ofReal (hsNormSqDefect k f θ))) := by
    filter_upwards [ae_dotProduct_self_sphereLaw (n := N + 2) (by omega)]
      with θ hθ
    have hraw :=
      scratch_tendsto_sum_sq_projectedHermite_gaussian_slab_defect
        (N := N + 1) (k := k) (by omega) hθ hG
    have hreal :
        Tendsto (fun ε => D ε θ) l
          (𝓝 (hsNormSqDefect k f θ)) := by
      have hmono :
          l ≤ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) := by
        dsimp [l]
        exact nhdsWithin_mono _ fun ε hε => hε.1
      simpa [D, f, Nat.add_assoc] using hraw.mono_left hmono
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hlim :=
    scratch_tendsto_integral_gaussian_finite_slab_defect_eq_canonical_nge3
      (k := k) hN f hf hfmeas hhom
  have hlim' :
      Tendsto (fun ε => ∫ θ, D ε θ ∂(sphereLaw (N + 2))) l
        (𝓝 (canonicalPostLimitQuadraticForm N k f)) := by
    simpa [D, l] using hlim
  have hcanon_nonneg : 0 ≤ canonicalPostLimitQuadraticForm N k f := by
    apply ge_of_tendsto hlim'
    filter_upwards [] with ε
    exact integral_nonneg fun θ => by
      dsimp [D]
      positivity
  have hlinlim :
      Tendsto
        (fun ε => ∫⁻ θ, ENNReal.ofReal (D ε θ) ∂(sphereLaw (N + 2))) l
        (𝓝 (ENNReal.ofReal (canonicalPostLimitQuadraticForm N k f))) := by
    have hrewrite :
        (fun ε => ∫⁻ θ, ENNReal.ofReal (D ε θ) ∂(sphereLaw (N + 2))) =
          fun ε => ENNReal.ofReal
            (∫ θ, D ε θ ∂(sphereLaw (N + 2))) := by
      funext ε
      exact (ofReal_integral_eq_lintegral_ofReal
        (hDint ε) (hDnonneg ε)).symm
    rw [hrewrite]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim'
  have hfatou :
      (∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ)
          ∂(sphereLaw (N + 2))) ≤
        ENNReal.ofReal (canonicalPostLimitQuadraticForm N k f) := by
    calc
      (∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ)
          ∂(sphereLaw (N + 2))) =
          ∫⁻ θ, Filter.liminf (fun ε => ENNReal.ofReal (D ε θ)) l
            ∂(sphereLaw (N + 2)) := by
        apply lintegral_congr_ae
        filter_upwards [hpoint] with θ hθ
        exact hθ.liminf_eq.symm
      _ ≤ Filter.liminf
          (fun ε => ∫⁻ θ, ENNReal.ofReal (D ε θ)
            ∂(sphereLaw (N + 2))) l :=
        lintegral_liminf_le' hDmeas
      _ = ENNReal.ofReal (canonicalPostLimitQuadraticForm N k f) :=
        hlinlim.liminf_eq
  have hsmeas :
      AEStronglyMeasurable (fun θ : Fin (N + 2) → ℝ =>
        hsNormSqDefect k f θ) (sphereLaw (N + 2)) := by
    have hcomp : Measurable
        (fun θ : Fin (N + 2) → ℝ =>
          hsNormSqDefectOfProj k f (projPerpMatrix θ)) :=
      (measurable_hsNormSqDefectOfProj (k := k) hfmeas).comp
        measurable_projPerpMatrix
    simpa [hsNormSqDefectOfProj_projPerpMatrix] using
      hcomp.aestronglyMeasurable
  have hsnonneg :
      ∀ᵐ θ ∂(sphereLaw (N + 2)), 0 ≤ hsNormSqDefect k f θ :=
    ae_of_all _ fun θ => hsNormSqDefect_nonneg k f θ
  have hsint : Integrable (fun θ : Fin (N + 2) → ℝ =>
      hsNormSqDefect k f θ) (sphereLaw (N + 2)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hsmeas hsnonneg).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou
  apply (ENNReal.ofReal_le_ofReal_iff hcanon_nonneg).1
  calc
    ENNReal.ofReal (Qk k (fun x => G (normalizePi x))) =
        ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ)
          ∂(sphereLaw (N + 2)) := by
      unfold Qk
      simpa [f] using
        ofReal_integral_eq_lintegral_ofReal hsint hsnonneg
    _ ≤ ENNReal.ofReal (canonicalPostLimitQuadraticForm N k f) := hfatou
    _ = ENNReal.ofReal
        (canonicalPostLimitQuadraticForm N k (fun x => G (normalizePi x))) := by
      rfl

/-- The equality case of `scratch_Qk_normalizePi_continuous_le_canonicalPostLimit`: the
width-independent coordinate bound gives domination, so the slab limit of `Q_k` equals the
canonical post-limit form for continuous sources. The normal is rotated after the tensor square
is formed, so the majorant is independent of both the normal and the slab width. -/
lemma scratch_Qk_normalizePi_continuous_eq_canonicalPostLimit
    {N k : ℕ} (hN : 0 < N)
    {G : (Fin (N + 2) → ℝ) → ℝ} (hG : Continuous G) :
    Qk k (fun x => G (normalizePi x)) =
      canonicalPostLimitQuadraticForm N k (fun x => G (normalizePi x)) := by
  classical
  let f : (Fin (N + 2) → ℝ) → ℝ := fun x => G (normalizePi x)
  let D : ℝ → (Fin (N + 2) → ℝ) → ℝ := fun ε θ =>
    ∑ I : Fin k → Fin (N + 2),
      ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
          ∫ x, (if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry x) I
          else 0) ∂(gaussianPi (N + 2)) -
        applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
  let l : Filter ℝ := 𝓝[Set.Ioo (0 : ℝ) (1 / 2)] (0 : ℝ)
  have : l.NeBot := by
    dsimp [l]
    exact left_nhdsWithin_Ioo_neBot (by norm_num)
  let e : Fin (N + 2) → ℝ := Pi.single (Fin.last (N + 1)) 1
  let H : (Fin k → Fin (N + 2)) → (Fin (N + 1) → ℝ) → ℝ := fun I y =>
    applyTensor (projPerpMatrix e)
      (hermiteTensorEntry (Slice.HarmonicDecomp.extendLast y 0)) I
  let M : (Fin k → Fin (N + 2)) → ℝ := fun I =>
    (∫ y, |H I y| ∂(gaussianPi (N + 1))) +
      ∫ x, |applyTensor (projPerpMatrix e)
        (hermiteTensorEntry x) I| ∂(gaussianPi (N + 2))
  obtain ⟨C, hC, hGb⟩ := exists_bound_normalizePi_continuous hG
  let B : ℝ := ∑ I : Fin k → Fin (N + 2), (2 * C * M I) ^ 2
  have hC0 : 0 ≤ C := hC
  have he : e ⬝ᵥ e = 1 := by
    dsimp [e]
    exact dotProduct_self_single_one (Fin.last (N + 1))
  have hHint (I : Fin k → Fin (N + 2)) :
      Integrable (H I) (gaussianPi (N + 1)) := by
    simpa [H, e] using
      (scratch_integrable_projectedHermite_extendLast_zero (N := N + 1) I)
  have hM0 (I : Fin k → Fin (N + 2)) : 0 ≤ M I := by
    dsimp [M]
    exact add_nonneg (integral_nonneg fun y => abs_nonneg _)
      (integral_nonneg fun x => abs_nonneg _)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg fun I hI => sq_nonneg _
  have hcoordinate
      {G₀ : (Fin (N + 2) → ℝ) → ℝ} (hG₀ : Continuous G₀)
      (hG₀b : ∀ x, ‖G₀ (normalizePi x)‖ ≤ C)
      {ε : ℝ} (hε : 0 < ε) :
      (∑ I : Fin k → Fin (N + 2),
        ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
            ∫ x, (if |x (Fin.last (N + 1))| ≤ ε then
              G₀ (normalizePi x) *
                applyTensor (projPerpMatrix e)
                  (hermiteTensorEntry x) I
            else 0) ∂(gaussianPi (N + 2)) -
          applyTensor (projPerpMatrix e)
            (barycenter k (fun x => G₀ (normalizePi x))) I) ^ 2) ≤ B := by
    apply Finset.sum_le_sum
    intro I hI
    let S : ℝ := (Real.sqrt (2 * Real.pi) / (2 * ε)) *
      ∫ x, (if |x (Fin.last (N + 1))| ≤ ε then
        G₀ (normalizePi x) *
          applyTensor (projPerpMatrix e) (hermiteTensorEntry x) I
      else 0) ∂(gaussianPi (N + 2))
    let R : ℝ := applyTensor (projPerpMatrix e)
      (barycenter k (fun x => G₀ (normalizePi x))) I
    have hS : |S| ≤ C * M I := by
      have hS0 :=
        scratch_abs_projectedHermite_gaussian_coordinate_slab_le
          (N := N + 1) (k := k) hG₀ hC0 hG₀b I hε
      calc
        |S| ≤ C * ∫ y : Fin (N + 1) → ℝ,
            |H I y| ∂(gaussianPi (N + 1)) := by
          simpa [S, H, e] using hS0
        _ ≤ C * M I := by
          apply mul_le_mul_of_nonneg_left _ hC0
          dsimp [M]
          exact le_add_of_nonneg_right (integral_nonneg fun x => abs_nonneg _)
    have hR : |R| ≤ C * M I := by
      have hfull : ∀ α : Fin (N + 2) → ℕ,
          Integrable (fun x => G₀ (normalizePi x) * Gaussian.hermiteMulti α x)
            (gaussianPi (N + 2)) := by
        intro α
        have hbase :=
          (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi α).integrable
            (by norm_num)
        have hmul := hbase.bdd_mul
          (hG₀.measurable.comp measurable_normalizePi).aestronglyMeasurable
          (ae_of_all _ hG₀b)
        simpa [mul_comm] using hmul
      rw [show R = ∫ x, G₀ (normalizePi x) *
          applyTensor (projPerpMatrix e) (hermiteTensorEntry x) I
          ∂(gaussianPi (N + 2)) by
        simpa [R] using
          (applyTensor_barycenter_apply (k := k) (projPerpMatrix e)
            (fun x => G₀ (normalizePi x)) hfull I)]
      have hfullHermite : Integrable (fun x : Fin (N + 2) → ℝ =>
          applyTensor (projPerpMatrix e) (hermiteTensorEntry x) I)
          (gaussianPi (N + 2)) := by
        unfold applyTensor
        apply integrable_finsetSum
        intro J hJ
        exact
          ((Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx J)).integrable
            (by norm_num)).mul_const _
      calc
        |∫ x, G₀ (normalizePi x) *
            applyTensor (projPerpMatrix e) (hermiteTensorEntry x) I
            ∂(gaussianPi (N + 2))| ≤
          C * ∫ x, |applyTensor (projPerpMatrix e)
            (hermiteTensorEntry x) I| ∂(gaussianPi (N + 2)) := by
          rw [← Real.norm_eq_abs, ← integral_const_mul]
          apply norm_integral_le_of_norm_le (hfullHermite.norm.const_mul C)
          filter_upwards [] with x
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hG₀b _) le_rfl (abs_nonneg _) hC0
        _ ≤ C * M I := by
          apply mul_le_mul_of_nonneg_left _ hC0
          dsimp [M]
          exact le_add_of_nonneg_left (integral_nonneg fun y => abs_nonneg _)
    have hSR : |S - R| ≤ 2 * C * M I := by
      calc
        |S - R| ≤ |S| + |R| := abs_sub S R
        _ ≤ C * M I + C * M I := add_le_add hS hR
        _ = 2 * C * M I := by ring
    change (S - R) ^ 2 ≤ (2 * C * M I) ^ 2
    calc
      (S - R) ^ 2 = |S - R| ^ 2 := (sq_abs (S - R)).symm
      _ ≤ (2 * C * M I) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg (S - R)) hSR 2
  have hfmeas : Measurable f :=
    hG.measurable.comp measurable_normalizePi
  have hf : MemLp f 2 (gaussianPi (N + 2)) := by
    apply MemLp.of_bound hfmeas.aestronglyMeasurable C
    exact ae_of_all _ hGb
  have hhom : IsZeroHomogeneous f := by
    intro c hc x
    apply congrArg G
    have hdot : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hsqrt : Real.sqrt ((c • x) ⬝ᵥ (c • x)) =
        c * Real.sqrt (x ⬝ᵥ x) := by
      rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    funext i
    simp only [normalizePi, hsqrt, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv]
    calc
      c⁻¹ * (Real.sqrt (x ⬝ᵥ x))⁻¹ * (c * x i) =
          (c⁻¹ * c) * ((Real.sqrt (x ⬝ᵥ x))⁻¹ * x i) := by ring
      _ = (Real.sqrt (x ⬝ᵥ x))⁻¹ * x i := by
        rw [inv_mul_cancel₀ (ne_of_gt hc), one_mul]
  have hDint (ε : ℝ) : Integrable (D ε) (sphereLaw (N + 2)) := by
    simpa [D] using
      (scratch_integrable_gaussian_finite_slab_defect
        (n := N + 2) (k := k) (by omega) f hf hfmeas ε)
  have hDbound : ∀ᶠ ε in l, ∀ᵐ θ ∂(sphereLaw (N + 2)),
      ‖D ε θ‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_dotProduct_self_sphereLaw (n := N + 2) (by omega)]
      with θ hθ
    obtain ⟨Q, hQ, hQe⟩ := exists_rotation_map hθ he
    let G₀ : (Fin (N + 2) → ℝ) → ℝ := fun y => G (Q *ᵥ y)
    have hmulVec : Continuous (fun y : Fin (N + 2) → ℝ => Q *ᵥ y) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j)
    have hG₀ : Continuous G₀ := hG.comp hmulVec
    have hG₀b : ∀ x, ‖G₀ (normalizePi x)‖ ≤ C := by
      intro x
      dsimp [G₀]
      rw [← normalizePi_mulVec hQ x]
      exact hGb (Q *ᵥ x)
    have hrot :
        (∑ I : Fin k → Fin (N + 2),
          ((Real.sqrt (2 * Real.pi) / (2 * ε)) *
              ∫ y, (if |y (Fin.last (N + 1))| ≤ ε then
                G₀ (normalizePi y) *
                  applyTensor (projPerpMatrix e)
                    (hermiteTensorEntry y) I
              else 0) ∂(gaussianPi (N + 2)) -
            applyTensor (projPerpMatrix e)
              (barycenter k (fun y => G₀ (normalizePi y))) I) ^ 2) =
          D ε θ := by
      simpa [D, f, G₀, e, hQe, dotProduct_single_one] using
        (scratch_normalized_slab_defect_sum_sq_mulVec
          (n := N + 2) (k := k) hQ e hG ε).symm
    rw [← hrot, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun I hI => sq_nonneg _)]
    exact hcoordinate hG₀ hG₀b hε.1
  have hpoint : ∀ᵐ θ ∂(sphereLaw (N + 2)),
      Tendsto (fun ε => D ε θ) l
        (𝓝 (hsNormSqDefect k f θ)) := by
    filter_upwards [ae_dotProduct_self_sphereLaw (n := N + 2) (by omega)]
      with θ hθ
    have hraw :=
      scratch_tendsto_sum_sq_projectedHermite_gaussian_slab_defect
        (N := N + 1) (k := k) (by omega) hθ hG
    have hmono : l ≤ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) := by
      dsimp [l]
      exact nhdsWithin_mono _ fun ε hε => hε.1
    simpa [D, f, Nat.add_assoc] using hraw.mono_left hmono
  have hDQ : Tendsto
      (fun ε => ∫ θ, D ε θ ∂(sphereLaw (N + 2))) l
      (𝓝 (Qk k f)) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (fun _ : Fin (N + 2) → ℝ => B)
      (Filter.Eventually.of_forall fun ε => (hDint ε).aestronglyMeasurable)
      hDbound (integrable_const B) hpoint
    simpa [Qk] using hlim
  have hcanon :=
    scratch_tendsto_integral_gaussian_finite_slab_defect_eq_canonical_nge3
      (k := k) hN f hf hfmeas hhom
  have hcanon' : Tendsto
      (fun ε => ∫ θ, D ε θ ∂(sphereLaw (N + 2))) l
      (𝓝 (canonicalPostLimitQuadraticForm N k f)) := by
    simpa [D, l] using hcanon
  exact tendsto_nhds_unique hDQ hcanon'

/-! ## Tensor degree zero

At tensor degree zero the three canonical kernels simplify before any source integration.  These
identities feed the separate `k = 0` Taylor remainder; the generic positive-power radial
majorant would lose one power of the dimension here. -/

lemma scratch_multIdx_fin_zero {n : ℕ} (I : Fin 0 → Fin n) :
    multIdx I = 0 := by
  funext i
  simp [multIdx_apply]

lemma scratch_canonicalH1Polynomial_zero {N : ℕ} :
    canonicalH1Polynomial (N := N) (k := 0) = 1 := by
  simp only [canonicalH1Polynomial, Fintype.sum_unique]
  rw [scratch_multIdx_fin_zero]
  simp [canonicalAxisHermitePolynomial, canonicalPlaneHermitePolynomial]

lemma scratch_canonicalH2Polynomial_zero {N : ℕ} (l m : Fin (N + 1)) :
    canonicalH2Polynomial (k := 0) l m = 1 := by
  simp only [canonicalH2Polynomial, Fintype.sum_unique]
  rw [scratch_multIdx_fin_zero]
  simp [canonicalAxisHermitePolynomial, canonicalPlaneHermitePolynomial]

lemma scratch_projectedHermiteKernel_zero {n : ℕ} (x y : Fin n → ℝ) :
    projectedHermiteKernel (k := 0) x y = 1 := by
  simp [projectedHermiteKernel, applyTensor]

/-- `(∫ |x|⁻¹ dγ)² ≤ 2/n` for `n ≥ 5`, the inverse-radius gain needed by the degree-zero `h₁`
term. Keeping the two inverse radii until after polar factorization avoids the dimension loss in
the generic positive-power radial majorant. -/
lemma scratch_sq_integral_radialNorm_inv_le {n : ℕ} (hn : 5 ≤ n) :
    (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ∂(gaussianPi n)) ^ 2 ≤
      2 / (n : ℝ) := by
  have hint : Integrable
      (fun x : Fin n → ℝ => (radialNorm x)⁻¹ ^ 2) (gaussianPi n) := by
    have h : Integrable
        (fun x : Fin n → ℝ => radialNorm x ^ (-(2 : ℝ))) (gaussianPi n) := by
      simpa [radialNorm_eq_euclideanNorm] using
        (integrable_inv_natPow_gaussianPi (n := n) (q := 2) (by omega))
    convert h using 1
    funext x
    have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
    rw [Real.rpow_neg hr, Real.rpow_two]
    simp [pow_two]
  have hcs :=
    Gaussian.sq_integral_le_integral_sq_of_isProbabilityMeasure
      (gaussianPi n) (fun x : Fin n → ℝ => (radialNorm x)⁻¹)
      measurable_radialNorm.inv.aestronglyMeasurable hint
  calc
    (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ∂(gaussianPi n)) ^ 2
        ≤ ∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ^ 2 ∂(gaussianPi n) := hcs
    _ = ∫ x : Fin n → ℝ, radialNorm x ^ (-(2 : ℝ)) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards with x
      have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
      rw [Real.rpow_neg hr, Real.rpow_two]
      simp [pow_two]
    _ ≤ 2 / (n : ℝ) := by
      simpa [radialNorm_eq_euclideanNorm] using
        (integral_inv_even_gaussianPi_le (n := n) (j := 1) (by omega))

/-- Polar factorization with the two inverse radii that occur in the degree-zero `h₁` term. -/
lemma scratch_integral_prod_normalizePi_mul_invRadial_both
    {n : ℕ} (hn : 2 ≤ n)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hG : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2))
    (hGint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      ((sphereLaw n).prod (sphereLaw n))) :
    (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
        ∂((gaussianPi n).prod (gaussianPi n))) =
      (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ∂(gaussianPi n)) ^ 2 *
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), G z.1 z.2
          ∂((sphereLaw n).prod (sphereLaw n)) := by
  let R : (Fin n → ℝ) → ℝ := fun x => (radialNorm x)⁻¹
  have hRmeas : Measurable R := measurable_radialNorm.inv
  have hRinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      R ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = R x := by
    intro Q x
    dsimp [R]
    rw [radialNorm_mulVec]
    exact isCoIsometry_transpose
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
  have hRint : Integrable R (gaussianPi n) := by
    simpa [R] using
      (integrable_radialNorm_pow_div (N := n) (d := 0) hn)
  have hRnonneg : ∀ x, 0 ≤ R x := fun x =>
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hWint := integrable_prod_normalizePi_mul_invariantWeights
    (N := n) (G := G) (Ra := R) (Rb := R) (by omega)
    hG hGint hRmeas hRmeas hRinv hRinv hRint hRint hRnonneg hRnonneg
  have hfactor := integral_prod_normalizePi_mul_invariantWeights
    (N := n) (G := G) (Ra := R) (Rb := R) (by omega)
    hG hGint hRmeas hRmeas hRinv hRinv hRint hRint hRnonneg hRnonneg
  calc
    (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
        ∂((gaussianPi n).prod (gaussianPi n))) =
      ∫ x, ∫ y, G (normalizePi x) (normalizePi y) * R x * R y
        ∂(gaussianPi n) ∂(gaussianPi n) := by
      rw [MeasureTheory.integral_prod _ hWint]
    _ = (∫ x, R x ∂(gaussianPi n)) *
        (∫ y, R y ∂(gaussianPi n)) *
          ∫ θ, ∫ φ, G θ φ ∂(sphereLaw n) ∂(sphereLaw n) := hfactor
    _ = (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ∂(gaussianPi n)) ^ 2 *
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), G z.1 z.2
          ∂((sphereLaw n).prod (sphereLaw n)) := by
      rw [MeasureTheory.integral_prod _ hGint]
      simp [R, pow_two]

/-- Polar factorization with the single inverse radius that occurs in the degree-zero `h₂`
term. -/
lemma scratch_integral_prod_normalizePi_mul_invRadial_first
    {n : ℕ} (hn : 2 ≤ n)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hG : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2))
    (hGint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      ((sphereLaw n).prod (sphereLaw n))) :
    (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) * (radialNorm z.1)⁻¹
        ∂((gaussianPi n).prod (gaussianPi n))) =
      (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ∂(gaussianPi n)) *
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), G z.1 z.2
          ∂((sphereLaw n).prod (sphereLaw n)) := by
  let R : (Fin n → ℝ) → ℝ := fun x => (radialNorm x)⁻¹
  let O : (Fin n → ℝ) → ℝ := fun _ => 1
  have hRmeas : Measurable R := measurable_radialNorm.inv
  have hOmeas : Measurable O := measurable_const
  have hRinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      R ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = R x := by
    intro Q x
    dsimp [R]
    rw [radialNorm_mulVec]
    exact isCoIsometry_transpose
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
  have hOinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      O ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = O x := by
    simp [O]
  have hRint : Integrable R (gaussianPi n) := by
    simpa [R] using
      (integrable_radialNorm_pow_div (N := n) (d := 0) hn)
  have hOint : Integrable O (gaussianPi n) := integrable_const 1
  have hRnonneg : ∀ x, 0 ≤ R x := fun x =>
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hOnonneg : ∀ x, 0 ≤ O x := fun _ => zero_le_one
  have hWint := integrable_prod_normalizePi_mul_invariantWeights
    (N := n) (G := G) (Ra := R) (Rb := O) (by omega)
    hG hGint hRmeas hOmeas hRinv hOinv hRint hOint hRnonneg hOnonneg
  have hfactor := integral_prod_normalizePi_mul_invariantWeights
    (N := n) (G := G) (Ra := R) (Rb := O) (by omega)
    hG hGint hRmeas hOmeas hRinv hOinv hRint hOint hRnonneg hOnonneg
  let W : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    G (normalizePi z.1) (normalizePi z.2) * R z.1 * O z.2
  calc
    (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) * (radialNorm z.1)⁻¹
        ∂((gaussianPi n).prod (gaussianPi n))) =
      ∫ z, W z ∂((gaussianPi n).prod (gaussianPi n)) := by
        apply integral_congr_ae
        filter_upwards with z
        simp [W, R, O]
    _ = ∫ x, ∫ y, G (normalizePi x) (normalizePi y) * R x * O y
        ∂(gaussianPi n) ∂(gaussianPi n) := by
      simpa [W] using MeasureTheory.integral_prod W hWint
    _ = (∫ x, R x ∂(gaussianPi n)) *
        (∫ y, O y ∂(gaussianPi n)) *
          ∫ θ, ∫ φ, G θ φ ∂(sphereLaw n) ∂(sphereLaw n) := hfactor
    _ = (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ∂(gaussianPi n)) *
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ), G z.1 z.2
          ∂((sphereLaw n).prod (sphereLaw n)) := by
      rw [MeasureTheory.integral_prod _ hGint]
      simp [R, O]

/-- At degree zero the canonical post-limit form contains only the singular angular kernel and the
two inverse-radius factors. -/
lemma scratch_canonicalPostLimitQuadraticForm_zero
    (N : ℕ) (f : (Fin (N + 2) → ℝ) → ℝ) :
    canonicalPostLimitQuadraticForm N 0 f =
      ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
        (N : ℝ) * f (normalizePi z.1) * f (normalizePi z.2) *
            (Real.sqrt (max
              (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ /
            (radialNorm z.1 * radialNorm z.2) -
          (2 * (∫ u : Fin (N + 1) → ℝ,
            radialNorm u ∂(gaussianPi (N + 1)))) *
            f (normalizePi z.1) * f (normalizePi z.2) / radialNorm z.1 +
          f (normalizePi z.1) * f (normalizePi z.2)
        ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) := by
  unfold canonicalPostLimitQuadraticForm
  simp only [scratch_canonicalH1Polynomial_zero,
    scratch_canonicalH2Polynomial_zero, scratch_projectedHermiteKernel_zero,
    map_one, mul_one]
  apply integral_congr_ae
  filter_upwards with z
  ring

/-- Arithmetic for the degree-zero `h₁` remainder: the inverse-square radial moment cancels the
outer factor `N`, leaving the quadratic angular Taylor decay. -/
lemma scratch_canonicalH1_zero_explicit_remainder_le_nsq
    {N : ℕ} (hN : 0 < N) {C I T : ℝ}
    (hC : 0 ≤ C) (hI : 0 ≤ I) (hT : 0 ≤ T)
    (hTle :
      T ≤ ((4 : ℝ) ^ 2 * (4 * ((4 : ℕ).factorial : ℝ)) +
        (Real.sqrt (4 * ((16 : ℕ).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
          (2 : ℝ) ^ 2) / ((N + 2 : ℕ) : ℝ) ^ 2) :
    (N : ℝ) * (2 / ((N + 2 : ℕ) : ℝ)) * (I * (C * T)) ≤
      (2 * C *
        ((4 : ℝ) ^ 2 * (4 * ((4 : ℕ).factorial : ℝ)) +
          (Real.sqrt (4 * ((16 : ℕ).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            (2 : ℝ) ^ 2) + 1) *
        I / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  let n : ℝ := ((N + 2 : ℕ) : ℝ)
  let E : ℝ :=
    (4 : ℝ) ^ 2 * (4 * ((4 : ℕ).factorial : ℝ)) +
      (Real.sqrt (4 * ((16 : ℕ).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
        (2 : ℝ) ^ 2
  have hn : 0 < n := by dsimp [n]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hNn : (N : ℝ) ≤ n := by
    dsimp [n]
    norm_num
  have hfac : (N : ℝ) * (2 / n) ≤ 2 := by
    calc
      (N : ℝ) * (2 / n) ≤ n * (2 / n) := by
        gcongr
      _ = 2 := by field_simp
  have hTle' : T ≤ E / n ^ 2 := by simpa [E, n] using hTle
  calc
    (N : ℝ) * (2 / ((N + 2 : ℕ) : ℝ)) * (I * (C * T)) =
        ((N : ℝ) * (2 / n)) * (I * (C * T)) := by rfl
    _ ≤ 2 * (I * (C * (E / n ^ 2))) := by
      gcongr
    _ = (2 * C * E) * I / n ^ 2 := by ring
    _ ≤ (2 * C * E + 1) * I / n ^ 2 := by
      gcongr
      linarith
    _ = _ := by rfl

/-- The degree-zero `h₁` term differs from its quadratic angular Taylor polynomial by `O(n⁻²)`.
The two inverse radii are kept through the polar estimate, so the error is `O(n⁻²)`. -/
lemma scratch_exists_canonicalH1_zero_polynomialized_remainder_le_nsq :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ}, 0 < N → 32 ≤ N + 1 →
      ∃ p1 : MvPolynomial (Fin 3) ℝ, p1.totalDegree ≤ 4 ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      |(N : ℝ) *
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f (normalizePi z.1) * f (normalizePi z.2) *
              (Real.sqrt (max
                (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ *
              (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) -
        (N : ℝ) *
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f (normalizePi z.1) * f (normalizePi z.2) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                  (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 *
              (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))| ≤
        K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
          ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨p, C, hC, hpdeg, hangular⟩ :=
    exists_sphere_invSqrt_polynomial_remainder_quadratic_form_le 2 (by omega)
  let E : ℝ :=
    (4 : ℝ) ^ 2 * (4 * ((4 : ℕ).factorial : ℝ)) +
      (Real.sqrt (4 * ((16 : ℕ).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
        (2 : ℝ) ^ 2
  let K : ℝ := 2 * C * E + 1
  have hK : 0 < K := by dsimp [K, E]; positivity
  refine ⟨K, hK, ?_⟩
  intro N hN hdim
  let p1 : MvPolynomial (Fin 3) ℝ := Polynomial.aeval (MvPolynomial.X 2) p
  have hp1 : p1.totalDegree ≤ 4 :=
    (totalDegree_polynomial_aeval_X_real_le p 2).trans hpdeg
  refine ⟨p1, hp1, ?_⟩
  intro f hfmeas hf
  let n : ℕ := N + 2
  let σ : Measure (Fin n → ℝ) := sphereLaw n
  let γ : Measure (Fin n → ℝ) := gaussianPi n
  let ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => y ⬝ᵥ x
  let s : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    (Real.sqrt (max (1 - (ρ x y) ^ 2) 0))⁻¹
  let R : (Fin n → ℝ) → ℝ := fun x => (radialNorm x)⁻¹
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    |f x| * |f y| * |s x y - p.eval (ρ x y)|
  let I : ℝ := ∫ θ : Fin n → ℝ, |f θ| ^ 2 ∂σ
  let T : ℝ :=
    (2 / ((N + 1 : ℕ) : ℝ)) ^ 2 *
        (4 * ((2 * 2).factorial : ℝ)) +
      (Real.sqrt (4 * ((8 * 2).factorial : ℝ)) *
        Real.sqrt ((2 / (n : ℝ)) ^ (4 * 2))) ^ (1 / (2 : ℝ))
  let A : ℝ := I * (C * T)
  let B : ℝ := 2 / (n : ℝ)
  obtain ⟨hGint0, hGle0⟩ := hangular (m := N + 1) hdim hfmeas hf
  have hn_eq : N + 1 + 1 = N + 2 := by omega
  have hGmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2) := by
    dsimp [G, s, ρ]
    fun_prop
  have hGint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      (σ.prod σ) := by
    simpa only [G, s, ρ, n, σ, hn_eq] using hGint0
  have hGnonneg : ∀ x y, 0 ≤ G x y := by
    intro x y
    dsimp [G]
    positivity
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg (fun x => sq_nonneg _)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hGle : (∫ z, G z.1 z.2 ∂(σ.prod σ)) ≤ A := by
    simpa only [G, s, ρ, n, σ, I, T, A, hn_eq] using hGle0
  have hRmeas : Measurable R := measurable_radialNorm.inv
  have hRinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      R ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = R x := by
    intro Q x
    dsimp [R]
    rw [radialNorm_mulVec]
    exact isCoIsometry_transpose
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
  have hRnonneg : ∀ x, 0 ≤ R x := fun x =>
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRsq : Integrable (fun x => R x ^ 2) γ := by
    have h : Integrable
        (fun x : Fin n → ℝ => radialNorm x ^ (-(2 : ℝ))) (gaussianPi n) := by
      simpa [radialNorm_eq_euclideanNorm] using
        (integrable_inv_natPow_gaussianPi (n := n) (q := 2) (by omega))
    change Integrable (fun x : Fin n → ℝ => (radialNorm x)⁻¹ ^ 2)
      (gaussianPi n)
    convert h using 1
    funext x
    have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
    rw [Real.rpow_neg hr, Real.rpow_two]
    simp [pow_two]
  have hRle : (∫ x, R x ^ 2 ∂γ) ≤ B := by
    have h := integral_inv_even_gaussianPi_le (n := n) (j := 1) (by omega)
    change (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ^ 2 ∂(gaussianPi n)) ≤
      2 / (n : ℝ)
    calc
      (∫ x : Fin n → ℝ, (radialNorm x)⁻¹ ^ 2 ∂(gaussianPi n)) =
          ∫ x, radialNorm x ^ (-(2 : ℝ)) ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards with x
        have hr : 0 ≤ radialNorm x := Real.sqrt_nonneg _
        rw [Real.rpow_neg hr, Real.rpow_two]
        simp [pow_two]
      _ ≤ 2 / (n : ℝ) := by
        simpa [radialNorm_eq_euclideanNorm] using h
  have hsource := lintegral_prod_normalizePi_mul_invariantWeight_le
    (N := n) (G := G) (R := R) (by omega) hGmeas hGint hGnonneg
    hRmeas hRinv hRnonneg hRsq hB hGle hRle
  let Wp : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    f (normalizePi z.1) * f (normalizePi z.2) *
      p.eval (ρ (normalizePi z.1) (normalizePi z.2)) * R z.1 * R z.2
  let Ws : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    f (normalizePi z.1) * f (normalizePi z.2) *
      s (normalizePi z.1) (normalizePi z.2) * R z.1 * R z.2
  let e : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z => Ws z - Wp z
  have hemeas : Measurable e := by
    have hn1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        normalizePi z.1) := measurable_normalizePi.comp measurable_fst
    have hn2 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        normalizePi z.2) := measurable_normalizePi.comp measurable_snd
    have hf1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        f (normalizePi z.1)) := hfmeas.comp hn1
    have hf2 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        f (normalizePi z.2)) := hfmeas.comp hn2
    have hrho : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        normalizePi z.2 ⬝ᵥ normalizePi z.1) := by fun_prop
    have hs0 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        (Real.sqrt (max
          (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹) := by
      fun_prop
    have hR1 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => R z.1) :=
      hRmeas.comp measurable_fst
    have hR2 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => R z.2) :=
      hRmeas.comp measurable_snd
    have hp0 : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        p.eval (normalizePi z.2 ⬝ᵥ normalizePi z.1)) :=
      (Polynomial.continuous_eval₂ p (RingHom.id ℝ)).measurable.comp hrho
    dsimp only [e, Ws, Wp, s, ρ]
    exact ((((hf1.mul hf2).mul hs0).mul hR1).mul hR2).sub
      (((((hf1.mul hf2).mul hp0).mul hR1).mul hR2))
  have he_abs (x y : Fin n → ℝ) :
      |e (x, y)| = G (normalizePi x) (normalizePi y) * R x * R y := by
    have hRx : 0 ≤ R x := hRnonneg x
    have hRy : 0 ≤ R y := hRnonneg y
    dsimp only [e, Ws, Wp, G]
    rw [show
      f (normalizePi x) * f (normalizePi y) *
            p.eval (ρ (normalizePi x) (normalizePi y)) * R x * R y =
        f (normalizePi x) * f (normalizePi y) *
            p.eval (ρ (normalizePi x) (normalizePi y)) * R x * R y by rfl]
    have hfactor :
        f (normalizePi x) * f (normalizePi y) *
              s (normalizePi x) (normalizePi y) * R x * R y -
            f (normalizePi x) * f (normalizePi y) *
              p.eval (ρ (normalizePi x) (normalizePi y)) * R x * R y =
          f (normalizePi x) * f (normalizePi y) *
            (s (normalizePi x) (normalizePi y) -
              p.eval (ρ (normalizePi x) (normalizePi y))) * R x * R y := by
      ring
    rw [hfactor, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hRx, abs_of_nonneg hRy]
  have hbound :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal |e (x, y)| ∂γ ∂γ) ≤
        ENNReal.ofReal (B * A) := by
    simpa only [he_abs] using hsource
  obtain ⟨heint, heabs⟩ :=
    integrable_and_abs_integral_prod_le_of_lintegral_abs_le_ofReal
      hemeas (mul_nonneg hB hA) hbound
  have hfint : Integrable f σ :=
    hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hbaseInt : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f z.1 * f z.2)
      (σ.prod σ) := hfint.mul_prod hfint
  have hpInt := integrable_mul_polynomial_eval_dotProduct_sphere
    (G := fun x y => f x * f y) (by omega : 0 < n)
    (by fun_prop : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f z.1 * f z.2))
    hbaseInt p
  have hRint : Integrable R γ :=
    ((memLp_two_iff_integrable_sq hRmeas.aestronglyMeasurable).2 hRsq).integrable
      (by norm_num : (1 : ENNReal) ≤ 2)
  have hWpint : Integrable Wp (γ.prod γ) := by
    have h := integrable_prod_normalizePi_mul_invariantWeights
      (N := n) (G := fun x y => f x * f y * p.eval (y ⬝ᵥ x))
      (Ra := R) (Rb := R) (by omega) (by fun_prop) hpInt
      hRmeas hRmeas hRinv hRinv hRint hRint hRnonneg hRnonneg
    simpa [Wp, ρ, γ] using h
  have hWsint : Integrable Ws (γ.prod γ) := by
    apply (heint.add hWpint).congr
    filter_upwards with z
    change (Ws z - Wp z) + Wp z = Ws z
    ring
  have hdiff :
      (∫ z, Ws z ∂(γ.prod γ)) - ∫ z, Wp z ∂(γ.prod γ) =
        ∫ z, e z ∂(γ.prod γ) := by
    rw [integral_sub hWsint hWpint]
  have hTle := invSqrt_remainder_scalar_le (N := N) (M := 2) hN
  have hTle' : T ≤ E / (n : ℝ) ^ 2 := by
    calc
      T ≤ (4 : ℝ) ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2 *
            (4 * ((2 * 2).factorial : ℝ)) +
          (Real.sqrt (4 * ((8 * 2).factorial : ℝ))) ^ (1 / (2 : ℝ)) *
            ((2 : ℝ) ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2) := by
        simpa only [T, n] using hTle
      _ = E / (n : ℝ) ^ 2 := by
        dsimp [E, n]
        ring
  have hend := scratch_canonicalH1_zero_explicit_remainder_le_nsq
    hN hC hI hT hTle'
  have hWp_eq :
      (∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          f (normalizePi z.1) * f (normalizePi z.2) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 *
            (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
          ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))) =
        ∫ z, Wp z ∂(γ.prod γ) := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [Wp, p1, ρ, R, n, γ]
    rw [eval_polynomial_aeval_X_real, canonicalCoordinates_two]
  calc
    |(N : ℝ) *
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f (normalizePi z.1) * f (normalizePi z.2) *
              (Real.sqrt (max
                (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ *
              (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2))) -
        (N : ℝ) *
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f (normalizePi z.1) * f (normalizePi z.2) *
              MvPolynomial.eval
                (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                  (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 *
              (radialNorm z.1)⁻¹ * (radialNorm z.2)⁻¹
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))| =
        |(N : ℝ) * (∫ z, e z ∂(γ.prod γ))| := by
      rw [← hdiff, hWp_eq]
      change |(N : ℝ) * (∫ z, Ws z ∂(γ.prod γ)) -
          (N : ℝ) * (∫ z, Wp z ∂(γ.prod γ))| =
        |(N : ℝ) * ((∫ z, Ws z ∂(γ.prod γ)) -
          ∫ z, Wp z ∂(γ.prod γ))|
      ring_nf
    _ = (N : ℝ) * |∫ z, e z ∂(γ.prod γ)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    _ ≤ (N : ℝ) * (B * A) := by
      gcongr
    _ = (N : ℝ) * (2 / (n : ℝ)) * (I * (C * T)) := by
      dsimp [B, A]
      ring
    _ ≤ K * I / (n : ℝ) ^ 2 := by
      simpa [K, E, n] using hend
    _ = K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
          ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2 := by rfl

/-- At degree zero the signed post-limit form is a degree-four zonal quadratic form up to
`O(n⁻²)`. The `h₂` and `h₃` terms are exact constants; the whole error comes from the `h₁` Taylor
replacement. -/
lemma scratch_exists_canonicalPostLimit_zero_polynomial_remainder_le_nsq :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ}, 0 < N → 32 ≤ N + 1 →
      ∃ q : Polynomial ℝ, q.degree ≤ (4 : WithBot ℕ) ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      |canonicalPostLimitQuadraticForm N 0 f -
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1)
            ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2)))| ≤
        K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
          ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨K, hK, hH1⟩ :=
    scratch_exists_canonicalH1_zero_polynomialized_remainder_le_nsq
  refine ⟨K, hK, ?_⟩
  intro N hN hdim
  obtain ⟨p1, hp1, hrem⟩ := hH1 hN hdim
  let p2 : MvPolynomial (Fin 3) ℝ := 1
  have hp2 : p2.totalDegree ≤ 4 := by simp [p2]
  obtain ⟨q, hq, hassembly⟩ :=
    exists_signedPostLimitPolynomial_quadraticForm
      (N := N) (k := 0) (D := 4) p1 p2 (by omega) hp1 hp2
  refine ⟨q, hq, ?_⟩
  intro f hfmeas hf
  let n : ℕ := N + 2
  let σ : Measure (Fin n → ℝ) := sphereLaw n
  let γ : Measure (Fin n → ℝ) := gaussianPi n
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y => f x * f y
  let S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x y =>
    F x y * (Real.sqrt (max (1 - (y ⬝ᵥ x) ^ 2) 0))⁻¹
  let R : (Fin n → ℝ) → ℝ := fun x => (radialNorm x)⁻¹
  let O : (Fin n → ℝ) → ℝ := fun _ => 1
  let W1 : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    S (normalizePi z.1) (normalizePi z.2) * R z.1 * R z.2
  let W2 : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    F (normalizePi z.1) (normalizePi z.2) * R z.1
  let W3 : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    F (normalizePi z.1) (normalizePi z.2)
  let WP : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun z =>
    F (normalizePi z.1) (normalizePi z.2) *
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
          (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 * R z.1 * R z.2
  have hfint : Integrable f σ :=
    hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hFmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F z.1 z.2) := by
    dsimp [F]
    exact (hfmeas.comp measurable_fst).mul (hfmeas.comp measurable_snd)
  have hFint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F z.1 z.2)
      (σ.prod σ) := hfint.mul_prod hfint
  have hfsq : Integrable (fun x : Fin n → ℝ => |f x| ^ 2) σ := by
    simpa [σ, sq_abs] using hf.integrable_sq
  have hSabs : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        |f z.1| * |f z.2| *
          (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹)
      (σ.prod σ) := by
    simpa [n, σ] using
      (integrable_sphere_double_schur_singular_kernel
        (m := N + 1) (by omega) hfmeas hfsq)
  have hSmeas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => S z.1 z.2) := by
    dsimp [S, F]
    fun_prop
  have hSint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => S z.1 z.2)
      (σ.prod σ) := by
    apply hSabs.mono' hSmeas.aestronglyMeasurable
    filter_upwards with z
    have hs0 : 0 ≤ (Real.sqrt (max (1 - (z.2 ⬝ᵥ z.1) ^ 2) 0))⁻¹ := by
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0]
  have hRmeas : Measurable R := measurable_radialNorm.inv
  have hOmeas : Measurable O := measurable_const
  have hRinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      R ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = R x := by
    intro Q x
    dsimp [R]
    rw [radialNorm_mulVec]
    exact isCoIsometry_transpose
      ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
  have hOinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∀ x,
      O ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ x) = O x := by
    simp [O]
  have hRint : Integrable R γ := by
    simpa [R, γ] using
      (integrable_radialNorm_pow_div (N := n) (d := 0) (by omega))
  have hOint : Integrable O γ := integrable_const 1
  have hRnonneg : ∀ x, 0 ≤ R x := fun x =>
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hOnonneg : ∀ x, 0 ≤ O x := fun _ => zero_le_one
  have hW1 : Integrable W1 (γ.prod γ) := by
    simpa [W1, γ] using
      (integrable_prod_normalizePi_mul_invariantWeights
        (N := n) (G := S) (Ra := R) (Rb := R) (by omega)
        hSmeas hSint hRmeas hRmeas hRinv hRinv hRint hRint
        hRnonneg hRnonneg)
  have hW2 : Integrable W2 (γ.prod γ) := by
    have h := integrable_prod_normalizePi_mul_invariantWeights
      (N := n) (G := F) (Ra := R) (Rb := O) (by omega)
      hFmeas hFint hRmeas hOmeas hRinv hOinv hRint hOint
      hRnonneg hOnonneg
    apply h.congr
    filter_upwards with z
    simp [W2, O]
  have hW3 : Integrable W3 (γ.prod γ) := by
    have h := integrable_prod_normalizePi_mul_invariantWeights
      (N := n) (G := F) (Ra := O) (Rb := O) (by omega)
      hFmeas hFint hOmeas hOmeas hOinv hOinv hOint hOint
      hOnonneg hOnonneg
    apply h.congr
    filter_upwards with z
    simp [W3, O]
  let meanR : ℝ := ∫ u : Fin (N + 1) → ℝ,
    radialNorm u ∂(gaussianPi (N + 1))
  have hcanon : canonicalPostLimitQuadraticForm N 0 f =
      (N : ℝ) * (∫ z, W1 z ∂(γ.prod γ)) -
        (2 * meanR) * (∫ z, W2 z ∂(γ.prod γ)) +
          ∫ z, W3 z ∂(γ.prod γ) := by
    rw [scratch_canonicalPostLimitQuadraticForm_zero]
    calc
      (∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
          (N : ℝ) * f (normalizePi z.1) * f (normalizePi z.2) *
                (Real.sqrt (max
                  (1 - (normalizePi z.2 ⬝ᵥ normalizePi z.1) ^ 2) 0))⁻¹ /
                (radialNorm z.1 * radialNorm z.2) -
              (2 * (∫ u : Fin (N + 1) → ℝ,
                radialNorm u ∂(gaussianPi (N + 1)))) *
                f (normalizePi z.1) * f (normalizePi z.2) / radialNorm z.1 +
              f (normalizePi z.1) * f (normalizePi z.2)
            ∂((gaussianPi (N + 2)).prod (gaussianPi (N + 2)))) =
          ∫ z, (N : ℝ) * W1 z - (2 * meanR) * W2 z + W3 z
            ∂(γ.prod γ) := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp [W1, W2, W3, S, F, R, meanR, n, γ]
        rw [div_eq_mul_inv, mul_inv]
        ring
      _ = (N : ℝ) * (∫ z, W1 z ∂(γ.prod γ)) -
          (2 * meanR) * (∫ z, W2 z ∂(γ.prod γ)) +
            ∫ z, W3 z ∂(γ.prod γ) := by
        have h12 : Integrable
            (fun z => (N : ℝ) * W1 z - (2 * meanR) * W2 z) (γ.prod γ) :=
          (hW1.const_mul _).sub (hW2.const_mul _)
        calc
          (∫ z, (N : ℝ) * W1 z - (2 * meanR) * W2 z + W3 z
              ∂(γ.prod γ)) =
            (∫ z, (N : ℝ) * W1 z - (2 * meanR) * W2 z ∂(γ.prod γ)) +
              ∫ z, W3 z ∂(γ.prod γ) := integral_add h12 hW3
          _ = ((∫ z, (N : ℝ) * W1 z ∂(γ.prod γ)) -
                ∫ z, (2 * meanR) * W2 z ∂(γ.prod γ)) +
              ∫ z, W3 z ∂(γ.prod γ) := by
            rw [integral_sub (hW1.const_mul _) (hW2.const_mul _)]
          _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hassembly := hassembly F hFmeas hFint
  have hWPdiv :
      (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          F (normalizePi z.1) (normalizePi z.2) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm z.1) (radialNorm z.2)
                (normalizePi z.2 ⬝ᵥ normalizePi z.1)) p1 /
              (radialNorm z.1 * radialNorm z.2) ∂(γ.prod γ)) =
        ∫ z, WP z ∂(γ.prod γ) := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp [WP, R]
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hassembly' :
      (N : ℝ) * (∫ z, WP z ∂(γ.prod γ)) -
        (2 * meanR) * (∫ z, W2 z ∂(γ.prod γ)) +
          ∫ z, W3 z ∂(γ.prod γ) =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1) ∂(σ.prod σ) := by
    rw [← hWPdiv]
    simpa only [F, W2, W3, R, p2, meanR, n, σ, γ,
      map_one, mul_one, div_eq_mul_inv,
      scratch_projectedHermiteKernel_zero] using hassembly
  have hrem' := hrem f hfmeas hf
  have hremWP :
      |(N : ℝ) * (∫ z, W1 z ∂(γ.prod γ)) -
        (N : ℝ) * (∫ z, WP z ∂(γ.prod γ))| ≤
        K * (∫ θ : Fin n → ℝ, |f θ| ^ 2 ∂σ) / (n : ℝ) ^ 2 := by
    simpa only [W1, WP, S, F, R, n, σ, γ, div_eq_mul_inv] using hrem'
  rw [hcanon, ← hassembly']
  convert hremWP using 1
  ring_nf

/-- At every Hermite level `k`, for `16 (k + 2) ≤ N + 1`, the canonical post-limit form agrees up to
`K ‖f‖₂² / n²` with the quadratic form of a zonal kernel `q(⟨x, y⟩)` of degree at most `5k + 6`
(degree four at level zero). This is the approximation of Proposition 6.2.1, with degree bound
`5k + 6` in place of the paper's `8k`; it is the input to the spectral transfer below. -/
lemma scratch_exists_canonicalPostLimitPolynomial_remainder_all_levels
    (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N : ℕ}, 0 < N → 16 * (k + 2) ≤ N + 1 →
      ∃ q : Polynomial ℝ,
      q.degree ≤ (5 * k + 6 : WithBot ℕ) ∧
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ), Measurable f →
      MemLp f 2 (sphereLaw (N + 2)) →
      |canonicalPostLimitQuadraticForm N k f -
          ∫ z : (Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ),
            f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1)
            ∂((sphereLaw (N + 2)).prod (sphereLaw (N + 2)))| ≤
        K * (∫ θ : Fin (N + 2) → ℝ, |f θ| ^ 2
          ∂(sphereLaw (N + 2))) / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨K, hK, hpost⟩ :=
      scratch_exists_canonicalPostLimit_zero_polynomial_remainder_le_nsq
    refine ⟨K, hK, ?_⟩
    intro N hN hdim
    obtain ⟨q, hq, hrem⟩ := hpost hN (by simpa using hdim)
    exact ⟨q, hq.trans (by norm_num), hrem⟩
  · have hk : 1 ≤ k := by omega
    obtain ⟨K, hK, hpost⟩ :=
      exists_canonicalPostLimitPolynomial_quadraticForm_remainder_le_nsq k hk
    refine ⟨K, hK, ?_⟩
    intro N hN hdim
    obtain ⟨q, hq, hrem⟩ := hpost hN hdim
    exact ⟨q, hq, hrem⟩

/-- The `Q_k` bound of Theorem 6.1 for continuous spherical sources: for `N ≥ N₀`, `Q_k` of
`G ∘ normalizePi` is at most `C ‖G ∘ normalizePi‖₂² / n²`. The proof combines the zonal
approximation of Proposition 6.2.1 with the bound for radial sources; the same post-limit
polynomial is used for the source and its level-matched radial section. -/
lemma scratch_exists_Qk_normalizePi_continuous_le_nsq
    (k : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (G : (Fin (N + 2) → ℝ) → ℝ), Continuous G →
      ∀ hf : MemLp (fun x => G (normalizePi x)) 2 (sphereLaw (N + 2)),
        Qk k (fun x => G (normalizePi x)) ≤
          C * ‖hf.toLp (fun x => G (normalizePi x))‖ ^ 2 /
            ((N + 2 : ℕ) : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hK, hpostAll⟩ :=
    scratch_exists_canonicalPostLimitPolynomial_remainder_all_levels k
  obtain ⟨Cq, hCq, hradialAll⟩ :=
    exists_Qk_radial_le_of_natDegree_le (5 * k + 6) k
  obtain ⟨n₀, Cn, hCn, hnormAll⟩ :=
    exists_norm_sq_polynomialGaussianL2_radialSection_le_spherePolynomialL2_zonal
      (5 * k + 6)
  let N₀ : ℕ := n₀ + 16 * (k + 2) + (20 * k + 37)
  let C : ℝ := 2 * K + 4 * Cq * Cn + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨N₀, C, hC, ?_⟩
  intro N hN₀ G hG hf
  let n : ℕ := N + 2
  have hN : 0 < N := by
    dsimp [N₀] at hN₀
    omega
  have hn : 0 < n := by
    dsimp [n]
    omega
  have hpostDim : 16 * (k + 2) ≤ N + 1 := by
    dsimp [N₀] at hN₀
    omega
  have hradialDim : 20 * k + 37 ≤ N := by
    dsimp [N₀] at hN₀
    omega
  have hnormDim : n₀ ≤ n := by
    dsimp [N₀] at hN₀
    dsimp [n]
    omega
  let i : Fin n := Fin.last (N + 1)
  let j : Fin n := Fin.castSucc (Fin.last N)
  have hij : i ≠ j := by
    dsimp [i, j, n]
    exact (Fin.castSucc_ne_last (Fin.last N)).symm
  let f : (Fin n → ℝ) → ℝ := fun x => G (normalizePi x)
  have hfmeas : Measurable f := by
    exact hG.measurable.comp measurable_normalizePi
  obtain ⟨q, hq, hpost⟩ := hpostAll hN hpostDim
  obtain ⟨p, hpdeg, hp, hspan⟩ :=
    exists_spherePolynomialLevelFamilies (n := n) (d := 5 * k + 6) hn
  obtain ⟨h, u, hu, hhdeg, huNorm, hquadIter⟩ :=
    exists_spherePolynomialLevel_oneVariable_quadratic_form_match
      hn hij p hpdeg hp hspan q hq f hf
  let zpoly : MvPolynomial (Fin n) ℝ :=
    spherePolynomialZonalSection h (Pi.single i 1)
  let G₂ : (Fin n → ℝ) → ℝ := fun x => MvPolynomial.eval x zpoly
  let prad : Polynomial ℝ := radialSectionPolynomial (n := n) h
  let f₂ : (Fin n → ℝ) → ℝ := fun x => G₂ (normalizePi x)
  have hG₂ : Continuous G₂ := by
    dsimp [G₂]
    exact MvPolynomial.continuous_eval zpoly
  have hf₂meas : Measurable f₂ :=
    hG₂.measurable.comp measurable_normalizePi
  obtain ⟨B₂, hB₂, hG₂bound⟩ := exists_bound_normalizePi_continuous hG₂
  have hf₂ : MemLp f₂ 2 (sphereLaw n) := by
    apply MemLp.of_bound hf₂meas.aestronglyMeasurable B₂
    exact ae_of_all _ hG₂bound
  have hpradDegree : prad.natDegree ≤ 5 * k + 6 := by
    exact (radialSectionPolynomial_natDegree_le h).trans
      (Polynomial.natDegree_le_iff_degree_le.mpr hhdeg)
  have hf₂radial :
      f₂ = radialPolynomialFunction prad i := by
    funext x
    symm
    exact radialPolynomialFunction_radialSection_eq_zonal_normalizePi
      hn h i x
  have huae : (fun x : Fin n → ℝ => u x) =ᵐ[sphereLaw n] G₂ := by
    have hcoe := (memLp_two_eval_sphereLaw hn zpoly).coeFn_toLp
    simpa [hu, spherePolynomialL2, G₂, zpoly] using hcoe
  have hf₂ae : (fun x : Fin n → ℝ => u x) =ᵐ[sphereLaw n] f₂ := by
    filter_upwards [huae, ae_dotProduct_self_sphereLaw hn] with x hux hx
    rw [hux]
    dsimp [f₂]
    congr 1
    simp [normalizePi, hx]
  have hfint : Integrable f (sphereLaw n) :=
    hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hf₂int : Integrable f₂ (sphereLaw n) :=
    hf₂.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hFint : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f z.1 * f z.2)
      ((sphereLaw n).prod (sphereLaw n)) := hfint.mul_prod hfint
  have hF₂int : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f₂ z.1 * f₂ z.2)
      ((sphereLaw n).prod (sphereLaw n)) := hf₂int.mul_prod hf₂int
  have hqFint := integrable_mul_polynomial_eval_dotProduct_sphere
    (G := fun x y => f x * f y) hn (by fun_prop : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f z.1 * f z.2)) hFint q
  have hqF₂int := integrable_mul_polynomial_eval_dotProduct_sphere
    (G := fun x y => f₂ x * f₂ y) hn (by fun_prop : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => f₂ z.1 * f₂ z.2)) hF₂int q
  have hquadF₂Iter :
      (∫ x, ∫ y, (u x) * (u y) * q.eval (x ⬝ᵥ y)
        ∂sphereLaw n ∂sphereLaw n) =
        ∫ x, ∫ y, f₂ x * f₂ y * q.eval (x ⬝ᵥ y)
          ∂sphereLaw n ∂sphereLaw n := by
    apply integral_congr_ae
    filter_upwards [hf₂ae] with x hx
    apply integral_congr_ae
    filter_upwards [hf₂ae] with y hy
    rw [hx, hy]
  have hquadProd :
      (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1)
          ∂((sphereLaw n).prod (sphereLaw n))) =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          f₂ z.1 * f₂ z.2 * q.eval (z.2 ⬝ᵥ z.1)
          ∂((sphereLaw n).prod (sphereLaw n)) := by
    calc
      (∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1)
          ∂((sphereLaw n).prod (sphereLaw n))) =
          ∫ x, ∫ y, f x * f y * q.eval (y ⬝ᵥ x)
            ∂sphereLaw n ∂sphereLaw n :=
        MeasureTheory.integral_prod _ hqFint
      _ = ∫ x, ∫ y, f₂ x * f₂ y * q.eval (y ⬝ᵥ x)
            ∂sphereLaw n ∂sphereLaw n := by
        simpa [dotProduct_comm] using hquadIter.trans hquadF₂Iter
      _ = ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          f₂ z.1 * f₂ z.2 * q.eval (z.2 ⬝ᵥ z.1)
          ∂((sphereLaw n).prod (sphereLaw n)) :=
        (MeasureTheory.integral_prod _ hqF₂int).symm
  have hfnorm :
      ‖hf.toLp f‖ ^ 2 = ∫ x, |f x| ^ 2 ∂sphereLaw n := by
    have hinner :
        ‖hf.toLp f‖ ^ 2 = ⟪hf.toLp f, hf.toLp f⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hinner, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    have hx' : (hf.toLp f : (Fin n → ℝ) → ℝ) x = f x := by
      change (hf.toLp (fun x => G (normalizePi x)) :
        (Fin n → ℝ) → ℝ) x = G (normalizePi x) at hx
      exact hx
    simp [hx', sq_abs]
  have hf₂norm :
      ‖u‖ ^ 2 = ∫ x, |f₂ x| ^ 2 ∂sphereLaw n := by
    let hf₂Lp : MemLp (fun x : Fin n → ℝ => u x) 2 (sphereLaw n) := Lp.memLp u
    have hinner : ‖u‖ ^ 2 = ⟪u, u⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hinner, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂ae] with x hx
    simp [hx, sq_abs]
  have hpostF := hpost f hfmeas hf
  have hpostF₂ := hpost f₂ hf₂meas hf₂
  have hQF := scratch_Qk_normalizePi_continuous_eq_canonicalPostLimit
    (k := k) hN hG
  have hQF₂ := scratch_Qk_normalizePi_continuous_eq_canonicalPostLimit
    (k := k) hN hG₂
  have hradial := hradialAll N prad hpradDegree (l := i) (by
    exact le_trans (by omega : 4 * (prad.natDegree + 3) + 1 ≤ 20 * k + 37)
      hradialDim)
  have hnorm := hnormAll hnormDim hn i h
    (Polynomial.natDegree_le_iff_degree_le.mpr hhdeg)
  let I : ℝ := ‖hf.toLp f‖ ^ 2
  let I₂ : ℝ := ‖u‖ ^ 2
  let R : ℝ := ((N + 2 : ℕ) : ℝ) ^ 2
  let Z : ℝ := ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
    f z.1 * f z.2 * q.eval (z.2 ⬝ᵥ z.1)
    ∂((sphereLaw n).prod (sphereLaw n))
  let Z₂ : ℝ := ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
    f₂ z.1 * f₂ z.2 * q.eval (z.2 ⬝ᵥ z.1)
    ∂((sphereLaw n).prod (sphereLaw n))
  have hpostF' :
      |canonicalPostLimitQuadraticForm N k f - Z| ≤ K * I / R := by
    simpa [n, f, I, R, Z, hfnorm] using hpostF
  have hpostF₂' :
      |canonicalPostLimitQuadraticForm N k f₂ - Z₂| ≤ K * I₂ / R := by
    simpa [n, I₂, R, Z₂, hf₂norm] using hpostF₂
  have hZ : Z = Z₂ := by simpa [Z, Z₂] using hquadProd
  have hcompare :
      canonicalPostLimitQuadraticForm N k f ≤
        canonicalPostLimitQuadraticForm N k f₂ + K * I / R + K * I₂ / R := by
    have hleft : canonicalPostLimitQuadraticForm N k f - Z ≤ K * I / R :=
      (le_abs_self _).trans hpostF'
    have hright : Z₂ - canonicalPostLimitQuadraticForm N k f₂ ≤ K * I₂ / R := by
      calc
        Z₂ - canonicalPostLimitQuadraticForm N k f₂ ≤
            |Z₂ - canonicalPostLimitQuadraticForm N k f₂| := le_abs_self _
        _ = |canonicalPostLimitQuadraticForm N k f₂ - Z₂| := abs_sub_comm _ _
        _ ≤ K * I₂ / R := hpostF₂'
    rw [hZ] at hleft
    linarith
  have hI₂I : I₂ ≤ I := by
    dsimp [I₂, I]
    exact pow_le_pow_left₀ (norm_nonneg u) huNorm 2
  have hradial' :
      Qk k f₂ ≤ 4 * (Cq * Cn * I₂) / R := by
    rw [hf₂radial]
    calc
      Qk k (radialPolynomialFunction prad i) ≤
          4 * (Cq * ‖polynomialGaussianL2 prad‖ ^ 2) / R := by
        simpa [R] using hradial
      _ ≤ 4 * (Cq * (Cn * I₂)) / R := by
        gcongr
        simpa [prad, zpoly, hu, I₂] using hnorm
      _ = 4 * (Cq * Cn * I₂) / R := by ring
  have hR : 0 < R := by
    dsimp [R]
    positivity
  calc
    Qk k (fun x => G (normalizePi x)) =
        canonicalPostLimitQuadraticForm N k f := by simpa [f] using hQF
    _ ≤ canonicalPostLimitQuadraticForm N k f₂ + K * I / R + K * I₂ / R :=
      hcompare
    _ = Qk k f₂ + K * I / R + K * I₂ / R := by rw [← hQF₂]
    _ ≤ 4 * (Cq * Cn * I₂) / R + K * I / R + K * I₂ / R := by
      gcongr
    _ ≤ (4 * Cq * Cn + 2 * K) * I / R := by
      have hI : 0 ≤ I := by dsimp [I]; positivity
      have hI₂ : 0 ≤ I₂ := by dsimp [I₂]; positivity
      have hCq0 : 0 ≤ Cq := hCq.le
      have hCn0 : 0 ≤ Cn := hCn.le
      have hK0 : 0 ≤ K := hK.le
      calc
        4 * (Cq * Cn * I₂) / R + K * I / R + K * I₂ / R ≤
            4 * (Cq * Cn * I) / R + K * I / R + K * I / R := by
          gcongr
        _ = (4 * Cq * Cn + 2 * K) * I / R := by ring
    _ ≤ C * I / R := by
      have hI : 0 ≤ I := by dsimp [I]; positivity
      apply div_le_div_of_nonneg_right _ hR.le
      apply mul_le_mul_of_nonneg_right _ hI
      dsimp [C]
      linarith
    _ = C * ‖hf.toLp (fun x => G (normalizePi x))‖ ^ 2 /
          ((N + 2 : ℕ) : ℝ) ^ 2 := by rfl

lemma scratch_top_defect_sq_le_restriction_global
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖levelProjL2 (n := m) k (levelDefect k f A hres)‖ ^ 2 ≤
      2 * ‖hres.toLp (restrictFun A f)‖ ^ 2 + 2 * ‖hf.toLp f‖ ^ 2 := by
  classical
  let U : (Fin k → Fin m) → ℝ :=
    barycenter k (restrictFun A f)
  let V : (Fin k → Fin m) → ℝ :=
    applyRectTensor A (barycenter k f)
  have hsum :
      (∑ J : Fin k → Fin m, (U J - V J) ^ 2) ≤
          2 * (∑ J : Fin k → Fin m, (U J) ^ 2) +
            2 * (∑ J : Fin k → Fin m, (V J) ^ 2) := by
    calc
      (∑ J : Fin k → Fin m, (U J - V J) ^ 2) ≤
          ∑ J : Fin k → Fin m, (2 * (U J) ^ 2 + 2 * (V J) ^ 2) := by
        apply Finset.sum_le_sum
        intro J hJ
        dsimp [U, V]
        nlinarith [sq_nonneg (barycenter k (restrictFun A f) J +
          applyRectTensor A (barycenter k f) J)]
      _ = 2 * (∑ J : Fin k → Fin m, (U J) ^ 2) +
          2 * (∑ J : Fin k → Fin m, (V J) ^ 2) := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.mul_sum]
  have hfac : 0 < (Nat.factorial k : ℝ) := by positivity
  have hfacInv : 0 ≤ (Nat.factorial k : ℝ)⁻¹ := by positivity
  have hU :
      (∑ J : Fin k → Fin m, (U J) ^ 2) ≤
        (Nat.factorial k : ℝ) * ‖hres.toLp (restrictFun A f)‖ ^ 2 := by
    rw [show (∑ J : Fin k → Fin m, (U J) ^ 2) =
        hsNormSqBarycenter k (restrictFun A f) by rfl,
      hsNormSqBarycenter_eq_factorial_mul_levelProj k (restrictFun A f) hres]
    exact mul_le_mul_of_nonneg_left
      (norm_sq_levelProjL2_le_norm_sq (hres.toLp (restrictFun A f)))
      (le_of_lt hfac)
  have hVcontract :
      (∑ J : Fin k → Fin m, (V J) ^ 2) ≤
        ∑ I : Fin k → Fin n, (barycenter k f I) ^ 2 := by
    dsimp [V]
    rw [norm_sq_applyRectTensor_eq_norm_sq_applyTensor hA]
    exact sum_sq_applyTensor_le_of_symmetric_idempotent
      (A.transpose * A)
      (by rw [Matrix.transpose_mul, Matrix.transpose_transpose])
      (by
        calc
          (A.transpose * A) * (A.transpose * A) =
              A.transpose * ((A * A.transpose) * A) := by
                simp only [Matrix.mul_assoc]
          _ = A.transpose * A := by rw [hA, Matrix.one_mul])
      (barycenter k f)
  have hV :
      (∑ J : Fin k → Fin m, (V J) ^ 2) ≤
        (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2 := by
    calc
      (∑ J : Fin k → Fin m, (V J) ^ 2) ≤
          ∑ I : Fin k → Fin n, (barycenter k f I) ^ 2 := hVcontract
      _ = hsNormSqBarycenter k f := by rfl
      _ = (Nat.factorial k : ℝ) *
          ‖levelProjL2 (n := n) k (hf.toLp f)‖ ^ 2 := by
        exact hsNormSqBarycenter_eq_factorial_mul_levelProj k f hf
      _ ≤ (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (norm_sq_levelProjL2_le_norm_sq (hf.toLp f))
          (le_of_lt hfac)
  have hscaledU :
      (Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m, (U J) ^ 2) ≤
        ‖hres.toLp (restrictFun A f)‖ ^ 2 := by
    calc
      (Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m, (U J) ^ 2) ≤
          (Nat.factorial k : ℝ)⁻¹ *
            ((Nat.factorial k : ℝ) * ‖hres.toLp (restrictFun A f)‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hU hfacInv
      _ = ‖hres.toLp (restrictFun A f)‖ ^ 2 := by
        field_simp
  have hscaledV :
      (Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m, (V J) ^ 2) ≤
        ‖hf.toLp f‖ ^ 2 := by
    calc
      (Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m, (V J) ^ 2) ≤
          (Nat.factorial k : ℝ)⁻¹ *
            ((Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left hV hfacInv
      _ = ‖hf.toLp f‖ ^ 2 := by
        field_simp
  rw [norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum A hA f hf hres]
  calc
    (Nat.factorial k : ℝ)⁻¹ *
        ∑ J : Fin k → Fin m, (barycenter k (restrictFun A f) J -
          applyRectTensor A (barycenter k f) J) ^ 2 ≤
        (Nat.factorial k : ℝ)⁻¹ *
          (2 * (∑ J : Fin k → Fin m, (U J) ^ 2) +
            2 * (∑ J : Fin k → Fin m, (V J) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (by simpa [U, V] using hsum) hfacInv
    _ = 2 * ((Nat.factorial k : ℝ)⁻¹ *
          (∑ J : Fin k → Fin m, (U J) ^ 2)) +
        2 * ((Nat.factorial k : ℝ)⁻¹ *
          (∑ J : Fin k → Fin m, (V J) ^ 2)) := by ring
    _ ≤ 2 * ‖hres.toLp (restrictFun A f)‖ ^ 2 +
        2 * ‖hf.toLp f‖ ^ 2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hscaledU (by norm_num))
        (mul_le_mul_of_nonneg_left hscaledV (by norm_num))

/-- A triangle estimate for the top component of the level defect: the top component is linear in
the source before its Hilbert–Schmidt norm is squared. Used in the quantitative `L²`
approximation step. -/
lemma scratch_top_levelDefectSq_sub_split_le
    {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n)) (hg : MemLp g 2 (gaussianPi n))
    (hresf : MemLp (restrictFun A f) 2 (gaussianPi m))
    (hresg : MemLp (restrictFun A g) 2 (gaussianPi m)) :
    ‖levelProjL2 (n := m) k (levelDefect k f A hresf)‖ ^ 2 ≤
      2 * ‖levelProjL2 (n := m) k (levelDefect k g A hresg)‖ ^ 2 +
      2 * ‖levelProjL2 (n := m) k
        (levelDefect k (f - g) A (hresf.sub hresg))‖ ^ 2 := by
  classical
  let e : (Fin n → ℝ) → ℝ := f - g
  have he : MemLp e 2 (gaussianPi n) := hf.sub hg
  have hrese : MemLp (restrictFun A e) 2 (gaussianPi m) := hresf.sub hresg
  have hbar : barycenter k e = barycenter k f - barycenter k g :=
    barycenter_sub_of_memLp (k := k) f g hf hg
  have hbarres :
      barycenter k (restrictFun A e) =
        barycenter k (restrictFun A f) - barycenter k (restrictFun A g) :=
    barycenter_sub_of_memLp (k := k)
      (restrictFun A f) (restrictFun A g) hresf hresg
  rw [norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum A hA f hf hresf]
  rw [norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum A hA g hg hresg]
  change
    (Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m,
      (barycenter k (restrictFun A f) J -
        applyRectTensor A (barycenter k f) J) ^ 2) ≤
      2 * ((Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A g) J -
          applyRectTensor A (barycenter k g) J) ^ 2)) +
      2 * ‖levelProjL2 (n := m) k (levelDefect k e A hrese)‖ ^ 2
  rw [norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum A hA e he hrese]
  have hsum :
      (∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A f) J -
          applyRectTensor A (barycenter k f) J) ^ 2) ≤
      2 * ((∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A g) J -
          applyRectTensor A (barycenter k g) J) ^ 2) +
      (∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A e) J -
          applyRectTensor A (barycenter k e) J) ^ 2)) := by
    calc
      (∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A f) J -
            applyRectTensor A (barycenter k f) J) ^ 2) ≤
        ∑ J : Fin k → Fin m,
          2 * ((barycenter k (restrictFun A g) J -
            applyRectTensor A (barycenter k g) J) ^ 2 +
          (barycenter k (restrictFun A e) J -
            applyRectTensor A (barycenter k e) J) ^ 2) := by
        apply Finset.sum_le_sum
        intro J hJ
        have hcoeff :
            barycenter k (restrictFun A f) J -
                applyRectTensor A (barycenter k f) J =
              (barycenter k (restrictFun A g) J -
                applyRectTensor A (barycenter k g) J) +
              (barycenter k (restrictFun A e) J -
                applyRectTensor A (barycenter k e) J) := by
          rw [congrFun hbarres J, hbar]
          simp only [Pi.sub_apply, applyRectTensor, Finset.sum_sub_distrib, sub_mul]
          ring
        rw [hcoeff]
        exact add_sq_le
      _ = 2 * ((∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A g) J -
            applyRectTensor A (barycenter k g) J) ^ 2) +
        (∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A e) J -
            applyRectTensor A (barycenter k e) J) ^ 2)) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    (Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m,
        (barycenter k (restrictFun A f) J -
          applyRectTensor A (barycenter k f) J) ^ 2) ≤
      (Nat.factorial k : ℝ)⁻¹ * (2 * (
        (∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A g) J -
            applyRectTensor A (barycenter k g) J) ^ 2) +
        (∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A e) J -
            applyRectTensor A (barycenter k e) J) ^ 2))) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ((Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A g) J -
            applyRectTensor A (barycenter k g) J) ^ 2)) +
        2 * ((Nat.factorial k : ℝ)⁻¹ * (∑ J : Fin k → Fin m,
          (barycenter k (restrictFun A e) J -
            applyRectTensor A (barycenter k e) J) ^ 2)) := by ring

lemma scratch_restricted_norm_sq_eq_projection_integral
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ‖hres.toLp (restrictFun A f)‖ ^ 2 =
      ∫ z : Fin n → ℝ, (f ((A.transpose * A) *ᵥ z)) ^ 2 ∂(gaussianPi n) := by
  have hnorm :
      ‖hres.toLp (restrictFun A f)‖ ^ 2 =
        ∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m) := by
    calc
      ‖hres.toLp (restrictFun A f)‖ ^ 2 =
          ⟪hres.toLp (restrictFun A f), hres.toLp (restrictFun A f)⟫_ℝ := by
            symm
            exact real_inner_self_eq_norm_sq _
      _ = ∫ y : Fin m → ℝ,
          ⟪(hres.toLp (restrictFun A f)) y,
            (hres.toLp (restrictFun A f)) y⟫_ℝ ∂(gaussianPi m) := by
            exact MeasureTheory.L2.inner_def _ _
      _ = ∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [hres.coeFn_toLp] with y hy
        rw [hy]
        simp [Real.norm_eq_abs, sq_abs]
  calc
    ‖hres.toLp (restrictFun A f)‖ ^ 2 =
        ∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m) := hnorm
    _ = ∫ z : Fin n → ℝ,
        (restrictFun A f (A *ᵥ z)) ^ 2 ∂(gaussianPi n) := by
      symm
      exact integral_comp_mulVec hA
        (fun y : Fin m → ℝ => (restrictFun A f y) ^ 2)
        (hres.integrable_sq.aestronglyMeasurable)
    _ = ∫ z : Fin n → ℝ, (f ((A.transpose * A) *ᵥ z)) ^ 2 ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [restrictFun, embed, Matrix.mulVec_mulVec]

/-- For a right-invariant frame law and a fixed unit vector `u` in frame coordinates, `Aᵀ u` is
uniformly distributed on the sphere. This is the geometric input for the frame-averaged
restriction mass identity. -/
lemma scratch_lintegral_frame_transpose_mulVec_sphere_bridge
    {m n : ℕ} (hn : 0 < n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    {u : Fin m → ℝ} (hu : u ⬝ᵥ u = 1)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ A, G (A.transpose *ᵥ u) ∂ν =
      ∫⁻ θ, G θ ∂(sphereLaw n) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let row : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ) :=
    fun A => A.transpose *ᵥ u
  let θ₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hθ₀ : θ₀ ⬝ᵥ θ₀ = 1 := by
    simp [θ₀, dotProduct, Pi.single_apply]
  have hrow : Measurable row := by
    dsimp [row]
    refine Measurable.of_eval fun j => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ (fun i _ =>
      (((measurable_pi_apply i).eval :
        Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i j).mul
        measurable_const))
  have hrow_unit : ∀ᵐ A ∂ν, row A ⬝ᵥ row A = 1 := by
    filter_upwards [hν.coisometry] with A hA
    dsimp [row]
    rw [dotProduct_transpose_mulVec hA, hu]
  have hstep :
      ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ)
        (hQ : (Q : Matrix (Fin n) (Fin n) ℝ) *
          (Q : Matrix (Fin n) (Fin n) ℝ).transpose = 1),
        (∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A) ∂ν) =
          ∫⁻ A, G (row A) ∂ν := by
    intro Q hQ
    have hmulR : Measurable
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          A * (Q : Matrix (Fin n) (Fin n) ℝ)) :=
      measurable_matrix_mul.comp
        (measurable_id.prodMk
          (measurable_const : Measurable fun _ :
            Matrix (Fin m) (Fin n) ℝ => (Q : Matrix (Fin n) (Fin n) ℝ)))
    have hmap := hν.rightInvariant (Q : Matrix (Fin n) (Fin n) ℝ) hQ
    conv_rhs => rw [← hmap]
    rw [lintegral_map (μ := ν) (f := fun A => G (row A))
      (hG.comp hrow) hmulR]
    apply lintegral_congr
    intro A
    dsimp [row]
    congr 1
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ =>
        G ((p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row p.2) := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ =>
          (p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk
          (hrow.comp measurable_snd))
    exact hG.comp hmul
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) =
        ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n) ∂ν :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar n) (ν := ν)
      (f := fun Q A => G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A))
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) =
        ∫⁻ A, G (row A) ∂ν := by
    have hinner_const :
        ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          (∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν) = ∫⁻ A, G (row A) ∂ν := by
      intro Q
      exact hstep Q
        ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
    simp_rw [hinner_const]
    simp only [lintegral_const, measure_univ, mul_one]
  have hinner : ∀ᵐ A ∂ν,
      (∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n)) =
        haarSphereAvg n G θ₀ := by
    filter_upwards [hrow_unit] with A hunit
    exact haarSphereAvg_congr hG hunit hθ₀
  calc
    ∫⁻ A, G (A.transpose *ᵥ u) ∂ν =
        ∫⁻ A, G (row A) ∂ν := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) := by
          rw [hleft]
    _ = ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n) ∂ν := hswap
    _ = ∫⁻ A, haarSphereAvg n G θ₀ ∂ν := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg n G θ₀ := by
          simp only [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) :=
      (lintegral_sphereLaw_eq_haarSphereAvg hn hG hθ₀).symm

/-- Averaging a `0`-homogeneous nonnegative function over a Gaussian vector in frame coordinates
and over the frame gives its spherical average. By Tonelli, fix a nonzero Gaussian vector,
normalize it to a unit vector, and apply
`scratch_lintegral_frame_transpose_mulVec_sphere_bridge`. -/
lemma scratch_lintegral_frame_gaussian_mulVec_eq_sphere
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hGhom : ∀ (c : ℝ), 0 < c → ∀ x, G (c • x) = G x) :
    ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
      ∫⁻ θ, G θ ∂(sphereLaw n) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hmul : Measurable fun p :
      Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) =>
        p.1.transpose *ᵥ p.2 := by
    refine Measurable.of_eval fun j => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ (fun i _ =>
      ((((measurable_pi_apply i).eval :
          Measurable fun A : Matrix (Fin m) (Fin n) ℝ => A i j).comp
          measurable_fst).mul
        ((measurable_pi_apply i :
          Measurable fun y : Fin m → ℝ => y i).comp measurable_snd)))
  have hswap :
      ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
        ∫⁻ y, ∫⁻ A, G (A.transpose *ᵥ y) ∂ν ∂(gaussianPi m) :=
    lintegral_lintegral_swap (μ := ν) (ν := gaussianPi m)
      (f := fun A y => G (A.transpose *ᵥ y))
      (hG.comp hmul).aemeasurable
  have hinner : ∀ᵐ y ∂(gaussianPi m),
      (∫⁻ A, G (A.transpose *ᵥ y) ∂ν) =
        ∫⁻ θ, G θ ∂(sphereLaw n) := by
    filter_upwards [ae_ne_zero_gaussianPi (n := m) hm] with y hy
    have hrpos : 0 < radialNorm y :=
      Real.sqrt_pos.2 (dotProduct_self_pos hy)
    have hyrad : radialNorm y • normalizePi y = y := by
      funext i
      simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
      rw [← mul_assoc, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
    calc
      ∫⁻ A, G (A.transpose *ᵥ y) ∂ν =
          ∫⁻ A, G (A.transpose *ᵥ normalizePi y) ∂ν := by
        apply lintegral_congr
        intro A
        have hAy : A.transpose *ᵥ y =
            radialNorm y • (A.transpose *ᵥ normalizePi y) := by
          conv_lhs => rw [← hyrad]
          rw [Matrix.mulVec_smul]
        rw [hAy, hGhom (radialNorm y) hrpos]
      _ = ∫⁻ θ, G θ ∂(sphereLaw n) :=
        scratch_lintegral_frame_transpose_mulVec_sphere_bridge
          hn ν hν (dotProduct_self_normalizePi hy) hG
  calc
    ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
        ∫⁻ y, ∫⁻ A, G (A.transpose *ᵥ y) ∂ν ∂(gaussianPi m) := hswap
    _ = ∫⁻ y, (∫⁻ θ, G θ ∂(sphereLaw n)) ∂(gaussianPi m) := by
      exact lintegral_congr_ae hinner
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) := by
      simp only [lintegral_const, measure_univ, mul_one]

/-- Restriction along a random co-isometric frame preserves the `L²` mass on average, for every
measurable `0`-homogeneous source. The statement holds in every codimension; the hyperplane case
is `m + 1 = n`. -/
lemma scratch_lintegral_restricted_norm_sq_eq_gaussian_general
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
      ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  let G : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (f x ^ 2)
  have hG : Measurable G := by
    exact (hfmeas.pow_const 2).ennreal_ofReal
  have hGhom : ∀ (c : ℝ), 0 < c → ∀ x, G (c • x) = G x := by
    intro c hc x
    dsimp [G]
    rw [hhom c hc x]
  have hframe :
      ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν =
        ∫⁻ θ, G θ ∂(sphereLaw n) :=
    scratch_lintegral_frame_gaussian_mulVec_eq_sphere
      hm hn ν hν hG hGhom
  have hnormres (A : Matrix (Fin m) (Fin n) ℝ) :
      ENNReal.ofReal (‖(hres A).toLp (restrictFun A f)‖ ^ 2) =
        ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) := by
    have hnorm :
        ‖(hres A).toLp (restrictFun A f)‖ ^ 2 =
          ∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m) := by
      calc
        ‖(hres A).toLp (restrictFun A f)‖ ^ 2 =
            ⟪(hres A).toLp (restrictFun A f),
              (hres A).toLp (restrictFun A f)⟫_ℝ := by
                symm
                exact real_inner_self_eq_norm_sq _
        _ = ∫ y : Fin m → ℝ,
            ⟪((hres A).toLp (restrictFun A f)) y,
              ((hres A).toLp (restrictFun A f)) y⟫_ℝ ∂(gaussianPi m) := by
              exact MeasureTheory.L2.inner_def _ _
        _ = ∫ y : Fin m → ℝ,
            (restrictFun A f y) ^ 2 ∂(gaussianPi m) := by
          apply integral_congr_ae
          filter_upwards [(hres A).coeFn_toLp] with y hy
          rw [hy]
          simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    change ENNReal.ofReal
        (∫ y : Fin m → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi m)) =
      ∫⁻ y, ENNReal.ofReal ((restrictFun A f y) ^ 2) ∂(gaussianPi m)
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hres A).integrable_sq (ae_of_all _ fun y => sq_nonneg _)
  have hsphere_f : MemLp f 2 (sphereLaw n) :=
    memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
      hn f hf hfmeas hhom
  have hsphere_sq : Integrable (fun θ : Fin n → ℝ => f θ ^ 2)
      (sphereLaw n) := hsphere_f.integrable_sq
  have hmass :
      ∫ θ : Fin n → ℝ, f θ ^ 2 ∂(sphereLaw n) =
        ∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n) :=
    integral_sq_sphereLaw_eq_integral_sq_gaussianPi
      hn hhom hfmeas.aestronglyMeasurable
  have hnormf :
      ‖hf.toLp f‖ ^ 2 =
        ∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n) := by
    calc
      ‖hf.toLp f‖ ^ 2 = ⟪hf.toLp f, hf.toLp f⟫_ℝ := by
        symm
        exact real_inner_self_eq_norm_sq _
      _ = ∫ x : Fin n → ℝ,
          ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℝ ∂(gaussianPi n) := by
            exact MeasureTheory.L2.inner_def _ _
      _ = ∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]
        simp [Real.norm_eq_abs, sq_abs]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
        ∫⁻ A, ∫⁻ y, G (A.transpose *ᵥ y) ∂(gaussianPi m) ∂ν := by
      exact lintegral_congr hnormres
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) := hframe
    _ = ENNReal.ofReal
        (∫ θ : Fin n → ℝ, f θ ^ 2 ∂(sphereLaw n)) := by
      symm
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hsphere_sq (ae_of_all _ fun θ => sq_nonneg _)
    _ = ENNReal.ofReal
        (∫ x : Fin n → ℝ, f x ^ 2 ∂(gaussianPi n)) := by
      rw [hmass]
    _ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
      rw [hnormf]

/-- The spherical integral of the `Q_k` integrand is at most `4 · k! · ‖f‖₂²`, uniformly in the
dimension: the restriction defect controls its top component, and the frame-to-sphere identity
with the factorial Parseval normalization converts this to the spherical integrand. This is the
uniform operator bound used in the density argument. -/
lemma scratch_lintegral_hsNormSqDefect_le_factorial_mul_norm_sq
    {m n k : ℕ} (hm : 0 < m) (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) ≤
      ENNReal.ofReal
        (4 * (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hn : 0 < n := by omega
  let R : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun A => ‖(hres A).toLp (restrictFun A f)‖ ^ 2
  let F : ℝ := ‖hf.toLp f‖ ^ 2
  let T : ℝ≥0∞ :=
    ∫⁻ A, ENNReal.ofReal
      (‖levelProjL2 (n := m) k
        (levelDefect k f A (hres A))‖ ^ 2) ∂ν
  let Q : ℝ≥0∞ :=
    ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n)
  have hglobal :
      ∫⁻ A, ENNReal.ofReal (R A) ∂ν = ENNReal.ofReal F := by
    simpa [R, F] using
      (scratch_lintegral_restricted_norm_sq_eq_gaussian_general
        hm hn ν hν f hf hfmeas hhom hres)
  have hpoint : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := m) k
            (levelDefect k f A (hres A))‖ ^ 2) ≤
        ENNReal.ofReal (2 * F + 2 * R A) := by
    filter_upwards [hν.coisometry] with A hA
    apply ENNReal.ofReal_le_ofReal
    have htop :=
      scratch_top_defect_sq_le_restriction_global
        (k := k) A hA f hf (hres A)
    dsimp [R, F]
    calc
      ‖levelProjL2 (n := m) k
          (levelDefect k f A (hres A))‖ ^ 2 ≤
          2 * ‖(hres A).toLp (restrictFun A f)‖ ^ 2 +
            2 * ‖hf.toLp f‖ ^ 2 := htop
      _ = 2 * ‖hf.toLp f‖ ^ 2 +
          2 * ‖(hres A).toLp (restrictFun A f)‖ ^ 2 := by ring
  have hrewrite (A : Matrix (Fin m) (Fin n) ℝ) :
      ENNReal.ofReal (2 * F + 2 * R A) =
        (2 : ℝ≥0∞) * ENNReal.ofReal F +
          (2 : ℝ≥0∞) * ENNReal.ofReal (R A) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hTbound : T ≤ ENNReal.ofReal (4 * F) := by
    calc
      T ≤ ∫⁻ A, ENNReal.ofReal (2 * F + 2 * R A) ∂ν := by
        dsimp [T]
        exact lintegral_mono_ae hpoint
      _ = ∫⁻ A, (2 : ℝ≥0∞) * ENNReal.ofReal F +
            (2 : ℝ≥0∞) * ENNReal.ofReal (R A) ∂ν := by
        apply lintegral_congr
        intro A
        exact hrewrite A
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal F +
            (2 : ℝ≥0∞) * (∫⁻ A, ENNReal.ofReal (R A) ∂ν) := by
        rw [lintegral_add_left
          (measurable_const : Measurable
            (fun _ : Matrix (Fin m) (Fin n) ℝ =>
              (2 : ℝ≥0∞) * ENNReal.ofReal F))]
        rw [lintegral_const_mul' (2 : ℝ≥0∞)
          (fun _ : Matrix (Fin m) (Fin n) ℝ => ENNReal.ofReal F) (by simp)]
        simp
        rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)]
      _ = ENNReal.ofReal (4 * F) := by
        rw [hglobal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
        ring
  have hTQ :
      T = ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * Q := by
    dsimp [T, Q]
    exact lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
      hmn ν hν f hf hres
        ((measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal)
  let a : ℝ≥0∞ := Nat.factorial k
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast Nat.factorial_ne_zero k
  have hatop : a ≠ ⊤ := by simp [a]
  have hfac :
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) = a⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  have hQT : Q = a * T := by
    rw [hTQ, hfac, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]
  calc
    (∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n)) =
        Q := by rfl
    _ = a * T := hQT
    _ ≤ a * ENNReal.ofReal (4 * F) := by gcongr
    _ = ENNReal.ofReal
        (4 * (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2) := by
      dsimp [a, F]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [ENNReal.ofReal_mul (by positivity)]
      norm_num
      ring

/-- `Q_k f ≤ 4 · k! · ‖f‖₂²`: in real-integral form, the spherical defect operator is uniformly
bounded on the `0`-homogeneous Gaussian `L²` space. Used to pass the continuous-source estimate
through `L²` approximation. -/
lemma scratch_Qk_le_factorial_mul_norm_sq
    {m n k : ℕ} (hm : 0 < m) (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    Qk k f ≤ 4 * (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2 := by
  have hlin :=
    scratch_lintegral_hsNormSqDefect_le_factorial_mul_norm_sq
      (k := k) hm hmn ν hν f hf hfmeas hhom hres
  have hsmeas :
      AEStronglyMeasurable (fun θ : Fin n → ℝ =>
        hsNormSqDefect k f θ) (sphereLaw n) := by
    have hcomp : Measurable
        (fun θ : Fin n → ℝ =>
          hsNormSqDefectOfProj k f (projPerpMatrix θ)) :=
      (measurable_hsNormSqDefectOfProj (k := k) hfmeas).comp
        measurable_projPerpMatrix
    simpa [hsNormSqDefectOfProj_projPerpMatrix] using
      hcomp.aestronglyMeasurable
  have hsnonneg :
      ∀ᵐ θ ∂(sphereLaw n), 0 ≤ hsNormSqDefect k f θ :=
    ae_of_all _ fun θ => hsNormSqDefect_nonneg k f θ
  have hsint : Integrable (fun θ : Fin n → ℝ =>
      hsNormSqDefect k f θ) (sphereLaw n) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hsmeas hsnonneg).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  have hright :
      0 ≤ 4 * (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2 := by
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff hright).1
  unfold Qk
  rw [ofReal_integral_eq_lintegral_ofReal hsint hsnonneg]
  exact hlin

/-- Quantitative subadditivity of `Q_k`: `Q_k f ≤ 2 Q_k g + 2 Q_k (f - g)`. The proof uses the
frame/top-component identity and `scratch_top_levelDefectSq_sub_split_le`, then cancels the
factorial normalization. -/
lemma scratch_Qk_sub_split_le
    {m n k : ℕ} (hm : 0 < m) (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n)) (hg : MemLp g 2 (gaussianPi n))
    (hfmeas : Measurable f) (hgmeas : Measurable g)
    (hfhom : IsZeroHomogeneous f) (hghom : IsZeroHomogeneous g)
    (hresf : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m))
    (hresg : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A g) 2 (gaussianPi m)) :
    Qk k f ≤ 2 * Qk k g + 2 * Qk k (f - g) := by
  let e : (Fin n → ℝ) → ℝ := f - g
  have he : MemLp e 2 (gaussianPi n) := hf.sub hg
  have hemeas : Measurable e := hfmeas.sub hgmeas
  have hehom : IsZeroHomogeneous e := by
    intro c hc x
    dsimp [e]
    rw [hfhom c hc x, hghom c hc x]
  have hrese : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A e) 2 (gaussianPi m) := fun A =>
    (hresf A).sub (hresg A)
  let top := fun (u : (Fin n → ℝ) → ℝ)
      (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
        MemLp (restrictFun A u) 2 (gaussianPi m))
      (A : Matrix (Fin m) (Fin n) ℝ) => ENNReal.ofReal
      (‖levelProjL2 (n := m) k (levelDefect k u A (hres A))‖ ^ 2)
  have htopAEMeas
      (u : (Fin n → ℝ) → ℝ) (hu : MemLp u 2 (gaussianPi n))
      (humeas : Measurable u)
      (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
        MemLp (restrictFun A u) 2 (gaussianPi m)) :
      AEMeasurable (top u hres) ν := by
    have hae : ∀ᵐ A ∂ν,
        top u hres A =
          ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ *
            hsNormSqDefectOfProj k u (A.transpose * A)) := by
      filter_upwards [hν.coisometry] with A hA
      dsimp [top]
      rw [norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum A hA u hu (hres A),
        top_level_sum_eq_hsNormSqDefectOfProj A hA u (hres A)]
    have hp : Measurable fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ *
          hsNormSqDefectOfProj k u (A.transpose * A)) := by
      exact (measurable_const.mul
        ((measurable_hsNormSqDefectOfProj (k := k) humeas).comp
          measurable_transpose_mul_self)).ennreal_ofReal
    exact hp.aemeasurable.congr (Filter.EventuallyEq.symm hae)
  have htopf := htopAEMeas f hf hfmeas hresf
  have htopg := htopAEMeas g hg hgmeas hresg
  have htope := htopAEMeas e he hemeas hrese
  have hpoint : ∀ᵐ A ∂ν,
      top f hresf A ≤ 2 * top g hresg A + 2 * top e hrese A := by
    filter_upwards [hν.coisometry] with A hA
    have hsq := scratch_top_levelDefectSq_sub_split_le
      (k := k) A hA f g hf hg (hresf A) (hresg A)
    dsimp [top]
    calc
      ENNReal.ofReal
          (‖levelProjL2 (n := m) k
            (levelDefect k f A (hresf A))‖ ^ 2) ≤
        ENNReal.ofReal
          (2 * ‖levelProjL2 (n := m) k
              (levelDefect k g A (hresg A))‖ ^ 2 +
            2 * ‖levelProjL2 (n := m) k
              (levelDefect k e A (hrese A))‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
      _ = 2 * ENNReal.ofReal
            (‖levelProjL2 (n := m) k
              (levelDefect k g A (hresg A))‖ ^ 2) +
          2 * ENNReal.ofReal
            (‖levelProjL2 (n := m) k
              (levelDefect k e A (hrese A))‖ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have htopIntegral :
      (∫⁻ A, top f hresf A ∂ν) ≤
        2 * (∫⁻ A, top g hresg A ∂ν) +
        2 * (∫⁻ A, top e hrese A ∂ν) := by
    calc
      (∫⁻ A, top f hresf A ∂ν) ≤
          ∫⁻ A, 2 * top g hresg A + 2 * top e hrese A ∂ν :=
        lintegral_mono_ae hpoint
      _ = (∫⁻ A, 2 * top g hresg A ∂ν) +
          ∫⁻ A, 2 * top e hrese A ∂ν := by
        exact lintegral_add_left' (aemeasurable_const.mul htopg) _
      _ = 2 * (∫⁻ A, top g hresg A ∂ν) +
          2 * (∫⁻ A, top e hrese A ∂ν) := by
        rw [lintegral_const_mul'' (2 : ℝ≥0∞) htopg,
          lintegral_const_mul'' (2 : ℝ≥0∞) htope]
  let qlin : ((Fin n → ℝ) → ℝ) → ℝ≥0∞ := fun u =>
    ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k u θ) ∂(sphereLaw n)
  have hbridgef :
      (∫⁻ A, top f hresf A ∂ν) =
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * qlin f := by
    exact lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
      hmn ν hν f hf hresf
        ((measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal)
  have hbridgeg :
      (∫⁻ A, top g hresg A ∂ν) =
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * qlin g := by
    exact lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
      hmn ν hν g hg hresg
        ((measurable_hsNormSqDefectOfProj (k := k) hgmeas).ennreal_ofReal)
  have hbridgee :
      (∫⁻ A, top e hrese A ∂ν) =
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * qlin e := by
    exact lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
      hmn ν hν e he hrese
        ((measurable_hsNormSqDefectOfProj (k := k) hemeas).ennreal_ofReal)
  let a : ℝ≥0∞ := Nat.factorial k
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast Nat.factorial_ne_zero k
  have hatop : a ≠ ⊤ := by simp [a]
  have hfac :
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) = a⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hqf : qlin f = a * (∫⁻ A, top f hresf A ∂ν) := by
    rw [hbridgef, hfac, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]
  have hqg : qlin g = a * (∫⁻ A, top g hresg A ∂ν) := by
    rw [hbridgeg, hfac, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]
  have hqe : qlin e = a * (∫⁻ A, top e hrese A ∂ν) := by
    rw [hbridgee, hfac, ← mul_assoc, ENNReal.mul_inv_cancel ha0 hatop, one_mul]
  have hqlin : qlin f ≤ 2 * qlin g + 2 * qlin e := by
    rw [hqf, hqg, hqe]
    calc
      a * (∫⁻ A, top f hresf A ∂ν) ≤
          a * (2 * (∫⁻ A, top g hresg A ∂ν) +
            2 * (∫⁻ A, top e hrese A ∂ν)) := by
        gcongr
      _ = 2 * (a * (∫⁻ A, top g hresg A ∂ν)) +
          2 * (a * (∫⁻ A, top e hrese A ∂ν)) := by ring
  have hlinf := scratch_lintegral_hsNormSqDefect_le_factorial_mul_norm_sq
    (k := k) hm hmn ν hν f hf hfmeas hfhom hresf
  have hling := scratch_lintegral_hsNormSqDefect_le_factorial_mul_norm_sq
    (k := k) hm hmn ν hν g hg hgmeas hghom hresg
  have hline := scratch_lintegral_hsNormSqDefect_le_factorial_mul_norm_sq
    (k := k) hm hmn ν hν e he hemeas hehom hrese
  have hqOfReal
      (u : (Fin n → ℝ) → ℝ) (humeas : Measurable u)
      (B : ℝ) (hlin : qlin u ≤ ENNReal.ofReal B) :
      ENNReal.ofReal (Qk k u) = qlin u := by
    have hsmeas : AEStronglyMeasurable
        (fun θ : Fin n → ℝ => hsNormSqDefect k u θ) (sphereLaw n) := by
      have hcomp : Measurable fun θ : Fin n → ℝ =>
          hsNormSqDefectOfProj k u (projPerpMatrix θ) :=
        (measurable_hsNormSqDefectOfProj (k := k) humeas).comp
          measurable_projPerpMatrix
      simpa [hsNormSqDefectOfProj_projPerpMatrix] using
        hcomp.aestronglyMeasurable
    have hsnonneg : ∀ᵐ θ ∂(sphereLaw n),
        0 ≤ hsNormSqDefect k u θ :=
      ae_of_all _ fun θ => hsNormSqDefect_nonneg k u θ
    have hsint : Integrable (fun θ : Fin n → ℝ =>
        hsNormSqDefect k u θ) (sphereLaw n) := by
      apply (lintegral_ofReal_ne_top_iff_integrable hsmeas hsnonneg).1
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
    unfold Qk qlin
    rw [ofReal_integral_eq_lintegral_ofReal hsint hsnonneg]
  have hqOfRealf := hqOfReal f hfmeas
    (4 * (Nat.factorial k : ℝ) * ‖hf.toLp f‖ ^ 2) hlinf
  have hqOfRealg := hqOfReal g hgmeas
    (4 * (Nat.factorial k : ℝ) * ‖hg.toLp g‖ ^ 2) hling
  have hqOfReale := hqOfReal e hemeas
    (4 * (Nat.factorial k : ℝ) * ‖he.toLp e‖ ^ 2) hline
  have hright : 0 ≤ 2 * Qk k g + 2 * Qk k e := by
    exact add_nonneg
      (mul_nonneg (by norm_num) (Qk_nonneg k g))
      (mul_nonneg (by norm_num) (Qk_nonneg k e))
  apply (ENNReal.ofReal_le_ofReal_iff hright).1
  rw [hqOfRealf,
    ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (Qk_nonneg k g))
      (mul_nonneg (by norm_num) (Qk_nonneg k e)),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    hqOfRealg, hqOfReale]
  simpa [e] using hqlin

/-- The `Q_k` bound of Theorem 6.1 for measurable `0`-homogeneous `L²` sources in large dimension:
`Q_k f ≤ C ‖f‖₂² / n²` for `n ≥ N₀ + 2`. One bounded continuous approximation at squared error
`‖f‖²/n²` suffices, so no sequential limit is taken and the constant does not depend on the
dimension. -/
lemma scratch_exists_Qk_zeroHomogeneous_le_nsq (k : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, N₀ ≤ N →
      ∀ (ν : Measure (Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)),
        IsUniformFrameLaw ν →
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ)
        (hf : MemLp f 2 (gaussianPi (N + 2))),
        Measurable f → IsZeroHomogeneous f →
        (∀ A : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ,
          MemLp (restrictFun A f) 2 (gaussianPi (N + 1))) →
        Qk k f ≤ C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C₀, hC₀, hcontinuous⟩ :=
    scratch_exists_Qk_normalizePi_continuous_le_nsq k
  let C : ℝ := 8 * C₀ + 8 * (Nat.factorial k : ℝ) + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨N₀, C, hC, ?_⟩
  intro N hN ν hν f hf hfmeas hfhom hresf
  let n : ℕ := N + 2
  let R : ℝ := ((N + 2 : ℕ) : ℝ) ^ 2
  let I : ℝ := ‖hf.toLp f‖ ^ 2
  have hn : 0 < n := by
    dsimp [n]
    omega
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hI : 0 ≤ I := by
    dsimp [I]
    positivity
  by_cases hfnorm : ‖hf.toLp f‖ = 0
  · have hQ := scratch_Qk_le_factorial_mul_norm_sq
      (k := k) (m := N + 1) (n := N + 2) (by omega) rfl
      ν hν f hf hfmeas hfhom hresf
    simpa [I, R, hfnorm] using hQ
  · have hIpos : 0 < I := by
      dsimp [I]
      positivity
    have hspheref : MemLp f 2 (sphereLaw n) :=
      memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        hn f hf hfmeas hfhom
    have hspheref' : MemLp f (ENNReal.ofReal (2 : ℝ)) (sphereLaw n) := by
      norm_num
      exact hspheref
    have hε : 0 < I / R := div_pos hIpos hR
    obtain ⟨G, happrox, hGmem⟩ :=
      hspheref'.exists_boundedContinuous_integral_rpow_sub_le
        (p := (2 : ℝ)) (by norm_num) hε
    let g : (Fin n → ℝ) → ℝ := fun x => G (normalizePi x)
    have hGcontinuous : Continuous fun x : Fin n → ℝ => G x := G.continuous
    have hgmeas : Measurable g :=
      hGcontinuous.measurable.comp measurable_normalizePi
    have hghom : IsZeroHomogeneous g := by
      intro c hc x
      dsimp [g]
      congr 1
      funext i
      simp only [normalizePi, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ j : Fin n, c * x j * (c * x j) =
          c ^ 2 * ∑ j : Fin n, x j * x j by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring]
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc]
      by_cases hs : Real.sqrt (∑ j : Fin n, x j * x j) = 0
      · rw [hs]
        simp
      · field_simp
        ring
    obtain ⟨B, hB, hgbound⟩ :=
      exists_bound_normalizePi_continuous hGcontinuous
    have hg : MemLp g 2 (gaussianPi n) := by
      apply MemLp.of_bound hgmeas.aestronglyMeasurable B
      exact ae_of_all _ hgbound
    have hresg : ∀ A : Matrix (Fin (N + 1)) (Fin n) ℝ,
        MemLp (restrictFun A g) 2 (gaussianPi (N + 1)) := by
      intro A
      apply MemLp.of_bound
        ((hgmeas.comp (measurable_mulVec A.transpose)).aestronglyMeasurable) B
      exact ae_of_all _ fun y => hgbound (A.transpose *ᵥ y)
    let e : (Fin n → ℝ) → ℝ := f - g
    have he : MemLp e 2 (gaussianPi n) := hf.sub hg
    have hemeas : Measurable e := hfmeas.sub hgmeas
    have hehom : IsZeroHomogeneous e := by
      intro c hc x
      dsimp [e]
      rw [hfhom c hc x, hghom c hc x]
    have hrese : ∀ A : Matrix (Fin (N + 1)) (Fin n) ℝ,
        MemLp (restrictFun A e) 2 (gaussianPi (N + 1)) := fun A =>
      (hresf A).sub (hresg A)
    have hgSphere : g =ᵐ[sphereLaw n] fun θ => G θ := by
      filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
      dsimp [g]
      congr 1
      funext i
      simp [normalizePi, hθ]
    have happrox' :
        ∫ θ : Fin n → ℝ, (f θ - G θ) ^ 2 ∂(sphereLaw n) ≤ I / R := by
      simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using happrox
    have hmassE :
        ∫ θ : Fin n → ℝ, e θ ^ 2 ∂(sphereLaw n) =
          ∫ x : Fin n → ℝ, e x ^ 2 ∂(gaussianPi n) :=
      integral_sq_sphereLaw_eq_integral_sq_gaussianPi
        hn hehom hemeas.aestronglyMeasurable
    have hnormE :
        ‖he.toLp e‖ ^ 2 = ∫ x : Fin n → ℝ, e x ^ 2 ∂(gaussianPi n) := by
      calc
        ‖he.toLp e‖ ^ 2 = ⟪he.toLp e, he.toLp e⟫_ℝ := by
          symm
          exact real_inner_self_eq_norm_sq _
        _ = ∫ x : Fin n → ℝ,
            ⟪(he.toLp e) x, (he.toLp e) x⟫_ℝ ∂(gaussianPi n) := by
          exact MeasureTheory.L2.inner_def _ _
        _ = ∫ x : Fin n → ℝ, e x ^ 2 ∂(gaussianPi n) := by
          apply integral_congr_ae
          filter_upwards [he.coeFn_toLp] with x hx
          rw [hx]
          simp [Real.norm_eq_abs, sq_abs]
    have heNormSq : ‖he.toLp e‖ ^ 2 ≤ I / R := by
      calc
        ‖he.toLp e‖ ^ 2 =
            ∫ x : Fin n → ℝ, e x ^ 2 ∂(gaussianPi n) := hnormE
        _ = ∫ θ : Fin n → ℝ, e θ ^ 2 ∂(sphereLaw n) := hmassE.symm
        _ = ∫ θ : Fin n → ℝ, (f θ - G θ) ^ 2 ∂(sphereLaw n) := by
          apply integral_congr_ae
          filter_upwards [hgSphere] with θ hθ
          dsimp [e]
          rw [hθ]
        _ ≤ I / R := happrox'
    have hRone : 1 ≤ R := by
      have hncast : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ N + 2)
      dsimp [R]
      nlinarith
    have heNormSqI : ‖he.toLp e‖ ^ 2 ≤ I :=
      heNormSq.trans (div_le_self hI hRone)
    have hLpSub : he.toLp e = hf.toLp f - hg.toLp g := by
      exact MemLp.toLp_sub hf hg
    have hgLp : hg.toLp g = hf.toLp f - he.toLp e := by
      rw [hLpSub]
      abel
    have hgNorm : ‖hg.toLp g‖ ≤ ‖hf.toLp f‖ + ‖he.toLp e‖ := by
      rw [hgLp]
      exact norm_sub_le _ _
    have hgNormSq : ‖hg.toLp g‖ ^ 2 ≤ 4 * I := by
      calc
        ‖hg.toLp g‖ ^ 2 ≤ (‖hf.toLp f‖ + ‖he.toLp e‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgNorm 2
        _ ≤ 2 * (‖hf.toLp f‖ ^ 2 + ‖he.toLp e‖ ^ 2) := add_sq_le
        _ ≤ 4 * I := by
          dsimp [I] at heNormSqI ⊢
          nlinarith
    have hgsphere : MemLp g 2 (sphereLaw n) :=
      memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
        hn g hg hgmeas hghom
    have hQg : Qk k g ≤ C₀ * ‖hg.toLp g‖ ^ 2 / R := by
      have hsphereNorm :
          ‖hgsphere.toLp g‖ = ‖hg.toLp g‖ := by
        have hsg :
            ‖hgsphere.toLp g‖ ^ 2 =
              ∫ θ : Fin n → ℝ, g θ ^ 2 ∂(sphereLaw n) := by
          calc
            ‖hgsphere.toLp g‖ ^ 2 =
                ⟪hgsphere.toLp g, hgsphere.toLp g⟫_ℝ := by
              symm
              exact real_inner_self_eq_norm_sq _
            _ = ∫ θ : Fin n → ℝ,
                ⟪(hgsphere.toLp g) θ, (hgsphere.toLp g) θ⟫_ℝ
                  ∂(sphereLaw n) := MeasureTheory.L2.inner_def _ _
            _ = ∫ θ : Fin n → ℝ, g θ ^ 2 ∂(sphereLaw n) := by
              apply integral_congr_ae
              filter_upwards [hgsphere.coeFn_toLp] with θ hθ
              rw [hθ]
              simp [Real.norm_eq_abs, sq_abs]
        have hgg :
            ‖hg.toLp g‖ ^ 2 =
              ∫ x : Fin n → ℝ, g x ^ 2 ∂(gaussianPi n) := by
          calc
            ‖hg.toLp g‖ ^ 2 = ⟪hg.toLp g, hg.toLp g⟫_ℝ := by
              symm
              exact real_inner_self_eq_norm_sq _
            _ = ∫ x : Fin n → ℝ,
                ⟪(hg.toLp g) x, (hg.toLp g) x⟫_ℝ
                  ∂(gaussianPi n) := MeasureTheory.L2.inner_def _ _
            _ = ∫ x : Fin n → ℝ, g x ^ 2 ∂(gaussianPi n) := by
              apply integral_congr_ae
              filter_upwards [hg.coeFn_toLp] with x hx
              rw [hx]
              simp [Real.norm_eq_abs, sq_abs]
        have hmassG := integral_sq_sphereLaw_eq_integral_sq_gaussianPi
          hn hghom hgmeas.aestronglyMeasurable
        have hsq : ‖hgsphere.toLp g‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
          rw [hsg, hgg, hmassG]
        nlinarith [norm_nonneg (hgsphere.toLp g), norm_nonneg (hg.toLp g)]
      have hbase := hcontinuous hN (fun x : Fin n → ℝ => G x)
        hGcontinuous
      have hbound := hbase hgsphere
      simpa [g, n, R, hsphereNorm] using hbound
    have hQe : Qk k e ≤
        4 * (Nat.factorial k : ℝ) * ‖he.toLp e‖ ^ 2 :=
      scratch_Qk_le_factorial_mul_norm_sq
        (k := k) (m := N + 1) (n := n) (by omega) rfl
        ν hν e he hemeas hehom hrese
    have hsplit := scratch_Qk_sub_split_le
      (k := k) (m := N + 1) (n := n) (by omega) rfl
      ν hν f g hf hg hfmeas hgmeas hfhom hghom hresf hresg
    calc
      Qk k f ≤ 2 * Qk k g + 2 * Qk k e := by
        simpa [e] using hsplit
      _ ≤ 2 * (C₀ * ‖hg.toLp g‖ ^ 2 / R) +
          2 * (4 * (Nat.factorial k : ℝ) * ‖he.toLp e‖ ^ 2) := by
        gcongr
      _ ≤ 2 * (C₀ * (4 * I) / R) +
          2 * (4 * (Nat.factorial k : ℝ) * (I / R)) := by
        gcongr
      _ = (8 * C₀ + 8 * (Nat.factorial k : ℝ)) * I / R := by ring
      _ ≤ C * I / R := by
        apply div_le_div_of_nonneg_right _ hR.le
        apply mul_le_mul_of_nonneg_right _ hI
        dsimp [C]
        linarith
      _ = C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2 := by rfl

/-- The bound `Q_k f ≤ C ‖f‖₂² / n²` in every dimension `n = N + 2` with `N > 0`: the finitely many
dimensions below the threshold of `scratch_exists_Qk_zeroHomogeneous_le_nsq` are absorbed into
the constant using the uniform factorial operator bound. -/
lemma scratch_exists_Qk_zeroHomogeneous_le_nsq_pos (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 0 < N →
      ∀ (ν : Measure (Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)),
        IsUniformFrameLaw ν →
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ)
        (hf : MemLp f 2 (gaussianPi (N + 2))),
        Measurable f → IsZeroHomogeneous f →
        (∀ A : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ,
          MemLp (restrictFun A f) 2 (gaussianPi (N + 1))) →
        Qk k f ≤ C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C₀, hC₀, hsharp⟩ :=
    scratch_exists_Qk_zeroHomogeneous_le_nsq k
  let C : ℝ :=
    C₀ + 4 * (Nat.factorial k : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ 2 + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro N hN ν hν f hf hfmeas hfhom hres
  let I : ℝ := ‖hf.toLp f‖ ^ 2
  let R : ℝ := ((N + 2 : ℕ) : ℝ) ^ 2
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  by_cases hlarge : N₀ ≤ N
  · have h := hsharp hlarge ν hν f hf hfmeas hfhom hres
    calc
      Qk k f ≤ C₀ * I / R := by simpa [I, R] using h
      _ ≤ C * I / R := by
        apply div_le_div_of_nonneg_right _ hR.le
        apply mul_le_mul_of_nonneg_right _ hI
        have htail : 0 ≤
            4 * (Nat.factorial k : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ 2 := by
          positivity
        dsimp [C]
        linarith
      _ = C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2 := by rfl
  · have hglobal := scratch_Qk_le_factorial_mul_norm_sq
      (k := k) (m := N + 1) (n := N + 2) (by omega) rfl
      ν hν f hf hfmeas hfhom hres
    have hdim : N + 2 ≤ N₀ + 1 := by omega
    have hdimReal : ((N + 2 : ℕ) : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hdim
    have hcoef :
        4 * (Nat.factorial k : ℝ) * R ≤ C := by
      calc
        4 * (Nat.factorial k : ℝ) * R ≤
            4 * (Nat.factorial k : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ 2 := by
          dsimp [R]
          gcongr
        _ ≤ C := by
          have htail : 0 ≤
              4 * (Nat.factorial k : ℝ) * ((N₀ + 1 : ℕ) : ℝ) ^ 2 := by
            positivity
          dsimp [C]
          linarith
    have hcoef' :
        4 * (Nat.factorial k : ℝ) ≤ C / R :=
      (le_div_iff₀ hR).2 (by simpa [mul_assoc] using hcoef)
    calc
      Qk k f ≤ 4 * (Nat.factorial k : ℝ) * I := by
        simpa [I] using hglobal
      _ ≤ (C / R) * I := mul_le_mul_of_nonneg_right hcoef' hI
      _ = C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2 := by
        dsimp [I, R]
        ring

/-- The real integral `Q_k` and its `lintegral` form agree, under the integrability bound used in
the density argument. -/
lemma scratch_ofReal_Qk_eq_lintegral_hsNormSqDefect
    {m n k : ℕ} (hm : 0 < m) (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ENNReal.ofReal (Qk k f) =
      ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
  have hlin := scratch_lintegral_hsNormSqDefect_le_factorial_mul_norm_sq
    (k := k) hm hmn ν hν f hf hfmeas hhom hres
  have hsmeas : AEStronglyMeasurable
      (fun θ : Fin n → ℝ => hsNormSqDefect k f θ) (sphereLaw n) := by
    have hcomp : Measurable (fun θ : Fin n → ℝ =>
        hsNormSqDefectOfProj k f (projPerpMatrix θ)) :=
      (measurable_hsNormSqDefectOfProj (k := k) hfmeas).comp
        measurable_projPerpMatrix
    simpa [hsNormSqDefectOfProj_projPerpMatrix] using
      hcomp.aestronglyMeasurable
  have hsnonneg : ∀ᵐ θ ∂(sphereLaw n), 0 ≤ hsNormSqDefect k f θ :=
    ae_of_all _ fun θ => hsNormSqDefect_nonneg k f θ
  have hsint : Integrable (fun θ : Fin n → ℝ => hsNormSqDefect k f θ)
      (sphereLaw n) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hsmeas hsnonneg).1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  unfold Qk
  exact ofReal_integral_eq_lintegral_ofReal hsint hsnonneg

/-- The frame average of the squared top components, summed over levels `k ≤ d`, is at most
`C ‖f‖₂² / n²` in every dimension `n = N + 2` with `N > 0`, from the bounds on `Q_k` and the
frame/sphere identity. -/
lemma scratch_exists_lintegral_sum_top_levelDefectSq_le_pos (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 0 < N →
      ∀ (ν : Measure (Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)),
        IsUniformFrameLaw ν →
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ)
        (hf : MemLp f 2 (gaussianPi (N + 2))),
        Measurable f → IsZeroHomogeneous f →
        ∀ hres : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ,
          MemLp (restrictFun A f) 2 (gaussianPi (N + 1)),
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
          ENNReal.ofReal
            (C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2) := by
  classical
  choose Ck hCk hQk using fun k : ℕ =>
    scratch_exists_Qk_zeroHomogeneous_le_nsq_pos k
  let K : Finset ℕ := Finset.range (d + 1)
  let B : ℕ → ℝ := fun k => (Nat.factorial k : ℝ)⁻¹ * Ck k
  let C : ℝ := ∑ k ∈ K, B k + 1
  have hB (k : ℕ) : 0 ≤ B k := by
    dsimp [B]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hCk k).le
  have hC : 0 < C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ k ∈ K, B k :=
      Finset.sum_nonneg fun k _ => hB k
    linarith
  refine ⟨C, hC, ?_⟩
  intro N hN ν hν f hf hfmeas hfhom hres
  let I : ℝ := ‖hf.toLp f‖ ^ 2
  let R : ℝ := ((N + 2 : ℕ) : ℝ) ^ 2
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hfacInv (k : ℕ) : 0 ≤ (Nat.factorial k : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have htop := lintegral_sum_top_levelDefectSq_eq_factorial_inv_mul_sphere
    (d := d) (m := N + 1) (n := N + 2) rfl
    ν hν f hf hfmeas hres
  have hterm (k : ℕ) (hk : k ∈ K) :
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          (∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ)
            ∂(sphereLaw (N + 2))) ≤
        ENNReal.ofReal (B k * I / R) := by
    have hq := hQk k hN ν hν f hf hfmeas hfhom hres
    have hq' : Qk k f ≤ Ck k * I / R := by
      simpa [I, R] using hq
    have hlin := scratch_ofReal_Qk_eq_lintegral_hsNormSqDefect
      (k := k) (m := N + 1) (n := N + 2) (by omega) rfl
      ν hν f hf hfmeas hfhom hres
    calc
      ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          (∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ)
            ∂(sphereLaw (N + 2))) =
          ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ * Qk k f) := by
        rw [← hlin, ← ENNReal.ofReal_mul (hfacInv k)]
      _ ≤ ENNReal.ofReal
          ((Nat.factorial k : ℝ)⁻¹ * (Ck k * I / R)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = ENNReal.ofReal (B k * I / R) := by
        congr 1
        dsimp [B]
        ring
  have hsumReal :
      (∑ k ∈ K, B k * I / R) = (∑ k ∈ K, B k) * I / R := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hsumB : (∑ k ∈ K, B k) ≤ C := by
    dsimp [C]
    linarith
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (‖levelProjL2 (n := N + 1) k
          (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
        ∑ k ∈ K, ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ)
            ∂(sphereLaw (N + 2)) := by
      simpa [K] using htop
    _ ≤ ∑ k ∈ K, ENNReal.ofReal (B k * I / R) := by
      gcongr with k hk
      exact hterm k hk
    _ = ENNReal.ofReal (∑ k ∈ K, B k * I / R) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      intro k hk
      exact div_nonneg (mul_nonneg (hB k) hI) hR.le
    _ = ENNReal.ofReal ((∑ k ∈ K, B k) * I / R) := by
      rw [hsumReal]
    _ ≤ ENNReal.ofReal (C * I / R) := by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ hR.le
      exact mul_le_mul_of_nonneg_right hsumB hI
    _ = ENNReal.ofReal
        (C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2) := by rfl

/-- Adding the lower-level leakage estimate: the frame average of the squared level defects,
summed over `k ≤ d`, is at most `C ‖f‖₂² / n²` for every `N > 0`, i.e. every ambient dimension
`n ≥ 3`. -/
lemma scratch_exists_lintegral_sum_levelDefectSq_le_pos (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 0 < N →
      ∀ (ν : Measure (Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ)),
        IsUniformFrameLaw ν →
      ∀ (f : (Fin (N + 2) → ℝ) → ℝ)
        (hf : MemLp f 2 (gaussianPi (N + 2))),
        Measurable f → IsZeroHomogeneous f →
        ∀ hres : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 2)) ℝ,
          MemLp (restrictFun A f) 2 (gaussianPi (N + 1)),
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
          ENNReal.ofReal
            (C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨Ctop, hCtop, htop⟩ :=
    scratch_exists_lintegral_sum_top_levelDefectSq_le_pos d
  let L : ℝ := genericTargetLowerTotalConst d
  let C : ℝ := Ctop + L + 1
  have hL : 0 ≤ L := by
    dsimp [L]
    unfold genericTargetLowerTotalConst
    apply Finset.sum_nonneg
    intro k hk
    unfold genericTargetLowerAggregateConst
    apply Finset.sum_nonneg
    intro r hr
    unfold genericTargetLowerConst
    positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro N hN ν hν f hf hfmeas hfhom hres
  let I : ℝ := ‖hf.toLp f‖ ^ 2
  let R : ℝ := ((N + 2 : ℕ) : ℝ) ^ 2
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have htop' := htop hN ν hν f hf hfmeas hfhom hres
  have hsplit := lintegral_sum_levelDefectSq_le_top_add_lower
    (m := N + 1) (n := N + 2) (d := d) rfl
    ν hν f hf hfhom hres
  have htopReal : 0 ≤ Ctop * I / R :=
    div_nonneg (mul_nonneg hCtop.le hI) hR.le
  have hlowerReal : 0 ≤ L * I / R :=
    div_nonneg (mul_nonneg hL hI) hR.le
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
        (∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
          (‖levelProjL2 (n := N + 1) k
            (levelDefect k f A (hres A))‖ ^ 2) ∂ν) +
          ENNReal.ofReal (L * I / R) := by
      simpa [L, I, R] using hsplit
    _ ≤ ENNReal.ofReal (Ctop * I / R) + ENNReal.ofReal (L * I / R) := by
      exact add_le_add (by simpa [I, R] using htop') (le_refl _)
    _ = ENNReal.ofReal (Ctop * I / R + L * I / R) := by
      rw [← ENNReal.ofReal_add htopReal hlowerReal]
    _ ≤ ENNReal.ofReal (C * I / R) := by
      apply ENNReal.ofReal_le_ofReal
      rw [← add_div, ← add_mul]
      apply div_le_div_of_nonneg_right _ hR.le
      apply mul_le_mul_of_nonneg_right _ hI
      dsimp [C]
      linarith
    _ = ENNReal.ofReal
        (C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2) := by rfl

/-- The frame/sphere identity specialized to the oriented row of a one-row frame. This
sign-sensitive form is used for the two-dimensional restriction estimate below. -/
lemma scratch_lintegral_row_sphere_bridge
    {n : ℕ} (hn : 0 < n)
    (ν : Measure (Matrix (Fin 1) (Fin n) ℝ))
    (hν : IsUniformFrameLaw ν)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ A, G (A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ))) ∂ν =
      ∫⁻ θ, G θ ∂(sphereLaw n) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let e : Fin 1 → ℝ := Pi.single 0 1
  let row : Matrix (Fin 1) (Fin n) ℝ → (Fin n → ℝ) :=
    fun A => A.transpose *ᵥ e
  let θ₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have hθ₀ : θ₀ ⬝ᵥ θ₀ = 1 := by
    simp [θ₀, dotProduct, Pi.single_apply]
  have hrow : Measurable row := by
    dsimp [row]
    refine Measurable.of_eval fun j => ?_
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, e,
      Pi.single_apply] using
      ((measurable_pi_apply (0 : Fin 1)).eval :
        Measurable fun A : Matrix (Fin 1) (Fin n) ℝ => A 0 j)
  have hrow_unit :
      ∀ᵐ A ∂ν, row A ⬝ᵥ row A = 1 := by
    filter_upwards [hν.coisometry] with A hA
    have hdiag := congrFun (congrFun hA (0 : Fin 1)) (0 : Fin 1)
    dsimp [row, e]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.single_apply] using hdiag
  have hstep :
      ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ)
        (hQ : (Q : Matrix (Fin n) (Fin n) ℝ) *
          (Q : Matrix (Fin n) (Fin n) ℝ).transpose = 1),
        (∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A) ∂ν) =
          ∫⁻ A, G (row A) ∂ν := by
    intro Q hQ
    have hmulR : Measurable
        (fun A : Matrix (Fin 1) (Fin n) ℝ =>
          A * (Q : Matrix (Fin n) (Fin n) ℝ)) :=
      measurable_matrix_mul.comp
        (measurable_id.prodMk
          (measurable_const : Measurable fun _ :
            Matrix (Fin 1) (Fin n) ℝ => (Q : Matrix (Fin n) (Fin n) ℝ)))
    have hmap := hν.rightInvariant (Q : Matrix (Fin n) (Fin n) ℝ) hQ
    conv_rhs => rw [← hmap]
    rw [lintegral_map (μ := ν) (f := fun A => G (row A))
      (hG.comp hrow) hmulR]
    apply lintegral_congr
    intro A
    dsimp [row]
    congr 1
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin 1) (Fin n) ℝ =>
        G ((p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row p.2) := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin 1) (Fin n) ℝ =>
          (p.1 : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk
          (hrow.comp measurable_snd))
    exact hG.comp hmul
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) =
        ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n) ∂ν :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar n) (ν := ν)
      (f := fun Q A => G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A))
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) =
        ∫⁻ A, G (row A) ∂ν := by
    have hinner_const :
        ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          (∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν) = ∫⁻ A, G (row A) ∂ν := by
      intro Q
      exact hstep Q
        ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2)
    simp_rw [hinner_const]
    simp only [lintegral_const, measure_univ, mul_one]
  have hinner : ∀ᵐ A ∂ν,
      (∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n)) =
        haarSphereAvg n G θ₀ := by
    filter_upwards [hrow_unit] with A hunit
    exact haarSphereAvg_congr hG hunit hθ₀
  calc
    ∫⁻ A, G (A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ))) ∂ν =
        ∫⁻ A, G (row A) ∂ν := by
          rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          ∫⁻ A, G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂ν ∂(Matrix.orthogonalHaar n) := by
          rw [hleft]
    _ = ∫⁻ A, ∫⁻ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          G ((Q : Matrix (Fin n) (Fin n) ℝ).transpose *ᵥ row A)
            ∂(Matrix.orthogonalHaar n) ∂ν := hswap
    _ = ∫⁻ A, haarSphereAvg n G θ₀ ∂ν := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg n G θ₀ := by
          simp only [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ θ, G θ ∂(sphereLaw n) :=
      (lintegral_sphereLaw_eq_haarSphereAvg hn hG hθ₀).symm

/-- A standard one-dimensional Gaussian gives the two half-lines equal mass: for `q` equal to
`cpos` on `t > 0` and to `cneg` on `t < 0`, the Gaussian average of `q` is the average of
`cpos` and `cneg`. -/
lemma scratch_gaussian_scalar_antipodal_average
    (q : ℝ → ℝ) (cpos cneg : ℝ)
    (hpos : ∀ t, 0 < t → q t = cpos)
    (hneg : ∀ t, t < 0 → q t = cneg) :
    ∫ t, q t ∂(gaussianReal 0 1) = cpos / 2 + cneg / 2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass μ :=
    ProbabilityTheory.nullSingletonClass_gaussianReal
      (one_ne_zero : (1 : NNReal) ≠ 0)
  have hhalfpos : μ.real (Set.Ioi (0 : ℝ)) = (1 / 2 : ℝ) := by
    dsimp [μ]
    rw [Gaussian.stdNormalCDF_Ioi, Gaussian.stdNormalCDF_zero]
    norm_num
  have hmap : μ.map (fun t : ℝ => -t) = μ := by
    dsimp [μ]
    simpa using (ProbabilityTheory.gaussianReal_map_neg
      (μ := (0 : ℝ)) (v := (1 : NNReal)))
  have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
    ext t
    simp
  have hset : μ (Set.Iio (0 : ℝ)) = μ (Set.Ioi 0) := by
    have hm := congrArg (fun m : Measure ℝ => m (Set.Ioi (0 : ℝ))) hmap
    rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre] at hm
    exact hm
  have hhalfneg : μ.real (Set.Iio (0 : ℝ)) = (1 / 2 : ℝ) := by
    have hsetreal : μ.real (Set.Iio (0 : ℝ)) = μ.real (Set.Ioi 0) := by
      unfold Measure.real
      rw [hset]
    rw [hsetreal, hhalfpos]
  have hqae : ∀ᵐ t ∂μ, q t =
      (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ => cpos) t +
        (Set.Iio (0 : ℝ)).indicator (fun _ : ℝ => cneg) t := by
    have hzero : ∀ᵐ t ∂μ, t ≠ 0 := Measure.ae_ne μ 0
    filter_upwards [hzero] with t ht
    by_cases hp : 0 < t
    · have hnmem : t ∉ Set.Iio (0 : ℝ) := by
        simp only [Set.mem_Iio, not_lt]
        exact le_of_lt hp
      simpa [Set.indicator, hp, hnmem] using hpos t hp
    · have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt hp) ht
      have hpmem : t ∉ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi, not_lt]
        exact le_of_not_gt hp
      simpa [Set.indicator, hpmem, hn] using hneg t hn
  have hposint :
      Integrable ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ => cpos)) μ :=
    (integrable_const cpos).indicator measurableSet_Ioi
  have hnegint :
      Integrable ((Set.Iio (0 : ℝ)).indicator (fun _ : ℝ => cneg)) μ :=
    (integrable_const cneg).indicator measurableSet_Iio
  calc
    ∫ t, q t ∂(gaussianReal 0 1) = ∫ t, q t ∂μ := by rfl
    _ = ∫ t, ((Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ => cpos) t +
          (Set.Iio (0 : ℝ)).indicator (fun _ : ℝ => cneg) t) ∂μ :=
      integral_congr_ae hqae
    _ = ∫ t, (Set.Ioi (0 : ℝ)).indicator (fun _ : ℝ => cpos) t ∂μ +
          ∫ t, (Set.Iio (0 : ℝ)).indicator (fun _ : ℝ => cneg) t ∂μ :=
      integral_add hposint hnegint
    _ = μ.real (Set.Ioi (0 : ℝ)) • cpos +
          μ.real (Set.Iio (0 : ℝ)) • cneg := by
      rw [integral_indicator_const cpos measurableSet_Ioi,
        integral_indicator_const cneg measurableSet_Iio]
    _ = cpos / 2 + cneg / 2 := by
      rw [hhalfpos, hhalfneg]
      ring

/-- The squared norm of a one-row restriction, written as the average over the two antipodal unit
vectors of the row direction. -/
lemma scratch_restricted_norm_sq_eq_row_antipodal_average
    {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi 1)) :
    ‖hres.toLp (restrictFun A f)‖ ^ 2 =
      (f (A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ)))) ^ 2 / 2 +
        f (-(A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ)))) ^ 2 / 2 := by
  let e : Fin 1 → ℝ := Pi.single 0 1
  let u : Fin n → ℝ := A.transpose *ᵥ e
  let q : ℝ → ℝ := fun t => f (t • u) ^ 2
  have hpoint (y : Fin 1 → ℝ) :
      (restrictFun A f y) ^ 2 = q (y 0) := by
    dsimp [q, u, e]
    congr 1
    change f (A.transpose *ᵥ y) =
      f ((y 0) • (A.transpose *ᵥ Pi.single 0 1))
    congr 1
    have hy : y = (y 0) • (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ) := by
      funext i
      fin_cases i
      simp
    rw [hy, Matrix.mulVec_smul]
    simp
  have hqmeas : Measurable q := by
    dsimp [q, u]
    fun_prop
  have hnorm :
      ‖hres.toLp (restrictFun A f)‖ ^ 2 =
        ∫ y : Fin 1 → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi 1) := by
    calc
      ‖hres.toLp (restrictFun A f)‖ ^ 2 =
          ⟪hres.toLp (restrictFun A f), hres.toLp (restrictFun A f)⟫_ℝ := by
            symm
            exact real_inner_self_eq_norm_sq _
      _ = ∫ y : Fin 1 → ℝ,
          ⟪(hres.toLp (restrictFun A f)) y,
            (hres.toLp (restrictFun A f)) y⟫_ℝ ∂(gaussianPi 1) := by
            exact MeasureTheory.L2.inner_def _ _
      _ = ∫ y : Fin 1 → ℝ, (restrictFun A f y) ^ 2 ∂(gaussianPi 1) := by
        apply integral_congr_ae
        filter_upwards [hres.coeFn_toLp] with y hy
        rw [hy]
        simp [Real.norm_eq_abs, sq_abs]
  have hscalar_pos : ∀ t, 0 < t → q t = f u ^ 2 := by
    intro t ht
    dsimp [q]
    rw [hhom t ht u]
  have hscalar_neg : ∀ t, t < 0 → q t = f (-u) ^ 2 := by
    intro t ht
    dsimp [q]
    rw [show t • u = (-t) • (-u) by
      ext i
      simp [smul_eq_mul]]
    rw [hhom (-t) (by linarith) (-u)]
  calc
    ‖hres.toLp (restrictFun A f)‖ ^ 2 =
        ∫ y : Fin 1 → ℝ, q (y 0) ∂(gaussianPi 1) := by
          rw [hnorm]
          apply integral_congr_ae
          filter_upwards [] with y
          exact hpoint y
    _ = ∫ t : ℝ, q t ∂(gaussianReal 0 1) := by
          simpa [gaussianPi] using
            (MeasureTheory.integral_comp_eval
              (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := (0 : Fin 1))
              hqmeas.aestronglyMeasurable)
    _ = f u ^ 2 / 2 + f (-u) ^ 2 / 2 :=
      scratch_gaussian_scalar_antipodal_average q _ _ hscalar_pos hscalar_neg
    _ = (f (A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ)))) ^ 2 / 2 +
        f (-(A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ)))) ^ 2 / 2 := by
      rfl

/-- In dimension two, averaging the squared one-row restriction over a uniform frame law gives the
spherical average of `f²`. The antipodal term is kept until the sign symmetry of the sphere is
applied. -/
lemma scratch_lintegral_restricted_norm_sq_eq_sphere
    (ν : Measure (Matrix (Fin 1) (Fin 2) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin 2 → ℝ) → ℝ)
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin 1) (Fin 2) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi 1)) :
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
      ∫⁻ θ, ENNReal.ofReal (f θ ^ 2) ∂(sphereLaw 2) := by
  let row : Matrix (Fin 1) (Fin 2) ℝ → (Fin 2 → ℝ) :=
    fun A => A.transpose *ᵥ (Pi.single (0 : Fin 1) (1 : ℝ))
  let G : (Fin 2 → ℝ) → ℝ≥0∞ := fun θ => ENNReal.ofReal (f θ ^ 2)
  have hG : Measurable G := by
    dsimp [G]
    exact ENNReal.measurable_ofReal.comp (hfmeas.pow_const 2)
  have hrow : ∫⁻ A, G (row A) ∂ν =
      ∫⁻ θ, G θ ∂(sphereLaw 2) := by
    simpa [row] using
      (scratch_lintegral_row_sphere_bridge (n := 2) (by omega) ν hν hG)
  let Gneg : (Fin 2 → ℝ) → ℝ≥0∞ := fun θ => G (-θ)
  have hGneg : Measurable Gneg := by
    dsimp [Gneg]
    exact hG.comp measurable_neg
  have hrowneg : ∫⁻ A, G (-(row A)) ∂ν =
      ∫⁻ θ, Gneg θ ∂(sphereLaw 2) := by
    simpa [Gneg, row] using
      (scratch_lintegral_row_sphere_bridge (n := 2) (by omega) ν hν hGneg)
  have hnegsphere : ∫⁻ θ, Gneg θ ∂(sphereLaw 2) =
      ∫⁻ θ, G θ ∂(sphereLaw 2) := by
    let Q : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hQ : IsCoIsometry Q := by
      dsimp [Q]
      simp [IsCoIsometry]
    have hmap := sphereLaw_map_mulVec (n := 2) hQ
    have hmeasQ : Measurable fun θ : Fin 2 → ℝ => Q *ᵥ θ :=
      measurable_transpose_mulVec.comp (measurable_const.prodMk measurable_id)
    have hQvec (θ : Fin 2 → ℝ) : Q *ᵥ θ = -θ := by
      dsimp [Q]
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
    dsimp [Gneg]
    calc
      ∫⁻ θ, G (-θ) ∂(sphereLaw 2) =
          ∫⁻ θ, G (Q *ᵥ θ) ∂(sphereLaw 2) := by
            congr 1
            funext θ
            rw [hQvec]
      _ = ∫⁻ θ, G θ ∂(sphereLaw 2) := by
            conv_rhs => rw [← hmap]
            rw [lintegral_map hG hmeasQ]
  have hpoint (A : Matrix (Fin 1) (Fin 2) ℝ) :
      ENNReal.ofReal (‖(hres A).toLp (restrictFun A f)‖ ^ 2) =
        G (row A) / 2 + G (-(row A)) / 2 := by
    rw [scratch_restricted_norm_sq_eq_row_antipodal_average A f hfmeas hhom (hres A)]
    dsimp [G, row]
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hrowmeas : Measurable row := by
    dsimp [row]
    refine Measurable.of_eval fun j => ?_
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply] using
      ((measurable_pi_apply (0 : Fin 1)).eval :
        Measurable fun A : Matrix (Fin 1) (Fin 2) ℝ => A 0 j)
  have hGrow : Measurable (fun A : Matrix (Fin 1) (Fin 2) ℝ => G (row A)) :=
    hG.comp hrowmeas
  have hGnegrow : Measurable
      (fun A : Matrix (Fin 1) (Fin 2) ℝ => G (-(row A))) :=
    hG.comp (measurable_neg.comp hrowmeas)
  have hfirst : Measurable
      (fun A : Matrix (Fin 1) (Fin 2) ℝ => (2 : ℝ≥0∞)⁻¹ * G (row A)) :=
    (measurable_const : Measurable
      (fun _ : Matrix (Fin 1) (Fin 2) ℝ => (2 : ℝ≥0∞)⁻¹)).mul hGrow
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
        ∫⁻ A, G (row A) / 2 + G (-(row A)) / 2 ∂ν :=
      lintegral_congr (fun A => hpoint A)
    _ = (∫⁻ A, G (row A) ∂ν) / 2 +
        (∫⁻ A, G (-(row A)) ∂ν) / 2 := by
      simp only [ENNReal.div_eq_inv_mul]
      rw [lintegral_add_left hfirst]
      rw [lintegral_const_mul ((2 : ℝ≥0∞)⁻¹) hGrow,
        lintegral_const_mul ((2 : ℝ≥0∞)⁻¹) hGnegrow]
    _ = (∫⁻ θ, G θ ∂(sphereLaw 2)) / 2 +
        (∫⁻ θ, Gneg θ ∂(sphereLaw 2)) / 2 := by
      rw [hrow, hrowneg]
    _ = ∫⁻ θ, G θ ∂(sphereLaw 2) := by
      rw [hnegsphere]
      simp only [ENNReal.div_eq_inv_mul]
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- In dimension two, the frame average of the squared restriction equals the Gaussian `L²` mass
of `f`; polar transport for `0`-homogeneous functions identifies the spherical average with it. -/
lemma scratch_lintegral_restricted_norm_sq_eq_gaussian
    (ν : Measure (Matrix (Fin 1) (Fin 2) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin 2 → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi 2))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin 1) (Fin 2) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi 1)) :
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
      ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  have hframe := scratch_lintegral_restricted_norm_sq_eq_sphere
    ν hν f hfmeas hhom hres
  have hsphere_f : MemLp f 2 (sphereLaw 2) :=
    memLp_sphereLaw_of_memLp_gaussian_zeroHomogeneous
      (n := 2) (by omega) f hf hfmeas hhom
  have hsphere_sq : Integrable (fun θ : Fin 2 → ℝ => f θ ^ 2)
      (sphereLaw 2) := hsphere_f.integrable_sq
  have hsphere_nonneg : ∀ᵐ θ ∂(sphereLaw 2), 0 ≤ f θ ^ 2 :=
    ae_of_all _ (fun θ => sq_nonneg _)
  have hmass :
      ∫ θ : Fin 2 → ℝ, f θ ^ 2 ∂(sphereLaw 2) =
        ∫ x : Fin 2 → ℝ, f x ^ 2 ∂(gaussianPi 2) :=
    integral_sq_sphereLaw_eq_integral_sq_gaussianPi
      (n := 2) (by omega) hhom hfmeas.aestronglyMeasurable
  have hnormf :
      ‖hf.toLp f‖ ^ 2 =
        ∫ x : Fin 2 → ℝ, f x ^ 2 ∂(gaussianPi 2) := by
    calc
      ‖hf.toLp f‖ ^ 2 =
          ⟪hf.toLp f, hf.toLp f⟫_ℝ := by
            symm
            exact real_inner_self_eq_norm_sq _
      _ = ∫ x : Fin 2 → ℝ,
          ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℝ ∂(gaussianPi 2) := by
            exact MeasureTheory.L2.inner_def _ _
      _ = ∫ x : Fin 2 → ℝ, f x ^ 2 ∂(gaussianPi 2) := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]
        simp [Real.norm_eq_abs, sq_abs]
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖(hres A).toLp (restrictFun A f)‖ ^ 2) ∂ν =
        ∫⁻ θ, ENNReal.ofReal (f θ ^ 2) ∂(sphereLaw 2) := hframe
    _ = ENNReal.ofReal
        (∫ θ : Fin 2 → ℝ, f θ ^ 2 ∂(sphereLaw 2)) := by
      symm
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hsphere_sq hsphere_nonneg
    _ = ENNReal.ofReal
        (∫ x : Fin 2 → ℝ, f x ^ 2 ∂(gaussianPi 2)) := by
      rw [hmass]
    _ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
      rw [hnormf]

/-- A coarse bound on the top component of the level defect in dimension two, from the contraction
bound. The constant term is separated before splitting the lower integral, so the bound holds for
arbitrary restriction witnesses `hres`. -/
lemma scratch_lintegral_top_levelDefectSq_le_fin2
    (k : ℕ)
    (ν : Measure (Matrix (Fin 1) (Fin 2) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin 2 → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi 2))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin 1) (Fin 2) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi 1)) :
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := 1) k
          (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (4 * ‖hf.toLp f‖ ^ 2) := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let R : Matrix (Fin 1) (Fin 2) ℝ → ℝ :=
    fun A => ‖(hres A).toLp (restrictFun A f)‖ ^ 2
  let F : ℝ := ‖hf.toLp f‖ ^ 2
  have hglobal :
      ∫⁻ A, ENNReal.ofReal (R A) ∂ν = ENNReal.ofReal F := by
    simpa [R, F] using
      (scratch_lintegral_restricted_norm_sq_eq_gaussian
        ν hν f hf hfmeas hhom hres)
  have hpoint : ∀ᵐ A ∂ν,
      ENNReal.ofReal
          (‖levelProjL2 (n := 1) k
            (levelDefect k f A (hres A))‖ ^ 2) ≤
        ENNReal.ofReal (2 * F + 2 * R A) := by
    filter_upwards [hν.coisometry] with A hA
    apply ENNReal.ofReal_le_ofReal
    have htop := scratch_top_defect_sq_le_restriction_global
      (k := k) A hA f hf (hres A)
    dsimp [R, F]
    calc
      ‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2 ≤
          2 * ‖(hres A).toLp (restrictFun A f)‖ ^ 2 +
            2 * ‖hf.toLp f‖ ^ 2 := htop
      _ = 2 * ‖hf.toLp f‖ ^ 2 +
          2 * ‖(hres A).toLp (restrictFun A f)‖ ^ 2 := by ring
  have hrewrite (A : Matrix (Fin 1) (Fin 2) ℝ) :
      ENNReal.ofReal (2 * F + 2 * R A) =
        (2 : ℝ≥0∞) * ENNReal.ofReal F +
          (2 : ℝ≥0∞) * ENNReal.ofReal (R A) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := 1) k
          (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
        ∫⁻ A, ENNReal.ofReal (2 * F + 2 * R A) ∂ν :=
      lintegral_mono_ae hpoint
    _ = ∫⁻ A, (2 : ℝ≥0∞) * ENNReal.ofReal F +
          (2 : ℝ≥0∞) * ENNReal.ofReal (R A) ∂ν := by
      apply lintegral_congr
      intro A
      exact hrewrite A
    _ = (2 : ℝ≥0∞) * ENNReal.ofReal F +
          (2 : ℝ≥0∞) * (∫⁻ A, ENNReal.ofReal (R A) ∂ν) := by
      rw [lintegral_add_left
        (measurable_const : Measurable
          (fun _ : Matrix (Fin 1) (Fin 2) ℝ =>
            (2 : ℝ≥0∞) * ENNReal.ofReal F))]
      rw [lintegral_const_mul' (2 : ℝ≥0∞)
        (fun _ : Matrix (Fin 1) (Fin 2) ℝ => ENNReal.ofReal F) (by simp)]
      simp
      rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)]
    _ = ENNReal.ofReal (4 * F) := by
      rw [hglobal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      ring_nf
      norm_num
    _ = ENNReal.ofReal (4 * ‖hf.toLp f‖ ^ 2) := by rfl

/-- The dimension-two top estimate summed over levels `k ≤ d`. The measurability witness is the
top-component witness used in the general sum; it is needed only to commute the finite sum with
the `lintegral`. -/
lemma scratch_lintegral_sum_top_levelDefectSq_le_fin2
    (d : ℕ)
    (ν : Measure (Matrix (Fin 1) (Fin 2) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin 2 → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi 2))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin 1) (Fin 2) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi 1)) :
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (‖levelProjL2 (n := 1) k
          (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (4 * ((d : ℝ) + 1) * ‖hf.toLp f‖ ^ 2) := by
  classical
  let K : Finset ℕ := Finset.range (d + 1)
  let F : ℝ := ‖hf.toLp f‖ ^ 2
  have htop_meas (k : ℕ) (hk : k ∈ K) :
      AEMeasurable (fun A : Matrix (Fin 1) (Fin 2) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2)) ν := by
    have hproj : Measurable (fun A : Matrix (Fin 1) (Fin 2) ℝ =>
        ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) :=
      (measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal.comp
        measurable_transpose_mul_self
    have hform : Measurable (fun A : Matrix (Fin 1) (Fin 2) ℝ =>
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) :=
      measurable_const.mul hproj
    have hae : (fun A : Matrix (Fin 1) (Fin 2) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2)) =ᵐ[ν]
        (fun A : Matrix (Fin 1) (Fin 2) ℝ =>
          ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
            ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) := by
      filter_upwards [hν.coisometry] with A hA
      have hnorm := norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum
        (k := k) A hA f hf (hres A)
      have htop := top_level_sum_eq_hsNormSqDefectOfProj
        (k := k) A hA f (hres A)
      rw [hnorm, htop, ENNReal.ofReal_mul (by positivity)]
    exact hform.aemeasurable.congr hae.symm
  have hsplit :
      ∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
          (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
        ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
          (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν :=
    lintegral_finsetSum' K (fun k hk => htop_meas k hk)
  have hterm (k : ℕ) (hk : k ∈ K) :
      ∫⁻ A, ENNReal.ofReal
          (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
        ENNReal.ofReal (4 * F) := by
    simpa [F] using
      (scratch_lintegral_top_levelDefectSq_le_fin2
        k ν hν f hf hfmeas hhom hres)
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
      ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := 1) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν := by
      simpa [K] using hsplit
    _ ≤ ∑ k ∈ K, ENNReal.ofReal (4 * F) := by
      gcongr with k hk
      exact hterm k hk
    _ = ENNReal.ofReal (4 * ((d : ℝ) + 1) * F) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        simp [K, Finset.sum_const, nsmul_eq_mul]
        ring
      · intro k hk
        positivity
    _ = ENNReal.ofReal (4 * ((d : ℝ) + 1) * ‖hf.toLp f‖ ^ 2) := by rfl

/-- In dimension two, the frame average of the squared level defects, summed over `k ≤ d`, is at
most `(16 (d + 1) + genericTargetLowerTotalConst d) · ‖f‖₂² / 2²`, after adding the lower-level
estimate. -/
lemma scratch_lintegral_sum_levelDefectSq_le_fin2
    (d : ℕ)
    (ν : Measure (Matrix (Fin 1) (Fin 2) ℝ))
    (hν : IsUniformFrameLaw ν)
    (f : (Fin 2 → ℝ) → ℝ)
    (hf : MemLp f 2 (gaussianPi 2))
    (hfmeas : Measurable f)
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin 1) (Fin 2) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi 1)) :
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
      ENNReal.ofReal
        ((16 * ((d : ℝ) + 1) + genericTargetLowerTotalConst d) *
          ‖hf.toLp f‖ ^ 2 / (2 : ℝ) ^ 2) := by
  let F : ℝ := ‖hf.toLp f‖ ^ 2
  have htop := scratch_lintegral_sum_top_levelDefectSq_le_fin2
    d ν hν f hf hfmeas hhom hres
  have hsplit := lintegral_sum_levelDefectSq_le_top_add_lower
    (m := 1) (n := 2) (d := d) (hmn := by norm_num) ν hν f hf hhom hres
  have htop' :
      ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
          (‖levelProjL2 (n := 1) k
            (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
        ENNReal.ofReal (4 * ((d : ℝ) + 1) * F) := by
    simpa [F] using htop
  have hlower_eq :
      ENNReal.ofReal (genericTargetLowerTotalConst d * F /
        ((2 : ℕ) : ℝ) ^ 2) =
        ENNReal.ofReal (genericTargetLowerTotalConst d * F / (2 : ℝ) ^ 2) := by
    congr 1
  have hC : 0 ≤ genericTargetLowerTotalConst d := by
    unfold genericTargetLowerTotalConst
    apply Finset.sum_nonneg
    intro k hk
    unfold genericTargetLowerAggregateConst
    apply Finset.sum_nonneg
    intro r hr
    unfold genericTargetLowerConst
    positivity
  have htop_nonneg : 0 ≤ 4 * ((d : ℝ) + 1) * F := by
    positivity
  have hlower_nonneg :
      0 ≤ genericTargetLowerTotalConst d * F / (2 : ℝ) ^ 2 := by
    positivity
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
        (∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
          (‖levelProjL2 (n := 1) k
            (levelDefect k f A (hres A))‖ ^ 2) ∂ν) +
          ENNReal.ofReal (genericTargetLowerTotalConst d * F /
            ((2 : ℕ) : ℝ) ^ 2) := by
      simpa [F] using hsplit
    _ ≤ ENNReal.ofReal (4 * ((d : ℝ) + 1) * F) +
          ENNReal.ofReal (genericTargetLowerTotalConst d * F /
            ((2 : ℕ) : ℝ) ^ 2) := by
      exact add_le_add htop' (le_refl _)
    _ = ENNReal.ofReal (4 * ((d : ℝ) + 1) * F) +
          ENNReal.ofReal (genericTargetLowerTotalConst d * F / (2 : ℝ) ^ 2) := by
      rw [hlower_eq]
    _ = ENNReal.ofReal
        (4 * ((d : ℝ) + 1) * F +
          genericTargetLowerTotalConst d * F / (2 : ℝ) ^ 2) := by
      rw [← ENNReal.ofReal_add htop_nonneg hlower_nonneg]
    _ = ENNReal.ofReal
        ((16 * ((d : ℝ) + 1) + genericTargetLowerTotalConst d) *
          F / (2 : ℝ) ^ 2) := by
      congr 1
      ring
    _ = ENNReal.ofReal
        ((16 * ((d : ℝ) + 1) + genericTargetLowerTotalConst d) *
          ‖hf.toLp f‖ ^ 2 / (2 : ℝ) ^ 2) := by rfl

/-- The per-level second-moment bound of Theorem 6.1 in every dimension `n ≥ 2`: there is `C`
depending only on `d` such that for every uniform frame law `ν` on `(n-1)`-frames and every
measurable `0`-homogeneous `f ∈ L²(γⁿ)` with `L²` restrictions,
`∫ ∑_{k ≤ d} levelDefectSq k f A dν(A) ≤ C ‖f‖₂² / n²`. It combines the estimate for `n ≥ 3` with
the dimension-two estimate. -/
lemma scratch_exists_lintegral_sum_levelDefectSq_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 2 ≤ n → m + 1 = n →
      ∀ (ν : Measure (Matrix (Fin m) (Fin n) ℝ)), IsUniformFrameLaw ν →
      ∀ (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)),
        Measurable f →
        IsZeroHomogeneous f →
        ∀ hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
          MemLp (restrictFun A f) 2 (gaussianPi m),
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
          ENNReal.ofReal (C * ‖hf.toLp f‖ ^ 2 / (n : ℝ) ^ 2) := by
  obtain ⟨Cpos, hCpos, hpos⟩ :=
    scratch_exists_lintegral_sum_levelDefectSq_le_pos d
  let Ctwo : ℝ :=
    16 * ((d : ℝ) + 1) + genericTargetLowerTotalConst d
  let C : ℝ := Cpos + Ctwo + 1
  have hlower : 0 ≤ genericTargetLowerTotalConst d := by
    unfold genericTargetLowerTotalConst
    apply Finset.sum_nonneg
    intro k hk
    unfold genericTargetLowerAggregateConst
    apply Finset.sum_nonneg
    intro r hr
    unfold genericTargetLowerConst
    positivity
  have hCtwo : 0 ≤ Ctwo := by
    dsimp [Ctwo]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hCpos_le : Cpos ≤ C := by
    dsimp [C]
    linarith
  have hCtwo_le : Ctwo ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro m n hn hmn ν hν f hf hfmeas hfhom hres
  let I : ℝ := ‖hf.toLp f‖ ^ 2
  have hI : 0 ≤ I := by dsimp [I]; positivity
  by_cases hn2 : n = 2
  · subst n
    have hm : m = 1 := by omega
    subst m
    have htwo := scratch_lintegral_sum_levelDefectSq_le_fin2
      d ν hν f hf hfmeas hfhom hres
    calc
      ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
          ENNReal.ofReal (Ctwo * I / (2 : ℝ) ^ 2) := by
        simpa [Ctwo, I] using htwo
      _ ≤ ENNReal.ofReal (C * I / (2 : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (sq_nonneg (2 : ℝ))
        exact mul_le_mul_of_nonneg_right hCtwo_le hI
      _ = ENNReal.ofReal (C * ‖hf.toLp f‖ ^ 2 / ((2 : ℕ) : ℝ) ^ 2) := by
        rfl
  · obtain ⟨N, hnform⟩ : ∃ N : ℕ, n = N + 2 := by
      refine ⟨n - 2, ?_⟩
      omega
    subst n
    have hN : 0 < N := by omega
    have hm : m = N + 1 := by omega
    subst m
    have hhigh := hpos hN ν hν f hf hfmeas hfhom hres
    calc
      ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
          ENNReal.ofReal (Cpos * I / ((N + 2 : ℕ) : ℝ) ^ 2) := by
        simpa [I] using hhigh
      _ ≤ ENNReal.ofReal (C * I / ((N + 2 : ℕ) : ℝ) ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (sq_nonneg ((N + 2 : ℕ) : ℝ))
        exact mul_le_mul_of_nonneg_right hCpos_le hI
      _ = ENNReal.ofReal
          (C * ‖hf.toLp f‖ ^ 2 / ((N + 2 : ℕ) : ℝ) ^ 2) := by rfl

end
end UniqueGames.EldanMoshkovitz
