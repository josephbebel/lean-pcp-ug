import UniqueGames.EldanMoshkovitz.Concentration
import UniqueGames.EldanMoshkovitz.Radial.SphereAggregate

/-!
# Frame bound on the top level defects of the radial polynomial model

This file specializes the radial `Q_k` estimate (`exists_Qk_radial_le_of_natDegree_le`) to a
uniformly random frame `A` (a random `(N + 1) × (N + 2)` matrix with orthonormal rows, law
`IsUniformFrameLaw`), for the radial model `f(x) = p(x_l √n / |x|)` of §6.3 of Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games*.

* `exists_lintegral_top_levelDefectSq_radial_le_of_natDegree_le`: the expected sum over
  `k ≤ d` of the squared top (degree-`k`) component of the level-`k` restriction defect is at
  most `C ‖p‖²_γ / (N + 2)²`, with `‖p‖_γ` the one-dimensional Gaussian `L²` norm of `p`.
* `exists_lintegral_levelDefectSq_radial_le_of_natDegree_le`: adding the lower-level part
  bounded by `lintegral_sum_levelDefectSq_le_top_add_lower`, the full expected squared level
  defect is at most that bound plus `genericTargetLowerTotalConst d · ‖f‖² / (N + 2)²`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

set_option maxHeartbeats 20000000 in
/-- Bound on the top components of the level defects of the radial model: given `d`, `D` and
`N`, there is `C > 0` such that for every polynomial `p` of degree at most `D` with
`4 (deg p + 3) + 1 ≤ N`, every coordinate `l` and every uniform frame law `ν`, the `ν`-integral
of `∑_{k ≤ d} ‖P_k(levelDefect k f A)‖²` is at most `C ‖p‖²_γ / (N + 2)²`. The statement
quantifies `C` after `N`, so as stated `C` may depend on `N`; the constant built in the proof
depends only on `d` and `D`. -/
theorem exists_lintegral_top_levelDefectSq_radial_le_of_natDegree_le (d D N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {l : Fin (N + 1 + 1)},
          4 * (p.natDegree + 3) + 1 ≤ N →
        ∀ (ν : Measure (Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ)),
          IsUniformFrameLaw ν →
        ∀ hres : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ,
          MemLp (restrictFun A (radialPolynomialFunction p l)) 2
            (gaussianPi (N + 1)),
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
            ENNReal.ofReal
              (‖levelProjL2 (n := N + 1) k
                (levelDefect k (radialPolynomialFunction p l) A (hres A))‖ ^ 2) ∂ν ≤
          ENNReal.ofReal
            (C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2) := by
  let Cq : ℕ → ℝ := fun k =>
    Classical.choose (exists_Qk_radial_le_of_natDegree_le D k)
  let C : ℝ := 1 + ∑ k ∈ Finset.range (d + 1),
    4 * (Nat.factorial k : ℝ)⁻¹ * Cq k
  have hCq_spec (k : ℕ) :
      0 < Cq k ∧
        ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
          ∀ {l : Fin (N + 1 + 1)},
            4 * (p.natDegree + 3) + 1 ≤ N →
            Qk k (radialPolynomialFunction p l) ≤
              4 * (Cq k * ‖polynomialGaussianL2 p‖ ^ 2) /
                ((N : ℝ) + 2) ^ 2 := by
    dsimp [Cq]
    exact ⟨(Classical.choose_spec
      (exists_Qk_radial_le_of_natDegree_le D k)).1,
      (Classical.choose_spec
        (exists_Qk_radial_le_of_natDegree_le D k)).2 N⟩
  have hCq_nonneg (k : ℕ) : 0 ≤ Cq k := (hCq_spec k).1.le
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    have hsum : 0 ≤ ∑ k ∈ Finset.range (d + 1),
        4 * (Nat.factorial k : ℝ)⁻¹ * Cq k := by
      apply Finset.sum_nonneg
      intro k hk
      have hfac : 0 ≤ (Nat.factorial k : ℝ)⁻¹ := by positivity
      exact mul_nonneg (mul_nonneg (by positivity) hfac) (hCq_nonneg k)
    linarith
  · intro p hp l hN ν hν hres
    let f : (Fin (N + 1 + 1) → ℝ) → ℝ := radialPolynomialFunction p l
    have hfmeas : Measurable f := by
      dsimp [f]
      exact measurable_radialPolynomialFunction p l
    have hf : MemLp f 2 (gaussianPi (N + 1 + 1)) := by
      let B : ℝ := absCoeffSum p *
        (1 + Real.sqrt (N + 1 + 1 : ℝ)) ^ p.natDegree
      apply MemLp.of_bound hfmeas.aestronglyMeasurable B
      exact ae_of_all _ (fun x => by
        simpa [B, f] using norm_radialPolynomialFunction_le p l x)
    have hres' : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ,
        MemLp (restrictFun A f) 2 (gaussianPi (N + 1)) := by
      simpa [f] using hres
    have hn : 0 < N + 1 + 1 := by omega
    let K : Finset ℕ := Finset.range (d + 1)
    let pNormSq : ℝ := ‖polynomialGaussianL2 p‖ ^ 2
    let Dn : ℝ := ((N : ℝ) + 2) ^ 2
    have hP : 0 ≤ pNormSq := by
      dsimp [pNormSq]
      exact sq_nonneg _
    have hDn : 0 < Dn := by
      dsimp [Dn]
      positivity
    have htop_meas (k : ℕ) :
        AEMeasurable (fun A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ =>
          ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2)) ν := by
      have hproj : Measurable (fun A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ =>
          ENNReal.ofReal
            (hsNormSqDefectOfProj k f (A.transpose * A))) :=
        (measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal.comp
          measurable_transpose_mul_self
      have hform : Measurable (fun A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ =>
          ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
            ENNReal.ofReal
              (hsNormSqDefectOfProj k f (A.transpose * A))) :=
        measurable_const.mul hproj
      have hae : (fun A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ =>
          ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2)) =ᵐ[ν]
          (fun A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ =>
            ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
              ENNReal.ofReal
                (hsNormSqDefectOfProj k f (A.transpose * A))) := by
        filter_upwards [hν.coisometry] with A hA
        have hnorm := norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum
          (k := k) A hA f hf (hres' A)
        have htop := top_level_sum_eq_hsNormSqDefectOfProj
          (k := k) A hA f (hres' A)
        rw [hnorm, htop, ENNReal.ofReal_mul (by positivity)]
      exact hform.aemeasurable.congr hae.symm
    have hpointwise_constant (k : ℕ) :
        0 < Classical.choose
          (exists_hsNormSqDefect_radial_le_of_natDegree_le D k) ∧
          ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
            ∀ {l : Fin (N + 1 + 1)} {θ : Fin (N + 1 + 1) → ℝ},
              θ ⬝ᵥ θ = 1 → 4 * (p.natDegree + 3) + 1 ≤ N →
              hsNormSqDefect k (radialPolynomialFunction p l) θ ≤
                Classical.choose
                    (exists_hsNormSqDefect_radial_le_of_natDegree_le D k) *
                  ‖polynomialGaussianL2 p‖ ^ 2 *
                  (θ l ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
      exact ⟨(Classical.choose_spec
        (exists_hsNormSqDefect_radial_le_of_natDegree_le D k)).1,
        (Classical.choose_spec
          (exists_hsNormSqDefect_radial_le_of_natDegree_le D k)).2 N⟩
    have hsphere_meas (k : ℕ) :
        AEStronglyMeasurable
          (fun θ : Fin (N + 1 + 1) → ℝ => hsNormSqDefect k f θ)
          (sphereLaw (N + 1 + 1)) := by
      have hcomp : Measurable
          (fun θ : Fin (N + 1 + 1) → ℝ =>
            hsNormSqDefectOfProj k f (projPerpMatrix θ)) :=
        (measurable_hsNormSqDefectOfProj (k := k) hfmeas).comp
          measurable_projPerpMatrix
      simpa [f, hsNormSqDefectOfProj_projPerpMatrix] using hcomp.aestronglyMeasurable
    have hsphere_int (k : ℕ) :
        Integrable
          (fun θ : Fin (N + 1 + 1) → ℝ => hsNormSqDefect k f θ)
          (sphereLaw (N + 1 + 1)) := by
      let Ck : ℝ := Classical.choose
        (exists_hsNormSqDefect_radial_le_of_natDegree_le D k)
      let Hk : ℝ := Ck * pNormSq
      have hcomp : Integrable
          (fun θ : Fin (N + 1 + 1) → ℝ =>
            Hk * (θ l ^ 4 + 1 / ((N : ℝ) + 2) ^ 2))
          (sphereLaw (N + 1 + 1)) := by
        have h := integrable_fourthPlusConst hn l Hk
        simpa [Nat.cast_add, add_assoc] using h
      have hbound : ∀ᵐ θ ∂(sphereLaw (N + 1 + 1)),
          hsNormSqDefect k f θ ≤
            Hk * (θ l ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
        filter_upwards [ae_dotProduct_self_sphereLaw hn] with θ hθ
        have h := (hpointwise_constant k).2 p hp (l := l) (θ := θ) hθ hN
        simpa [f, Ck, Hk, pNormSq] using h
      have hnorm : ∀ᵐ θ ∂(sphereLaw (N + 1 + 1)),
          ‖hsNormSqDefect k f θ‖ ≤
            Hk * (θ l ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
        filter_upwards [hbound] with θ hθ
        rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSqDefect_nonneg k f θ)]
        exact hθ
      exact hcomp.mono' (hsphere_meas k) hnorm
    have hsphere_nonneg (k : ℕ) :
        ∀ᵐ θ ∂(sphereLaw (N + 1 + 1)), 0 ≤ hsNormSqDefect k f θ :=
      ae_of_all _ (fun θ => hsNormSqDefect_nonneg k f θ)
    have hQ (k : ℕ) :
        Qk k f ≤ 4 * (Cq k * pNormSq) / Dn := by
      have h := (hCq_spec k).2 p hp (l := l) hN
      simpa [f, pNormSq, Dn] using h
    have hlin (k : ℕ) :
        ∫⁻ θ : Fin (N + 1 + 1) → ℝ,
            ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw (N + 1 + 1)) =
          ENNReal.ofReal (Qk k f) := by
      unfold Qk
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hsphere_int k) (hsphere_nonneg k)).symm
    have htop_bound (k : ℕ) :
        ∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2) ∂ν ≤
          ENNReal.ofReal (4 * ((Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq) / Dn) := by
      have htop := lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
        (hmn := by rfl) ν hν f hf hres'
          ((measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal)
      calc
        ∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2) ∂ν =
            ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
              ∫⁻ θ : Fin (N + 1 + 1) → ℝ,
                ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw (N + 1 + 1)) := htop
        _ = ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) * ENNReal.ofReal (Qk k f) := by
          rw [hlin k]
        _ = ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹ * Qk k f) := by
          rw [ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal
            ((Nat.factorial k : ℝ)⁻¹ * (4 * (Cq k * pNormSq) / Dn)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left (hQ k) (by positivity)
        _ = ENNReal.ofReal (4 * ((Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq) / Dn) := by
          congr 1
          ring
    have hsplit :
        ∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
            (levelDefect k f A (hres' A))‖ ^ 2) ∂ν =
          ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2) ∂ν :=
      lintegral_finsetSum' K (fun k hk => htop_meas k)
    have hterm_nonneg (k : ℕ) (hk : k ∈ K) :
        0 ≤ 4 * ((Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq) / Dn := by
      have hfac : 0 ≤ (Nat.factorial k : ℝ)⁻¹ := by positivity
      have hprod : 0 ≤ (Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq :=
        mul_nonneg (mul_nonneg hfac (hCq_nonneg k)) hP
      exact div_nonneg (mul_nonneg (by positivity) hprod) hDn.le
    have hsum :
        ∑ k ∈ K, ENNReal.ofReal
            (4 * ((Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq) / Dn) =
          ENNReal.ofReal
            ((∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * pNormSq / Dn) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        calc
          (∑ k ∈ K, 4 * ((Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq) / Dn) =
              ∑ k ∈ K, (4 * (Nat.factorial k : ℝ)⁻¹ * Cq k / Dn) * pNormSq := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
          _ = (∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k / Dn) * pNormSq := by
            rw [Finset.sum_mul]
          _ = (∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * pNormSq / Dn := by
            rw [← Finset.sum_div]
            ring
      · intro k hk
        exact hterm_nonneg k hk
    have htop_sum :
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2) ∂ν ≤
          ENNReal.ofReal
            ((∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * pNormSq / Dn) := by
      calc
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
            (‖levelProjL2 (n := N + 1) k
              (levelDefect k f A (hres' A))‖ ^ 2) ∂ν =
            ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
              (‖levelProjL2 (n := N + 1) k
                (levelDefect k f A (hres' A))‖ ^ 2) ∂ν := by
          simpa [K] using hsplit
        _ ≤ ∑ k ∈ K, ENNReal.ofReal
            (4 * ((Nat.factorial k : ℝ)⁻¹ * Cq k * pNormSq) / Dn) := by
          gcongr with k hk
          exact htop_bound k
        _ = ENNReal.ofReal
            ((∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * pNormSq / Dn) := hsum
    calc
      ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
          (‖levelProjL2 (n := N + 1) k
            (levelDefect k f A (hres' A))‖ ^ 2) ∂ν ≤
        ENNReal.ofReal
          ((∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * pNormSq / Dn) := htop_sum
      _ ≤ ENNReal.ofReal (C * pNormSq / Dn) := by
        apply ENNReal.ofReal_le_ofReal
        have hbase :
            (∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) ≤ C := by
          dsimp [C]
          linarith
        have hPdiv : 0 ≤ pNormSq / Dn := div_nonneg hP hDn.le
        calc
          (∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * pNormSq / Dn =
              (∑ k ∈ K, 4 * (Nat.factorial k : ℝ)⁻¹ * Cq k) * (pNormSq / Dn) := by
                ring
          _ ≤ C * (pNormSq / Dn) := mul_le_mul_of_nonneg_right hbase hPdiv
          _ = C * pNormSq / Dn := by ring
      _ = ENNReal.ofReal
          (C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2) := by
        rfl

set_option maxHeartbeats 16000000 in
/-- The level-defect bound for the radial model in the paper's form: under the hypotheses of
`exists_lintegral_top_levelDefectSq_radial_le_of_natDegree_le`, the `ν`-integral of
`∑_{k ≤ d} levelDefectSq k f A` is at most `C ‖p‖²_γ / (N + 2)²` plus
`genericTargetLowerTotalConst d · ‖f‖²_{L²(γ_{N+2})} / (N + 2)²`. The second term still uses
the ambient norm of `f`, not the one-dimensional Gaussian norm of `p`. -/
theorem exists_lintegral_levelDefectSq_radial_le_of_natDegree_le (d D N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {l : Fin (N + 1 + 1)},
          4 * (p.natDegree + 3) + 1 ≤ N →
        ∀ (ν : Measure (Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ)),
          IsUniformFrameLaw ν →
        ∀ hf : MemLp (radialPolynomialFunction p l) 2
            (gaussianPi (N + 1 + 1)),
        ∀ hres : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1 + 1)) ℝ,
          MemLp (restrictFun A (radialPolynomialFunction p l)) 2
            (gaussianPi (N + 1)),
        ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
            levelDefectSq k (radialPolynomialFunction p l) hres A ∂ν ≤
          ENNReal.ofReal
              (C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2) +
            ENNReal.ofReal
              (genericTargetLowerTotalConst d *
                ‖hf.toLp (radialPolynomialFunction p l)‖ ^ 2 /
                  ((N + 1 + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨C, hCpos, htop⟩ :=
    exists_lintegral_top_levelDefectSq_radial_le_of_natDegree_le d D N
  refine ⟨C, hCpos, ?_⟩
  intro p hp l hN ν hν hf hres
  have hsplit := lintegral_sum_levelDefectSq_le_top_add_lower
    (m := N + 1) (n := N + 1 + 1) (d := d) (by rfl) ν hν
    (radialPolynomialFunction p l) hf
    (radialPolynomialFunction_isZeroHomogeneous p l) hres
  have htop' := htop p hp (l := l) hN ν hν hres
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
        levelDefectSq k (radialPolynomialFunction p l) hres A ∂ν ≤
        (∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
          (‖levelProjL2 (n := N + 1) k
            (levelDefect k (radialPolynomialFunction p l) A (hres A))‖ ^ 2) ∂ν) +
          ENNReal.ofReal (genericTargetLowerTotalConst d *
            ‖hf.toLp (radialPolynomialFunction p l)‖ ^ 2 /
              ((N + 1 + 1 : ℕ) : ℝ) ^ 2) := hsplit
    _ ≤ ENNReal.ofReal
          (C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2) +
          ENNReal.ofReal (genericTargetLowerTotalConst d *
            ‖hf.toLp (radialPolynomialFunction p l)‖ ^ 2 /
              ((N + 1 + 1 : ℕ) : ℝ) ^ 2) := by
      exact add_le_add_left htop' _

end
end UniqueGames.EldanMoshkovitz
