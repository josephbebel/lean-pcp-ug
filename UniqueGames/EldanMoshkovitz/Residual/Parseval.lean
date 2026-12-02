import UniqueGames.EldanMoshkovitz.Residual.Perturbed
import UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion
import UniqueGames.EldanMoshkovitz.HyperplaneBarycenter
import UniqueGames.EldanMoshkovitz.Frame.Rotated
import UniqueGames.EldanMoshkovitz.RotatedHyperplaneBarycenter
import UniqueGames.EldanMoshkovitz.Restriction
import Gaussian.Linear.PiSplitLast

/-!
# Parseval for the rotated residual family in §6.3

The residual terms `T_res` and `T'_res` in §6.3 of Eldan–Moshkovitz are Hermite coefficients of a
fixed scalar residual function, read in a rotated orthonormal frame.  This file proves the
Bessel/Parseval step that precedes the scalar estimates: the sum of the squared rotated
coefficients is at most `k!` times the Gaussian `L²` mass of the residual function
(`sum_sq_rotated_hermite_coeff_le`).  It then transports each residual to the product
coordinates of the scalar estimates and obtains bounds of order `θ⁴ + 1/(N+2)²` and `1/(N+2)²`
for the coefficient families, including their restrictions to tuples avoiding the normal.

The orthogonal change of variables is made once; the tensor index sum and the coefficient
integrals are not expanded.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The transpose of a square co-isometry is a co-isometry. -/

lemma isCoIsometry_transpose_of_square
    {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q) :
    IsCoIsometry Q.transpose := by
  have hmul : Q.transpose * Q.transpose.transpose = Q.transpose * Q := by
    rw [Matrix.transpose_transpose]
  rw [IsCoIsometry, hmul]
  exact mul_eq_one_comm.1 hQ

lemma transpose_mul_self_of_isCoIsometry_square
    {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q) :
    Q.transpose * Q = 1 := by
  have hQT := isCoIsometry_transpose_of_square hQ
  simpa [IsCoIsometry, Matrix.transpose_transpose] using hQT

/-! ## The product-Gaussian coordinates for `T'_res`

The scalar estimate in `UniqueGames.EldanMoshkovitz.Residual.Perturbed` uses the product
coordinates `(W, V, R)`, while the tensor Parseval statement uses one Gaussian vector.  The map
below identifies the two; its Gaussian vector is ordered `(R, V, W)`, the order produced by two
applications of `Gaussian.splitLast`.
-/

/-- The coordinate map `(W, (V, R)) ↦ (R, V, W) ∈ ℝ^{N+2}`, with `R ∈ ℝ^N` placed first; it
preserves the standard Gaussian measure (`measurePreserving_perturbedResidualCoordinateMap`). -/
def perturbedResidualCoordinateMap (N : ℕ) :
    ℝ × (ℝ × (Fin N → ℝ)) → (Fin (N + 1 + 1) → ℝ) :=
  fun z =>
    (Gaussian.splitLast (N + 1)).symm
      ((Gaussian.splitLast N).symm (z.2.2, z.2.1), z.1)

/-- The second bracket of `T'_res` as a function on `ℝ^{N+2}`:
`p(W / √((V² + |R|²)/(N+2))) - p(W / √(|R|²/(N+2)))`, with `W` the last coordinate, `V` the one
before it and `R` the first `N`. -/
def perturbedResidualGaussian (p : Polynomial ℝ) {N : ℕ}
    (x : Fin (N + 1 + 1) → ℝ) : ℝ :=
  p.eval (x (Fin.last (N + 1)) /
      Real.sqrt ((x (Fin.castSucc (Fin.last N)) ^ 2 +
        gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
          ((N : ℝ) + 2))) -
    p.eval (x (Fin.last (N + 1)) /
      Real.sqrt (gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
        ((N : ℝ) + 2)))

lemma measurable_gammaNorm (N : ℕ) :
    Measurable (gammaNorm : (Fin N → ℝ) → ℝ) := by
  change Measurable (fun y : Fin N → ℝ =>
    ‖(WithLp.toLp (2 : ℝ≥0∞) y : EuclideanSpace ℝ (Fin N))‖)
  exact measurable_norm.comp
    (WithLp.measurable_toLp (2 : ℝ≥0∞) (Fin N → ℝ))

lemma measurable_perturbedResidualGaussian (p : Polynomial ℝ) {N : ℕ} :
    Measurable (perturbedResidualGaussian p : (Fin (N + 1 + 1) → ℝ) → ℝ) := by
  unfold perturbedResidualGaussian
  have hcoord : Measurable (fun x : Fin (N + 1 + 1) → ℝ => x (Fin.last (N + 1))) :=
    measurable_pi_apply _
  have hcoordV : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.castSucc (Fin.last N))) := measurable_pi_apply _
  have hcoordR : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) := by
    exact Measurable.of_eval (fun i => measurable_pi_apply _)
  have hrad : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) :=
    (measurable_gammaNorm N).comp hcoordR
  have hp : Measurable (fun t : ℝ => p.eval t) := p.continuous.measurable
  have hfirst : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.last (N + 1)) /
        Real.sqrt ((x (Fin.castSucc (Fin.last N)) ^ 2 +
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
            ((N : ℝ) + 2))) := by
    have hV2 := hcoordV.pow_const 2
    have hR2 := hrad.pow_const 2
    have hsum := hV2.add hR2
    have hden : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
        (x (Fin.castSucc (Fin.last N)) ^ 2 +
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
            ((N : ℝ) + 2)) :=
      hsum.div (measurable_const : Measurable
        (fun _ : Fin (N + 1 + 1) → ℝ => ((N : ℝ) + 2)))
    exact hcoord.div hden.sqrt
  have hsecond : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.last (N + 1)) /
        Real.sqrt (gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
          ((N : ℝ) + 2))) := by
    have hR2 := hrad.pow_const 2
    have hden : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
        gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
          ((N : ℝ) + 2)) :=
      hR2.div (measurable_const : Measurable
        (fun _ : Fin (N + 1 + 1) → ℝ => ((N : ℝ) + 2)))
    exact hcoord.div hden.sqrt
  exact (hp.comp hfirst).sub (hp.comp hsecond)

theorem measurePreserving_perturbedResidualCoordinateMap (N : ℕ) :
    MeasurePreserving (perturbedResidualCoordinateMap N) (perturbedResidualLaw N)
      (_root_.gaussianPi (N + 1 + 1)) := by
  let μW : Measure ℝ := gaussianReal 0 1
  let μV : Measure ℝ := gaussianReal 0 1
  let μR : Measure (Fin N → ℝ) := _root_.gaussianPi N
  have hsplitN :
      MeasurePreserving (Gaussian.splitLast N).symm (μR.prod μV)
        (_root_.gaussianPi (N + 1)) :=
    ⟨(Gaussian.splitLast N).symm.measurable, by
      simpa [μR, μV] using Gaussian.gaussianPi_map_splitLast_symm N⟩
  have hsplitOuter :
      MeasurePreserving (Gaussian.splitLast (N + 1)).symm
        ((_root_.gaussianPi (N + 1)).prod μW) (_root_.gaussianPi (N + 1 + 1)) :=
    ⟨(Gaussian.splitLast (N + 1)).symm.measurable, by
      simpa [μW] using Gaussian.gaussianPi_map_splitLast_symm (N + 1)⟩
  have hswapVR :
      MeasurePreserving Prod.swap (μV.prod μR) (μR.prod μV) :=
    Measure.measurePreserving_swap
  have hfirst :
      MeasurePreserving (Prod.map (id : ℝ → ℝ) Prod.swap)
        (μW.prod (μV.prod μR)) (μW.prod (μR.prod μV)) :=
    (MeasurePreserving.id μW).prod hswapVR
  have houterSwap :
      MeasurePreserving Prod.swap (μW.prod (μR.prod μV)) ((μR.prod μV).prod μW) :=
    Measure.measurePreserving_swap
  have hreorder :
      MeasurePreserving (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          ((z.2.2, z.2.1), z.1))
        (μW.prod (μV.prod μR)) ((μR.prod μV).prod μW) := by
    convert houterSwap.comp hfirst using 1
    simp [Function.comp_def, Prod.map, Prod.swap]
  have hinner :
      MeasurePreserving (Prod.map (Gaussian.splitLast N).symm (id : ℝ → ℝ))
        ((μR.prod μV).prod μW)
        ((_root_.gaussianPi (N + 1)).prod μW) :=
    hsplitN.prod (MeasurePreserving.id μW)
  have hcoord :
      MeasurePreserving (perturbedResidualCoordinateMap N)
        (μW.prod (μV.prod μR)) (_root_.gaussianPi (N + 1 + 1)) := by
    have h := hsplitOuter.comp (hinner.comp hreorder)
    change MeasurePreserving
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        (Gaussian.splitLast (N + 1)).symm
          ((Gaussian.splitLast N).symm (z.2.2, z.2.1), z.1))
      (μW.prod (μV.prod μR)) (_root_.gaussianPi (N + 1 + 1))
    exact h
  simpa [perturbedResidualLaw, μW, μV, μR] using hcoord

lemma perturbedResidualGaussian_comp_coordinate (p : Polynomial ℝ) {N : ℕ}
    (z : ℝ × (ℝ × (Fin N → ℝ))) :
    perturbedResidualGaussian p (perturbedResidualCoordinateMap N z) =
      p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) -
        p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2))) := by
  simp [perturbedResidualGaussian, perturbedResidualCoordinateMap,
    Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases]

theorem integral_gaussian_perturbedResidual_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∫ x : Fin (N + 1 + 1) → ℝ, (perturbedResidualGaussian p x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) ≤
      perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 := by
  have hcoord := measurePreserving_perturbedResidualCoordinateMap N
  have hmeas := measurable_perturbedResidualGaussian p (N := N)
  have hsq : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (perturbedResidualGaussian p x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (hmeas.pow_const 2).aestronglyMeasurable
  have hsq_map : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (perturbedResidualGaussian p x) ^ 2)
      (Measure.map (perturbedResidualCoordinateMap N) (perturbedResidualLaw N)) := by
    rw [hcoord.map_eq]
    exact hsq
  have hchange :
      (∫ x : Fin (N + 1 + 1) → ℝ, (perturbedResidualGaussian p x) ^ 2
          ∂(_root_.gaussianPi (N + 1 + 1))) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2
            ∂(perturbedResidualLaw N) := by
    calc
      (∫ x : Fin (N + 1 + 1) → ℝ, (perturbedResidualGaussian p x) ^ 2
          ∂(_root_.gaussianPi (N + 1 + 1))) =
          ∫ x : Fin (N + 1 + 1) → ℝ, (perturbedResidualGaussian p x) ^ 2
            ∂(Measure.map (perturbedResidualCoordinateMap N) (perturbedResidualLaw N)) := by
        rw [hcoord.map_eq]
      _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2
            ∂(perturbedResidualLaw N) := by
        exact integral_map hcoord.measurable.aemeasurable hsq_map
  calc
    (∫ x : Fin (N + 1 + 1) → ℝ, (perturbedResidualGaussian p x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1))) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2
            ∂(perturbedResidualLaw N) := hchange
    _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
              ((N : ℝ) + 2))) -
            p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2)))) ^ 2
          ∂(perturbedResidualLaw N) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [perturbedResidualGaussian_comp_coordinate]
    _ ≤ perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 :=
      integral_perturbed_residual_le p hN

/-- Bessel's inequality for a rotated Hermite coefficient family: for a co-isometry `Q` and
`g ∈ L²` of the Gaussian, `∑_I (𝔼[g(x) H_k(x)[Q e_{I 1}, …, Q e_{I k}]])² ≤ k! ‖g‖²`. -/

theorem sum_sq_rotated_hermite_coeff_le
    {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 (gaussianPi n)) :
    ∑ I : Fin k → Fin n,
        (∫ x : Fin n → ℝ,
          g x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) ∂(gaussianPi n)) ^ 2
      ≤ (Nat.factorial k : ℝ) * ‖hg.toLp g‖ ^ 2 := by
  let gQ : (Fin n → ℝ) → ℝ := fun y => g (Q *ᵥ y)
  have hmp : MeasurePreserving (fun y : Fin n → ℝ => Q *ᵥ y)
      (gaussianPi n) (gaussianPi n) := measurePreserving_mulVec hQ
  have hgQ : MemLp gQ 2 (gaussianPi n) := by
    simpa [gQ, Function.comp_def] using hg.comp_measurePreserving hmp
  have hnormQ : ‖hgQ.toLp gQ‖ = ‖hg.toLp g‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      hg.aestronglyMeasurable hmp
    simpa [gQ, Function.comp_def] using congrArg ENNReal.toReal hnorm
  have hQt : Q.transpose * Q = 1 := transpose_mul_self_of_isCoIsometry_square hQ
  have hcoeff : ∀ I : Fin k → Fin n,
      (∫ x : Fin n → ℝ,
        g x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) ∂(gaussianPi n)) =
        barycenter k gQ I := by
    intro I
    have hform : ∀ x : Fin n → ℝ,
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) =
          hermiteTensorEntry (Q.transpose *ᵥ x) I := by
      intro x
      exact hermiteTensorForm_rotatedBasis hQ x I
    have hF : AEStronglyMeasurable
        (fun x : Fin n → ℝ => g x * hermiteTensorEntry (Q.transpose *ᵥ x) I)
        (gaussianPi n) := by
      have hpoly : Measurable
          (fun x : Fin n → ℝ => hermiteTensorEntry (Q.transpose *ᵥ x) I) :=
        (measurable_hermiteTensorEntry I).comp (measurable_mulVec Q.transpose)
      exact hg.aestronglyMeasurable.mul hpoly.aestronglyMeasurable
    have hchange :
        (∫ x : Fin n → ℝ,
          g x * hermiteTensorEntry (Q.transpose *ᵥ x) I ∂(gaussianPi n)) =
          ∫ y : Fin n → ℝ,
            g (Q *ᵥ y) * hermiteTensorEntry y I ∂(gaussianPi n) := by
      have hFmap : AEStronglyMeasurable
          (fun x : Fin n → ℝ => g x * hermiteTensorEntry (Q.transpose *ᵥ x) I)
          (Measure.map (fun y : Fin n → ℝ => Q *ᵥ y) (gaussianPi n)) := by
        rw [hmp.map_eq]
        exact hF
      calc
        (∫ x : Fin n → ℝ,
            g x * hermiteTensorEntry (Q.transpose *ᵥ x) I ∂(gaussianPi n)) =
            ∫ x : Fin n → ℝ,
              g x * hermiteTensorEntry (Q.transpose *ᵥ x) I
                ∂(Measure.map (fun y : Fin n → ℝ => Q *ᵥ y) (gaussianPi n)) := by
          rw [hmp.map_eq]
        _ = ∫ y : Fin n → ℝ,
              g (Q *ᵥ y) * hermiteTensorEntry (Q.transpose *ᵥ (Q *ᵥ y)) I
                ∂(gaussianPi n) := by
          exact integral_map hmp.measurable.aemeasurable hFmap
        _ = ∫ y : Fin n → ℝ,
              g (Q *ᵥ y) * hermiteTensorEntry y I ∂(gaussianPi n) := by
          apply integral_congr_ae
          filter_upwards [] with y
          rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]
    calc
      (∫ x : Fin n → ℝ,
          g x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) ∂(gaussianPi n)) =
          ∫ x : Fin n → ℝ,
            g x * hermiteTensorEntry (Q.transpose *ᵥ x) I ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hform x]
      _ = ∫ y : Fin n → ℝ,
            g (Q *ᵥ y) * hermiteTensorEntry y I ∂(gaussianPi n) := hchange
      _ = barycenter k gQ I := by rfl
  have hsum :
      ∑ I : Fin k → Fin n,
          (∫ x : Fin n → ℝ,
            g x * hermiteTensorForm x
              (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) ∂(gaussianPi n)) ^ 2 =
        hsNormSqBarycenter k gQ := by
    rw [hsNormSqBarycenter]
    exact Finset.sum_congr rfl (fun I _ => by rw [hcoeff I])
  have hproj :
      ‖levelProjL2 (n := n) k (hgQ.toLp gQ)‖ ^ 2 ≤ ‖hgQ.toLp gQ‖ ^ 2 := by
    rw [norm_sq_levelProjL2]
    have h := (Gaussian.hermiteL2_orthonormal (n := n)).sum_inner_products_le
      (x := hgQ.toLp gQ) (s := levelMultiIndexFinset n k)
    simpa [Real.norm_eq_abs, sq_abs] using h
  calc
    ∑ I : Fin k → Fin n,
        (∫ x : Fin n → ℝ,
          g x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ)) ∂(gaussianPi n)) ^ 2 =
        hsNormSqBarycenter k gQ := hsum
    _ = (Nat.factorial k : ℝ) * ‖levelProjL2 (n := n) k (hgQ.toLp gQ)‖ ^ 2 :=
      hsNormSqBarycenter_eq_factorial_mul_levelProj k gQ hgQ
    _ ≤ (Nat.factorial k : ℝ) * ‖hgQ.toLp gQ‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_left hproj (by positivity)
    _ = (Nat.factorial k : ℝ) * ‖hg.toLp g‖ ^ 2 := by rw [hnormQ]

lemma perturbedResidualGaussian_sq_le_weight_ae (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2 ≤
        perturbedResidualWeight p N z := by
  have hNpos : 0 < N := by omega
  filter_upwards [perturbed_ae_snd_ne_zero N hNpos] with z hz
  rw [perturbedResidualGaussian_comp_coordinate]
  have hr : 0 < gammaNorm z.2.2 := gammaNorm_pos hz
  have hpoint := perturbed_eval_sq_le p (n := N + 2)
    (w := z.1) (v := z.2.1) (r := gammaNorm z.2.2) (by omega) hr
  have hrpow0 : gammaNorm z.2.2 ^ (-((6 : ℕ) : ℝ)) =
      (gammaNorm z.2.2 ^ 6)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  have hrpowq : gammaNorm z.2.2 ^ (-((2 * (p.natDegree + 3) : ℕ) : ℝ)) =
      (gammaNorm z.2.2 ^ (2 * (p.natDegree + 3)))⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    push_cast
    ring
  rw [hcast, ← hrpow0, ← hrpowq] at hpoint
  dsimp [perturbedResidualWeight]
  convert hpoint using 1
  ring_nf

theorem memLp_two_perturbedResidualGaussian (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    MemLp (perturbedResidualGaussian p : (Fin (N + 1 + 1) → ℝ) → ℝ) 2
      (_root_.gaussianPi (N + 1 + 1)) := by
  have hcoord := measurePreserving_perturbedResidualCoordinateMap N
  have hmeas := measurable_perturbedResidualGaussian p (N := N)
  have hsq : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (perturbedResidualGaussian p x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (hmeas.pow_const 2).aestronglyMeasurable
  have hqmeas : AEStronglyMeasurable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2)
      (perturbedResidualLaw N) :=
    ((hmeas.pow_const 2).comp hcoord.measurable).aestronglyMeasurable
  have hle := perturbedResidualGaussian_sq_le_weight_ae p hN
  have hle' : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      ‖(perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2‖ ≤
        perturbedResidualWeight p N z := by
    filter_upwards [hle] with z hz
    have hnonneg :
        0 ≤ (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2 :=
      sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hz
  have hcomp_int : Integrable
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        (perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2)
      (perturbedResidualLaw N) :=
    (integrable_perturbedResidualWeight p hN).mono' hqmeas hle'
  have hgauss_int : Integrable
      (fun x : Fin (N + 1 + 1) → ℝ => (perturbedResidualGaussian p x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) := by
    apply (hcoord.integrable_comp hsq).mp
    simpa [Function.comp_def] using hcomp_int
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hgauss_int

theorem norm_sq_perturbedResidualGaussian_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ‖(memLp_two_perturbedResidualGaussian p hN).toLp
        (perturbedResidualGaussian p)‖ ^ 2 ≤
      perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 := by
  let hg := memLp_two_perturbedResidualGaussian p hN
  have hnorm : ‖hg.toLp (perturbedResidualGaussian p)‖ ^ 2 =
      ∫ x : Fin (N + 1 + 1) → ℝ, (perturbedResidualGaussian p x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) := by
    have hnorm0 : ‖hg.toLp (perturbedResidualGaussian p)‖ =
        lpNorm (perturbedResidualGaussian p) 2 (_root_.gaussianPi (N + 1 + 1)) := by
      calc
        ‖hg.toLp (perturbedResidualGaussian p)‖ =
            (eLpNorm (perturbedResidualGaussian p) 2
              (_root_.gaussianPi (N + 1 + 1))).toReal := Lp.norm_toLp _ _
        _ = lpNorm (perturbedResidualGaussian p) 2
              (_root_.gaussianPi (N + 1 + 1)) :=
          toReal_eLpNorm (p := (2 : ℝ≥0∞))
    rw [hnorm0, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    have hnonneg : 0 ≤ ∫ x : Fin (N + 1 + 1) → ℝ,
        ‖perturbedResidualGaussian p x‖ ^ (2 : ℝ)
          ∂(_root_.gaussianPi (N + 1 + 1)) := by positivity
    have hpow :
        ((∫ x : Fin (N + 1 + 1) → ℝ,
          ‖perturbedResidualGaussian p x‖ ^ (2 : ℝ)
            ∂(_root_.gaussianPi (N + 1 + 1))) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
          ∫ x : Fin (N + 1 + 1) → ℝ,
            ‖perturbedResidualGaussian p x‖ ^ (2 : ℝ)
              ∂(_root_.gaussianPi (N + 1 + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
      norm_num
    rw [hpow]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  rw [hnorm]
  exact integral_gaussian_perturbedResidual_le p hN

/-- The rotated Hermite coefficients of `perturbedResidualGaussian` have squared sum at most
`k! · perturbedResidualConst p / (N+2)²`. -/
theorem sum_sq_rotated_perturbedResidualGaussian_le (p : Polynomial ℝ) {N k : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) :
    ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          perturbedResidualGaussian p x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
      (Nat.factorial k : ℝ) * perturbedResidualConst p / ((N : ℝ) + 2) ^ 2 := by
  let hg := memLp_two_perturbedResidualGaussian p hN
  have hB := sum_sq_rotated_hermite_coeff_le (k := k) hQ
    (perturbedResidualGaussian p) hg
  calc
    ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          perturbedResidualGaussian p x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
        (Nat.factorial k : ℝ) * ‖hg.toLp (perturbedResidualGaussian p)‖ ^ 2 := hB
    _ ≤ (Nat.factorial k : ℝ) *
        (perturbedResidualConst p / ((N : ℝ) + 2) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (norm_sq_perturbedResidualGaussian_le p hN) (by positivity)
    _ = (Nat.factorial k : ℝ) * perturbedResidualConst p /
        ((N : ℝ) + 2) ^ 2 := by ring

/-! ## The full-denominator `T'_res` -/

/-- The full residual of `T'_res`: `p(W / √((W² + V² + |R|²)/(N+2))) - p(W / √(|R|²/(N+2)))`.
Compared with `perturbedResidualGaussian` (the second bracket), the first denominator also
contains `W²`; the two are kept as separate functions so that the paper's two brackets stay
distinct. -/
def fullPerturbedResidualGaussian (p : Polynomial ℝ) {N : ℕ}
    (x : Fin (N + 1 + 1) → ℝ) : ℝ :=
  p.eval (x (Fin.last (N + 1)) /
      Real.sqrt ((x (Fin.last (N + 1)) ^ 2 +
        x (Fin.castSucc (Fin.last N)) ^ 2 +
        gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
          ((N : ℝ) + 2))) -
    p.eval (x (Fin.last (N + 1)) /
      Real.sqrt (gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
        ((N : ℝ) + 2)))

lemma measurable_fullPerturbedResidualGaussian (p : Polynomial ℝ) {N : ℕ} :
    Measurable (fullPerturbedResidualGaussian p :
      (Fin (N + 1 + 1) → ℝ) → ℝ) := by
  unfold fullPerturbedResidualGaussian
  have hcoordW : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.last (N + 1))) := measurable_pi_apply _
  have hcoordV : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.castSucc (Fin.last N))) := measurable_pi_apply _
  have hcoordR : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) := by
    exact Measurable.of_eval (fun i => measurable_pi_apply _)
  have hrad : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) :=
    (measurable_gammaNorm N).comp hcoordR
  have hp : Measurable (fun t : ℝ => p.eval t) := p.continuous.measurable
  have hfirst : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.last (N + 1)) /
        Real.sqrt ((x (Fin.last (N + 1)) ^ 2 +
          x (Fin.castSucc (Fin.last N)) ^ 2 +
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
            ((N : ℝ) + 2))) := by
    have hsum := (hcoordW.pow_const 2).add (hcoordV.pow_const 2)
    have hsum' := hsum.add (hrad.pow_const 2)
    have hden : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
        (x (Fin.last (N + 1)) ^ 2 +
          x (Fin.castSucc (Fin.last N)) ^ 2 +
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
            ((N : ℝ) + 2)) :=
      hsum'.div (measurable_const : Measurable
        (fun _ : Fin (N + 1 + 1) → ℝ => ((N : ℝ) + 2)))
    exact hcoordW.div hden.sqrt
  have hsecond : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.last (N + 1)) /
        Real.sqrt (gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
          ((N : ℝ) + 2))) := by
    have hden : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
        gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
          ((N : ℝ) + 2)) :=
      (hrad.pow_const 2).div (measurable_const : Measurable
        (fun _ : Fin (N + 1 + 1) → ℝ => ((N : ℝ) + 2)))
    exact hcoordW.div hden.sqrt
  exact (hp.comp hfirst).sub (hp.comp hsecond)

lemma fullPerturbedResidualGaussian_comp_coordinate (p : Polynomial ℝ) {N : ℕ}
    (z : ℝ × (ℝ × (Fin N → ℝ))) :
    fullPerturbedResidualGaussian p (perturbedResidualCoordinateMap N z) =
      p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
          ((N : ℝ) + 2))) -
        p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2))) := by
  simp [fullPerturbedResidualGaussian, perturbedResidualCoordinateMap,
    Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases]

theorem integral_gaussian_fullPerturbedResidual_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ∫ x : Fin (N + 1 + 1) → ℝ,
        (fullPerturbedResidualGaussian p x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) ≤
      (2 * residualConst p + 2 * perturbedResidualConst p) /
        ((N : ℝ) + 2) ^ 2 := by
  have hcoord := measurePreserving_perturbedResidualCoordinateMap N
  have hmeas := measurable_fullPerturbedResidualGaussian p (N := N)
  have hsq : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (fullPerturbedResidualGaussian p x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (hmeas.pow_const 2).aestronglyMeasurable
  have hsq_map : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (fullPerturbedResidualGaussian p x) ^ 2)
      (Measure.map (perturbedResidualCoordinateMap N) (perturbedResidualLaw N)) := by
    rw [hcoord.map_eq]
    exact hsq
  have hchange :
      (∫ x : Fin (N + 1 + 1) → ℝ,
          (fullPerturbedResidualGaussian p x) ^ 2
          ∂(_root_.gaussianPi (N + 1 + 1))) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (fullPerturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2
            ∂(perturbedResidualLaw N) := by
    calc
      (∫ x : Fin (N + 1 + 1) → ℝ,
          (fullPerturbedResidualGaussian p x) ^ 2
          ∂(_root_.gaussianPi (N + 1 + 1))) =
          ∫ x : Fin (N + 1 + 1) → ℝ,
            (fullPerturbedResidualGaussian p x) ^ 2
            ∂(Measure.map (perturbedResidualCoordinateMap N)
              (perturbedResidualLaw N)) := by
        rw [hcoord.map_eq]
      _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (fullPerturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2
            ∂(perturbedResidualLaw N) := by
        exact integral_map hcoord.measurable.aemeasurable hsq_map
  calc
    (∫ x : Fin (N + 1 + 1) → ℝ,
        (fullPerturbedResidualGaussian p x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1))) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (fullPerturbedResidualGaussian p (perturbedResidualCoordinateMap N z)) ^ 2
            ∂(perturbedResidualLaw N) := hchange
    _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 +
              gammaNorm z.2.2 ^ 2) / ((N : ℝ) + 2))) -
            p.eval (z.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 /
              ((N : ℝ) + 2)))) ^ 2
          ∂(perturbedResidualLaw N) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [fullPerturbedResidualGaussian_comp_coordinate]
    _ ≤ (2 * residualConst p + 2 * perturbedResidualConst p) /
        ((N : ℝ) + 2) ^ 2 :=
      integral_full_perturbed_residual_le p hN

theorem memLp_two_fullPerturbedResidualGaussian (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    MemLp (fullPerturbedResidualGaussian p : (Fin (N + 1 + 1) → ℝ) → ℝ) 2
      (_root_.gaussianPi (N + 1 + 1)) := by
  have hcoord := measurePreserving_perturbedResidualCoordinateMap N
  have hmeas := measurable_fullPerturbedResidualGaussian p (N := N)
  have hsq : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (fullPerturbedResidualGaussian p x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (hmeas.pow_const 2).aestronglyMeasurable
  let a : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    p.eval (z.1 / Real.sqrt ((z.1 ^ 2 + z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
      ((N : ℝ) + 2))) -
      p.eval (z.1 / Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
        ((N : ℝ) + 2)))
  let b : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    perturbedResidualGaussian p (perturbedResidualCoordinateMap N z)
  let c : (ℝ × (ℝ × (Fin N → ℝ))) → ℝ := fun z =>
    fullPerturbedResidualGaussian p (perturbedResidualCoordinateMap N z)
  have ha_int : Integrable (fun z => a z ^ 2) (perturbedResidualLaw N) := by
    simpa [a] using (integrable_perturbed_first_residual p hN)
  have hb_meas : Measurable b := by
    dsimp [b]
    exact (measurable_perturbedResidualGaussian p).comp hcoord.measurable
  have hb_le : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      b z ^ 2 ≤ perturbedResidualWeight p N z := by
    simpa [b] using (perturbedResidualGaussian_sq_le_weight_ae p hN)
  have hb_norm : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      ‖b z ^ 2‖ ≤ perturbedResidualWeight p N z := by
    filter_upwards [hb_le] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  have hb_int : Integrable (fun z => b z ^ 2) (perturbedResidualLaw N) :=
    (integrable_perturbedResidualWeight p hN).mono'
      (hb_meas.pow_const 2).aestronglyMeasurable hb_norm
  have hsum_int := (ha_int.const_mul (2 : ℝ)).add (hb_int.const_mul (2 : ℝ))
  have hsplit : ∀ z : ℝ × (ℝ × (Fin N → ℝ)), c z = a z + b z := by
    intro z
    dsimp [a, b, c]
    rw [fullPerturbedResidualGaussian_comp_coordinate,
      perturbedResidualGaussian_comp_coordinate]
    ring
  have hfull_le : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      c z ^ 2 ≤ 2 * a z ^ 2 + 2 * b z ^ 2 := by
    filter_upwards [] with z
    rw [hsplit z]
    nlinarith [sq_nonneg (a z - b z)]
  have hfull_norm : ∀ᵐ z : ℝ × (ℝ × (Fin N → ℝ)) ∂(perturbedResidualLaw N),
      ‖c z ^ 2‖ ≤ 2 * a z ^ 2 + 2 * b z ^ 2 := by
    filter_upwards [hfull_le] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  have hfull_meas : Measurable c := by
    dsimp [c]
    exact hmeas.comp hcoord.measurable
  have hcomp_int : Integrable (fun z => c z ^ 2) (perturbedResidualLaw N) :=
    hsum_int.mono' (hfull_meas.pow_const 2).aestronglyMeasurable hfull_norm
  have hgauss_int : Integrable
      (fun x : Fin (N + 1 + 1) → ℝ => (fullPerturbedResidualGaussian p x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) := by
    apply (hcoord.integrable_comp hsq).mp
    simpa [c, Function.comp_def] using hcomp_int
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hgauss_int

theorem norm_sq_fullPerturbedResidualGaussian_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) :
    ‖(memLp_two_fullPerturbedResidualGaussian p hN).toLp
        (fullPerturbedResidualGaussian p)‖ ^ 2 ≤
      (2 * residualConst p + 2 * perturbedResidualConst p) /
        ((N : ℝ) + 2) ^ 2 := by
  let hg := memLp_two_fullPerturbedResidualGaussian p hN
  have hnorm : ‖hg.toLp (fullPerturbedResidualGaussian p)‖ ^ 2 =
      ∫ x : Fin (N + 1 + 1) → ℝ,
        (fullPerturbedResidualGaussian p x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) := by
    have hnorm0 : ‖hg.toLp (fullPerturbedResidualGaussian p)‖ =
        lpNorm (fullPerturbedResidualGaussian p) 2
          (_root_.gaussianPi (N + 1 + 1)) := by
      calc
        ‖hg.toLp (fullPerturbedResidualGaussian p)‖ =
            (eLpNorm (fullPerturbedResidualGaussian p) 2
              (_root_.gaussianPi (N + 1 + 1))).toReal := Lp.norm_toLp _ _
        _ = lpNorm (fullPerturbedResidualGaussian p) 2
              (_root_.gaussianPi (N + 1 + 1)) :=
          toReal_eLpNorm (p := (2 : ℝ≥0∞))
    rw [hnorm0, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    have hnonneg : 0 ≤ ∫ x : Fin (N + 1 + 1) → ℝ,
        ‖fullPerturbedResidualGaussian p x‖ ^ (2 : ℝ)
          ∂(_root_.gaussianPi (N + 1 + 1)) := by positivity
    have hpow :
        ((∫ x : Fin (N + 1 + 1) → ℝ,
          ‖fullPerturbedResidualGaussian p x‖ ^ (2 : ℝ)
            ∂(_root_.gaussianPi (N + 1 + 1))) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
          ∫ x : Fin (N + 1 + 1) → ℝ,
            ‖fullPerturbedResidualGaussian p x‖ ^ (2 : ℝ)
              ∂(_root_.gaussianPi (N + 1 + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
      norm_num
    rw [hpow]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  rw [hnorm]
  exact integral_gaussian_fullPerturbedResidual_le p hN

/-- The rotated Hermite coefficients of `fullPerturbedResidualGaussian` have squared sum at most
`k! (2 residualConst p + 2 perturbedResidualConst p) / (N+2)²`. -/
theorem sum_sq_rotated_fullPerturbedResidualGaussian_le
    (p : Polynomial ℝ) {N k : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) :
    ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
      (Nat.factorial k : ℝ) *
        (2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2 := by
  let hg := memLp_two_fullPerturbedResidualGaussian p hN
  have hB := sum_sq_rotated_hermite_coeff_le (k := k) hQ
    (fullPerturbedResidualGaussian p) hg
  calc
    ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
        (Nat.factorial k : ℝ) *
          ‖hg.toLp (fullPerturbedResidualGaussian p)‖ ^ 2 := hB
    _ ≤ (Nat.factorial k : ℝ) *
        ((2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (norm_sq_fullPerturbedResidualGaussian_le p hN) (by positivity)
    _ = (Nat.factorial k : ℝ) *
        (2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2 := by ring

/-! ## The product-coordinate Gaussian transport for `T_res`

The first residual has no `V` perturbation in its denominator, but its tensor realization still
contains the independent spectator `Γ₂`.  The coordinates are ordered `(Γ₃, Γ₁, Γ₂)`; the scalar
function ignores the last coordinate, and the full coordinate map is Gaussian. -/

/-- The product law of a standard Gaussian (the ignored normal coordinate) and `residualLaw N`. -/
def radialResidualLaw (N : ℕ) :
    Measure (ℝ × (ℝ × (Fin N → ℝ))) :=
  (gaussianReal 0 1).prod (residualLaw N)

instance (N : ℕ) : IsProbabilityMeasure (radialResidualLaw N) := by
  rw [radialResidualLaw, residualLaw]
  infer_instance

/-- The coordinate map `ℝ × (ℝ × ℝ^N) → ℝ^{N+2}` sending `(v, (a, z))` to the vector with block
`z` first, `a` in position `N` and `v` in the last position; it carries `radialResidualLaw N` to
the standard Gaussian. -/
def radialResidualCoordinateMap (N : ℕ) :
    ℝ × (ℝ × (Fin N → ℝ)) → (Fin (N + 1 + 1) → ℝ) :=
  fun z =>
    (Gaussian.splitLast (N + 1)).symm
      ((Gaussian.splitLast N).symm (z.2.2, z.2.1), z.1)

/-- The residual of `T_res` as a function on `ℝ^{N+2}`, with `a = x_N` and `Γ` the first `N`
coordinates: `p(a / √(|Γ|²/(N+2))) - p(√(1-θ²) a / √((a² + |Γ|²)/(N+2)))`.  It ignores the last
coordinate. -/
def radialResidualGaussian (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (x : Fin (N + 1 + 1) → ℝ) : ℝ :=
  p.eval (x (Fin.castSucc (Fin.last N)) /
      Real.sqrt (gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
        ((N : ℝ) + 2))) -
    p.eval (Real.sqrt (1 - θ ^ 2) * x (Fin.castSucc (Fin.last N)) /
      Real.sqrt ((x (Fin.castSucc (Fin.last N)) ^ 2 +
        gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
          ((N : ℝ) + 2)))

theorem measurePreserving_radialResidualCoordinateMap (N : ℕ) :
    MeasurePreserving (radialResidualCoordinateMap N) (radialResidualLaw N)
      (_root_.gaussianPi (N + 1 + 1)) := by
  let μV : Measure ℝ := gaussianReal 0 1
  let μA : Measure ℝ := gaussianReal 0 1
  let μR : Measure (Fin N → ℝ) := _root_.gaussianPi N
  have hsplitN :
      MeasurePreserving (Gaussian.splitLast N).symm (μR.prod μA)
        (_root_.gaussianPi (N + 1)) :=
    ⟨(Gaussian.splitLast N).symm.measurable, by
      simpa [μR, μA] using Gaussian.gaussianPi_map_splitLast_symm N⟩
  have hsplitOuter :
      MeasurePreserving (Gaussian.splitLast (N + 1)).symm
        ((_root_.gaussianPi (N + 1)).prod μV) (_root_.gaussianPi (N + 1 + 1)) :=
    ⟨(Gaussian.splitLast (N + 1)).symm.measurable, by
      simpa [μV] using Gaussian.gaussianPi_map_splitLast_symm (N + 1)⟩
  have hswapAV :
      MeasurePreserving Prod.swap (μA.prod μR) (μR.prod μA) :=
    Measure.measurePreserving_swap
  have hfirst :
      MeasurePreserving (Prod.map (id : ℝ → ℝ) Prod.swap)
        (μV.prod (μA.prod μR)) (μV.prod (μR.prod μA)) :=
    (MeasurePreserving.id μV).prod hswapAV
  have houterSwap :
      MeasurePreserving Prod.swap (μV.prod (μR.prod μA)) ((μR.prod μA).prod μV) :=
    Measure.measurePreserving_swap
  have hreorder :
      MeasurePreserving (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          ((z.2.2, z.2.1), z.1))
        (μV.prod (μA.prod μR)) ((μR.prod μA).prod μV) := by
    convert houterSwap.comp hfirst using 1
    simp [Function.comp_def, Prod.map, Prod.swap]
  have hinner :
      MeasurePreserving (Prod.map (Gaussian.splitLast N).symm (id : ℝ → ℝ))
        ((μR.prod μA).prod μV)
        ((_root_.gaussianPi (N + 1)).prod μV) :=
    hsplitN.prod (MeasurePreserving.id μV)
  have hcoord :
      MeasurePreserving (radialResidualCoordinateMap N)
        (μV.prod (μA.prod μR)) (_root_.gaussianPi (N + 1 + 1)) := by
    have h := hsplitOuter.comp (hinner.comp hreorder)
    change MeasurePreserving
      (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
        (Gaussian.splitLast (N + 1)).symm
          ((Gaussian.splitLast N).symm (z.2.2, z.2.1), z.1))
      (μV.prod (μA.prod μR)) (_root_.gaussianPi (N + 1 + 1))
    exact h
  simpa [radialResidualLaw, residualLaw, μV, μA, μR] using hcoord

lemma measurable_radialResidualGaussian (p : Polynomial ℝ) {N : ℕ} (θ : ℝ) :
    Measurable (radialResidualGaussian p θ : (Fin (N + 1 + 1) → ℝ) → ℝ) := by
  unfold radialResidualGaussian
  have ha : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.castSucc (Fin.last N))) := measurable_pi_apply _
  have hR : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) := by
    exact Measurable.of_eval (fun i => measurable_pi_apply _)
  have hrad : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i)))) :=
    (measurable_gammaNorm N).comp hR
  have hp : Measurable (fun t : ℝ => p.eval t) := p.continuous.measurable
  have hrad2 := hrad.pow_const 2
  have hden0 : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
        ((N : ℝ) + 2)) :=
    hrad2.div (measurable_const : Measurable
      (fun _ : Fin (N + 1 + 1) → ℝ => ((N : ℝ) + 2)))
  have hden1 : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      (x (Fin.castSucc (Fin.last N)) ^ 2 +
        gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
          ((N : ℝ) + 2)) := by
    exact (ha.pow_const 2).add hrad2 |>.div
      (measurable_const : Measurable
        (fun _ : Fin (N + 1 + 1) → ℝ => ((N : ℝ) + 2)))
  have harg0 : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      x (Fin.castSucc (Fin.last N)) /
        Real.sqrt (gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2 /
          ((N : ℝ) + 2))) := ha.div hden0.sqrt
  have harg1 : Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      Real.sqrt (1 - θ ^ 2) * x (Fin.castSucc (Fin.last N)) /
        Real.sqrt ((x (Fin.castSucc (Fin.last N)) ^ 2 +
          gammaNorm (fun i : Fin N => x (Fin.castSucc (Fin.castSucc i))) ^ 2) /
            ((N : ℝ) + 2))) := by
    exact (measurable_const.mul ha).div hden1.sqrt
  exact (hp.comp harg0).sub (hp.comp harg1)

lemma radialResidualGaussian_comp_coordinate (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (z : ℝ × (ℝ × (Fin N → ℝ))) :
    radialResidualGaussian p θ (radialResidualCoordinateMap N z) =
      p.eval (z.2.1 / Real.sqrt (gammaNorm z.2.2 ^ 2 / ((N : ℝ) + 2))) -
        p.eval (Real.sqrt (1 - θ ^ 2) * z.2.1 /
          Real.sqrt ((z.2.1 ^ 2 + gammaNorm z.2.2 ^ 2) /
            ((N : ℝ) + 2))) := by
  simp [radialResidualGaussian, radialResidualCoordinateMap,
    Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases]

/-- The scalar form of the `T_res` residual on `ℝ × ℝ^N`:
`p(√(1-θ²) a / √((a² + |Γ|²)/(N+2))) - p(radialArg (a, Γ))`. -/
def radialResidualScalar (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (z : ℝ × (Fin N → ℝ)) : ℝ :=
  p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
      Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
    p.eval (radialArg z)

lemma measurable_radialResidualScalar (p : Polynomial ℝ) {N : ℕ} (θ : ℝ) :
    Measurable (radialResidualScalar p θ : (ℝ × (Fin N → ℝ)) → ℝ) := by
  unfold radialResidualScalar radialArg
  have ha : Measurable (fun z : ℝ × (Fin N → ℝ) => z.1) := measurable_fst
  have hrad : Measurable (fun z : ℝ × (Fin N → ℝ) => gammaNorm z.2) :=
    (measurable_gammaNorm N).comp measurable_snd
  have hrad2 := hrad.pow_const 2
  have hden : Measurable (fun z : ℝ × (Fin N → ℝ) =>
      (z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2)) :=
    (ha.pow_const 2).add hrad2 |>.div
      (measurable_const : Measurable
        (fun _ : ℝ × (Fin N → ℝ) => ((N : ℝ) + 2)))
  have harg : Measurable (fun z : ℝ × (Fin N → ℝ) =>
      Real.sqrt (1 - θ ^ 2) * z.1 / Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) /
        ((N : ℝ) + 2))) := (measurable_const.mul ha).div hden.sqrt
  have hradarg : Measurable (fun z : ℝ × (Fin N → ℝ) =>
      z.1 / Real.sqrt (gammaNorm z.2 ^ 2 / ((N : ℝ) + 2))) := by
    have hden0 : Measurable (fun z : ℝ × (Fin N → ℝ) =>
        gammaNorm z.2 ^ 2 / ((N : ℝ) + 2)) :=
      hrad2.div (measurable_const : Measurable
        (fun _ : ℝ × (Fin N → ℝ) => ((N : ℝ) + 2)))
    exact ha.div hden0.sqrt
  have hp : Measurable (fun t : ℝ => p.eval t) := p.continuous.measurable
  exact (hp.comp harg).sub (hp.comp hradarg)

lemma radialResidualGaussian_sq_comp_coordinate (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (z : ℝ × (ℝ × (Fin N → ℝ))) :
    (radialResidualGaussian p θ (radialResidualCoordinateMap N z)) ^ 2 =
      (radialResidualScalar p θ z.2) ^ 2 := by
  rw [radialResidualGaussian_comp_coordinate]
  simp only [radialResidualScalar, radialArg]
  ring

lemma integrable_sq_radialResidualScalar (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (hθ : θ ^ 2 ≤ 1) :
    Integrable (fun z : ℝ × (Fin N → ℝ) => (radialResidualScalar p θ z) ^ 2)
      (residualLaw N) := by
  have hNpos : 0 < N := by omega
  have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by
    push_cast
    ring
  have hle : ∀ᵐ z ∂(residualLaw N),
      (radialResidualScalar p θ z) ^ 2 ≤
        (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
          (1 + radialArg z ^ (2 * (p.natDegree + 3))) := by
    filter_upwards [ae_snd_ne_zero N hNpos] with z hz
    have hr : 0 < gammaNorm z.2 := gammaNorm_pos hz
    have h1 := sq_eval_radial_argument_sub_le p (n := N + 2) (by omega)
      (a := z.1) (r := gammaNorm z.2) hr hθ
    rw [hcast, residualExp] at h1
    have hAeq : radialArg z = z.1 /
        Real.sqrt (gammaNorm z.2 ^ 2 / ((N : ℝ) + 2)) := rfl
    rw [← hAeq] at h1
    have h2 := one_add_abs_pow_le (radialArg z) (p.natDegree + 3)
    calc
      (radialResidualScalar p θ z) ^ 2 =
          (p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
            Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
            p.eval (radialArg z)) ^ 2 := by rfl
      _ ≤ 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          (1 + |radialArg z|) ^ (2 * (p.natDegree + 3)) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := h1
      _ ≤ (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
          (1 + radialArg z ^ (2 * (p.natDegree + 3))) := by
        have hcoef : 0 ≤ 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 := by
          positivity
        have hscale : 0 ≤ θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2 := by
          positivity
        calc
          2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
              (1 + |radialArg z|) ^ (2 * (p.natDegree + 3)) *
              (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) =
            (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
              (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
              (1 + |radialArg z|) ^ (2 * (p.natDegree + 3)) := by ring
          _ ≤ (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
              (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
              (2 ^ (2 * (p.natDegree + 3)) *
                (1 + radialArg z ^ (2 * (p.natDegree + 3)))) := by
            exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hcoef hscale)
          _ = (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
              2 ^ (2 * (p.natDegree + 3)) *
              (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
              (1 + radialArg z ^ (2 * (p.natDegree + 3))) := by ring
  have hpow : Integrable
      (fun z : ℝ × (Fin N → ℝ) => radialArg z ^ (2 * (p.natDegree + 3)))
      (residualLaw N) :=
    integrable_radialArg_pow (by omega)
  have hdom : Integrable (fun z : ℝ × (Fin N → ℝ) =>
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        2 ^ (2 * (p.natDegree + 3)) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + radialArg z ^ (2 * (p.natDegree + 3)))) (residualLaw N) :=
    (((integrable_const (1 : ℝ)).add hpow)).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × (Fin N → ℝ) => (radialResidualScalar p θ z) ^ 2)
      (residualLaw N) :=
    (measurable_radialResidualScalar p θ).pow_const 2 |>.aestronglyMeasurable
  have hle' : ∀ᵐ z ∂(residualLaw N),
      ‖(radialResidualScalar p θ z) ^ 2‖ ≤
        (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          2 ^ (2 * (p.natDegree + 3)) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
          (1 + radialArg z ^ (2 * (p.natDegree + 3))) := by
    filter_upwards [hle] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  exact hdom.mono' hmeas hle'

theorem integral_gaussian_radialResidual_eq (p : Polynomial ℝ) {N : ℕ} (θ : ℝ) :
    ∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) =
      ∫ z : ℝ × (Fin N → ℝ), (radialResidualScalar p θ z) ^ 2
        ∂(residualLaw N) := by
  have hcoord := measurePreserving_radialResidualCoordinateMap N
  have hmeas := measurable_radialResidualGaussian p (N := N) θ
  have hsq : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (radialResidualGaussian p θ x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (hmeas.pow_const 2).aestronglyMeasurable
  have hsq_map : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (radialResidualGaussian p θ x) ^ 2)
      (Measure.map (radialResidualCoordinateMap N) (radialResidualLaw N)) := by
    rw [hcoord.map_eq]
    exact hsq
  have hchange :
      ∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
          ∂(_root_.gaussianPi (N + 1 + 1)) =
        ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (radialResidualGaussian p θ (radialResidualCoordinateMap N z)) ^ 2
            ∂(radialResidualLaw N) := by
    calc
      (∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
          ∂(_root_.gaussianPi (N + 1 + 1))) =
          ∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
            ∂(Measure.map (radialResidualCoordinateMap N) (radialResidualLaw N)) := by
        rw [hcoord.map_eq]
      _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (radialResidualGaussian p θ (radialResidualCoordinateMap N z)) ^ 2
            ∂(radialResidualLaw N) := by
        exact integral_map hcoord.measurable.aemeasurable hsq_map
  have hsnd : MeasurePreserving
      (Prod.snd : ℝ × (ℝ × (Fin N → ℝ)) → (ℝ × (Fin N → ℝ)))
      (radialResidualLaw N) (residualLaw N) := by
    simpa [radialResidualLaw] using
      (MeasureTheory.measurePreserving_snd
        (μ := gaussianReal 0 1) (ν := residualLaw N))
  have hscalar_meas : AEStronglyMeasurable
      (fun z : ℝ × (Fin N → ℝ) => (radialResidualScalar p θ z) ^ 2)
      (Measure.map
        (Prod.snd : ℝ × (ℝ × (Fin N → ℝ)) → (ℝ × (Fin N → ℝ)))
        (radialResidualLaw N)) := by
    rw [hsnd.map_eq]
    exact (measurable_radialResidualScalar p θ).pow_const 2 |>.aestronglyMeasurable
  have hdown :
      ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (radialResidualScalar p θ z.2) ^ 2 ∂(radialResidualLaw N) =
        ∫ z : ℝ × (Fin N → ℝ), (radialResidualScalar p θ z) ^ 2
          ∂(residualLaw N) := by
    calc
      (∫ z : ℝ × (ℝ × (Fin N → ℝ)),
          (radialResidualScalar p θ z.2) ^ 2 ∂(radialResidualLaw N)) =
          ∫ z : ℝ × (Fin N → ℝ), (radialResidualScalar p θ z) ^ 2
            ∂(Measure.map
              (Prod.snd : ℝ × (ℝ × (Fin N → ℝ)) → (ℝ × (Fin N → ℝ)))
              (radialResidualLaw N)) := by
        symm
        exact integral_map hsnd.measurable.aemeasurable hscalar_meas
      _ = ∫ z : ℝ × (Fin N → ℝ), (radialResidualScalar p θ z) ^ 2
          ∂(residualLaw N) := by rw [hsnd.map_eq]
  calc
    ∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) =
      ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (radialResidualGaussian p θ (radialResidualCoordinateMap N z)) ^ 2
          ∂(radialResidualLaw N) := hchange
    _ = ∫ z : ℝ × (ℝ × (Fin N → ℝ)),
        (radialResidualScalar p θ z.2) ^ 2 ∂(radialResidualLaw N) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [radialResidualGaussian_sq_comp_coordinate]
    _ = ∫ z : ℝ × (Fin N → ℝ), (radialResidualScalar p θ z) ^ 2
        ∂(residualLaw N) := hdown

theorem integral_gaussian_radialResidual_le (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (hθ : θ ^ 2 ≤ 1) :
    ∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) ≤
      residualConst p * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  rw [integral_gaussian_radialResidual_eq p θ]
  simpa [radialResidualScalar] using
    (integral_sq_eval_radial_argument_sub_le p hN hθ)

theorem memLp_two_radialResidualGaussian (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (hθ : θ ^ 2 ≤ 1) :
    MemLp (radialResidualGaussian p θ : (Fin (N + 1 + 1) → ℝ) → ℝ) 2
      (_root_.gaussianPi (N + 1 + 1)) := by
  have hcoord := measurePreserving_radialResidualCoordinateMap N
  have hmeas := measurable_radialResidualGaussian p (N := N) θ
  have hsq : AEStronglyMeasurable
      (fun x : Fin (N + 1 + 1) → ℝ => (radialResidualGaussian p θ x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) :=
    (hmeas.pow_const 2).aestronglyMeasurable
  have hscalar := integrable_sq_radialResidualScalar p θ hN hθ
  have hsnd : MeasurePreserving
      (Prod.snd : ℝ × (ℝ × (Fin N → ℝ)) → (ℝ × (Fin N → ℝ)))
      (radialResidualLaw N) (residualLaw N) := by
    simpa [radialResidualLaw] using
      (MeasureTheory.measurePreserving_snd
        (μ := gaussianReal 0 1) (ν := residualLaw N))
  have hscalar_map : Integrable (fun z : ℝ × (Fin N → ℝ) =>
      (radialResidualScalar p θ z) ^ 2)
      (Measure.map
        (Prod.snd : ℝ × (ℝ × (Fin N → ℝ)) → (ℝ × (Fin N → ℝ)))
        (radialResidualLaw N)) := by
    rw [hsnd.map_eq]
    exact hscalar
  have haug : Integrable (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
      (radialResidualGaussian p θ (radialResidualCoordinateMap N z)) ^ 2)
      (radialResidualLaw N) := by
    have hcomp := hscalar_map.comp_measurable measurable_snd
    have heq :
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (radialResidualGaussian p θ (radialResidualCoordinateMap N z)) ^ 2) =
        (fun z : ℝ × (ℝ × (Fin N → ℝ)) =>
          (radialResidualScalar p θ z.2) ^ 2) := by
      funext z
      exact radialResidualGaussian_sq_comp_coordinate p θ z
    rw [heq]
    simpa [Function.comp_def] using hcomp
  have hfull : Integrable
      (fun x : Fin (N + 1 + 1) → ℝ => (radialResidualGaussian p θ x) ^ 2)
      (_root_.gaussianPi (N + 1 + 1)) := by
    apply (hcoord.integrable_comp hsq).mp
    simpa [Function.comp_def] using haug
  exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hfull

theorem norm_sq_radialResidualGaussian_le (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (hθ : θ ^ 2 ≤ 1) :
    ‖(memLp_two_radialResidualGaussian p θ hN hθ).toLp
        (radialResidualGaussian p θ)‖ ^ 2 ≤
      residualConst p * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  let hg := memLp_two_radialResidualGaussian p θ hN hθ
  have hnorm : ‖hg.toLp (radialResidualGaussian p θ)‖ ^ 2 =
      ∫ x : Fin (N + 1 + 1) → ℝ, (radialResidualGaussian p θ x) ^ 2
        ∂(_root_.gaussianPi (N + 1 + 1)) := by
    have hnorm0 : ‖hg.toLp (radialResidualGaussian p θ)‖ =
        lpNorm (radialResidualGaussian p θ) 2
          (_root_.gaussianPi (N + 1 + 1)) := by
      calc
        ‖hg.toLp (radialResidualGaussian p θ)‖ =
            (eLpNorm (radialResidualGaussian p θ) 2
              (_root_.gaussianPi (N + 1 + 1))).toReal := Lp.norm_toLp _ _
        _ = lpNorm (radialResidualGaussian p θ) 2
              (_root_.gaussianPi (N + 1 + 1)) :=
          toReal_eLpNorm (p := (2 : ℝ≥0∞))
    rw [hnorm0, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    have hnonneg : 0 ≤ ∫ x : Fin (N + 1 + 1) → ℝ,
        ‖radialResidualGaussian p θ x‖ ^ (2 : ℝ)
          ∂(_root_.gaussianPi (N + 1 + 1)) := by positivity
    have hpow :
        ((∫ x : Fin (N + 1 + 1) → ℝ,
          ‖radialResidualGaussian p θ x‖ ^ (2 : ℝ)
            ∂(_root_.gaussianPi (N + 1 + 1))) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) =
          ∫ x : Fin (N + 1 + 1) → ℝ,
            ‖radialResidualGaussian p θ x‖ ^ (2 : ℝ)
              ∂(_root_.gaussianPi (N + 1 + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
      norm_num
    rw [hpow]
    apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  rw [hnorm]
  exact integral_gaussian_radialResidual_le p θ hN hθ

/-- `radialResidualGaussian` read in the frame `Q`, i.e. composed with `Qᵀ`. -/
def radialResidualGaussianInFrame (p : Polynomial ℝ) {N : ℕ} (θ : ℝ)
    (Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ)
    (x : Fin (N + 1 + 1) → ℝ) : ℝ :=
  radialResidualGaussian p θ (Q.transpose *ᵥ x)

/-- The rotated Hermite coefficients of the `T_res` residual in the frame `Q` have squared sum at
most `k! · residualConst p · (θ⁴ + 1/(N+2)²)`, for `θ² ≤ 1` and `N ≥ 4(deg p + 3) + 1`.  For the
rotated basis `Q` of the §6.3 frame these coefficients are the entries of `T_res`. -/
theorem sum_sq_rotated_radialResidualGaussian_le (p : Polynomial ℝ) {N k : ℕ}
    (θ : ℝ) (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (hθ : θ ^ 2 ≤ 1)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) :
    ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          radialResidualGaussianInFrame p θ Q x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
      (Nat.factorial k : ℝ) * residualConst p *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  let hg := memLp_two_radialResidualGaussian p θ hN hθ
  have hQT : IsCoIsometry Q.transpose := isCoIsometry_transpose_of_square hQ
  have hmp : MeasurePreserving
      (fun x : Fin (N + 1 + 1) → ℝ => Q.transpose *ᵥ x)
      (_root_.gaussianPi (N + 1 + 1)) (_root_.gaussianPi (N + 1 + 1)) :=
    measurePreserving_mulVec hQT
  have hgFrame : MemLp
      (radialResidualGaussianInFrame p θ Q : (Fin (N + 1 + 1) → ℝ) → ℝ) 2
      (_root_.gaussianPi (N + 1 + 1)) := by
    change MemLp
      (fun x : Fin (N + 1 + 1) → ℝ =>
        radialResidualGaussian p θ (Q.transpose *ᵥ x)) 2
      (_root_.gaussianPi (N + 1 + 1))
    simpa [Function.comp_def] using hg.comp_measurePreserving hmp
  have hnormFrame :
      ‖hgFrame.toLp (radialResidualGaussianInFrame p θ Q)‖ =
        ‖hg.toLp (radialResidualGaussian p θ)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      hg.aestronglyMeasurable hmp
    change
      (eLpNorm
          (fun x : Fin (N + 1 + 1) → ℝ =>
            radialResidualGaussian p θ (Q.transpose *ᵥ x))
          2 (_root_.gaussianPi (N + 1 + 1))).toReal =
        (eLpNorm (radialResidualGaussian p θ) 2
          (_root_.gaussianPi (N + 1 + 1))).toReal
    exact congrArg ENNReal.toReal hnorm
  have hB := sum_sq_rotated_hermite_coeff_le (k := k) hQ
    (radialResidualGaussianInFrame p θ Q) hgFrame
  calc
    ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          radialResidualGaussianInFrame p θ Q x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
        (Nat.factorial k : ℝ) *
          ‖hgFrame.toLp (radialResidualGaussianInFrame p θ Q)‖ ^ 2 := hB
    _ = (Nat.factorial k : ℝ) *
          ‖hg.toLp (radialResidualGaussian p θ)‖ ^ 2 := by
      rw [hnormFrame]
    _ ≤ (Nat.factorial k : ℝ) *
          (residualConst p * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (norm_sq_radialResidualGaussian_le p θ hN hθ) (by positivity)
    _ = (Nat.factorial k : ℝ) * residualConst p *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by ring

/-! ## Equation (20) for the radial residual coefficient -/

/-- For `I` avoiding the normal slot `Fin.last (N + 1)`, the hyperplane coefficient of the frame
residual equals the corresponding full-Gaussian coefficient: the residual ignores the normal
coordinate, as the paper's spectator `Γ₂` does, so restoring that coordinate changes nothing. -/
theorem integral_rotated_radialResidual_hyperplane_coefficient_eq_gaussian
    (p : Polynomial ℝ) {N k : ℕ} (θ : ℝ)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) (I : Fin k → Fin (N + 1 + 1))
    (hI : ∀ j, I j ≠ Fin.last (N + 1)) :
    ∫ x, radialResidualGaussianInFrame p θ Q x * hermiteTensorForm x
        (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
      ∂(gaussianHyperplane (Q *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ))) =
      ∫ y, radialResidualGaussian p θ y * hermiteTensorEntry y I
        ∂(_root_.gaussianPi (N + 1 + 1)) := by
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  have hQt : Q.transpose * Q = 1 := transpose_mul_self_of_isCoIsometry_square hQ
  have hg : Measurable
      (radialResidualGaussianInFrame p θ Q :
        (Fin (N + 1 + 1) → ℝ) → ℝ) := by
    change Measurable (fun x : Fin (N + 1 + 1) → ℝ =>
      radialResidualGaussian p θ (Q.transpose *ᵥ x))
    exact (measurable_radialResidualGaussian p θ).comp (measurable_mulVec Q.transpose)
  have hradial_update : ∀ y : Fin (N + 1 + 1) → ℝ,
      radialResidualGaussian p θ (Function.update y l 0) =
        radialResidualGaussian p θ y := by
    intro y
    simp [radialResidualGaussian, l, Function.update_of_ne]
  have hginv : ∀ x : Fin (N + 1 + 1) → ℝ,
      radialResidualGaussianInFrame p θ Q (Q *ᵥ Function.update x l 0) =
        radialResidualGaussianInFrame p θ Q (Q *ᵥ x) := by
    intro x
    change radialResidualGaussian p θ
        (Q.transpose *ᵥ (Q *ᵥ Function.update x l 0)) =
      radialResidualGaussian p θ (Q.transpose *ᵥ (Q *ᵥ x))
    rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec, hradial_update]
  have hmain := integral_rotated_hyperplane_coefficient_eq_gaussian_of_invariant
    (θ := Q *ᵥ Pi.single l (1 : ℝ)) (l := l) (Q := Q) hQ rfl hg hginv I hI
  simpa [l, radialResidualGaussianInFrame, Matrix.mulVec_mulVec, hQt] using hmain

/-- The hyperplane coefficients of the `T_res` residual over the paper's carrier `[n-1]^k` (tuples
avoiding the normal) have squared sum at most `k! · residualConst p · (θ⁴ + 1/(N+2)²)`, by the
full-Gaussian Parseval bound. -/
theorem sum_sq_rotated_radialResidual_hyperplane_coeff_le
    (p : Polynomial ℝ) {N k : ℕ} (θ : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) (hθ : θ ^ 2 ≤ 1)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) :
    ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
        ∀ j, I j ≠ Fin.last (N + 1))),
      (∫ x, radialResidualGaussianInFrame p θ Q x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianHyperplane (Q *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ)))) ^ 2 ≤
      (Nat.factorial k : ℝ) * residualConst p *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  classical
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  let s : Finset (Fin k → Fin (N + 1 + 1)) :=
    Finset.univ.filter (fun I => ∀ j, I j ≠ l)
  have hs : s ⊆ (Finset.univ : Finset (Fin k → Fin (N + 1 + 1))) :=
    Finset.filter_subset _ _
  have hfull := sum_sq_rotated_radialResidualGaussian_le (k := k)
    p θ hN hθ (Q := (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ)) (by
      simp [IsCoIsometry])
  have hfull' :
      ∑ I : Fin k → Fin (N + 1 + 1),
          (∫ x, radialResidualGaussianInFrame p θ
              (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) x *
            hermiteTensorForm x
              (fun j => (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) *ᵥ
                Pi.single (I j) (1 : ℝ))
            ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
        (Nat.factorial k : ℝ) * residualConst p *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
    exact hfull
  have hradone (x : Fin (N + 1 + 1) → ℝ) :
      radialResidualGaussianInFrame p θ
          (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) x =
        radialResidualGaussian p θ x := by
    simp [radialResidualGaussianInFrame, Matrix.one_mulVec]
  have hone (x : Fin (N + 1 + 1) → ℝ) (I : Fin k → Fin (N + 1 + 1)) :
      hermiteTensorForm x
          (fun j => (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) *ᵥ
            Pi.single (I j) (1 : ℝ)) =
        hermiteTensorEntry x I := by
    rw [show (fun j =>
        (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) *ᵥ
          Pi.single (I j) (1 : ℝ)) =
        (fun j => Pi.single (I j) (1 : ℝ)) by
      funext j
      rw [Matrix.one_mulVec]]
    exact (hermiteTensorEntry_eq_hermiteTensorForm_single x I).symm
  calc
    ∑ I ∈ s,
        (∫ x, radialResidualGaussianInFrame p θ Q x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single (Fin.last (N + 1)) (1 : ℝ)))) ^ 2 =
      ∑ I ∈ s, (∫ x, radialResidualGaussianInFrame p θ
          (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) x *
        hermiteTensorForm x
          (fun j => (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) *ᵥ
            Pi.single (I j) (1 : ℝ))
        ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 := by
      apply Finset.sum_congr rfl
      intro I hIs
      have hI : ∀ j, I j ≠ Fin.last (N + 1) := by
        simpa [s, l] using (Finset.mem_filter.1 hIs).2
      rw [integral_rotated_radialResidual_hyperplane_coefficient_eq_gaussian
        p θ hQ I hI]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hradone, hone]
    _ ≤ ∑ I : Fin k → Fin (N + 1 + 1),
        (∫ x, radialResidualGaussianInFrame p θ
            (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) x *
          hermiteTensorForm x
            (fun j => (1 : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ) *ᵥ
              Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (by
        intro I hI hIs
        exact sq_nonneg _)
    _ ≤ (Nat.factorial k : ℝ) * residualConst p *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := hfull'

/-! ## The filtered full-denominator `T'_res` carrier -/

/-- The equation-(18) carrier for the full-denominator residual: restricting the rotated
coefficient family of `fullPerturbedResidualGaussian` to tuples avoiding `l` keeps the bound
`k! (2 residualConst p + 2 perturbedResidualConst p) / (N+2)²`, since a finite sum of squares only
decreases on a subfamily. -/
theorem sum_sq_rotated_fullPerturbedResidual_hyperplane_coeff_le
    (p : Polynomial ℝ) {N k : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hQ : IsCoIsometry Q) (l : Fin (N + 1 + 1)) :
    ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
        ∀ j, I j ≠ l)),
      (∫ x : Fin (N + 1 + 1) → ℝ,
        fullPerturbedResidualGaussian p x * hermiteTensorForm x
          (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
      (Nat.factorial k : ℝ) *
        (2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2 := by
  classical
  let s : Finset (Fin k → Fin (N + 1 + 1)) :=
    Finset.univ.filter (fun I => ∀ j, I j ≠ l)
  have hs : s ⊆ (Finset.univ : Finset (Fin k → Fin (N + 1 + 1))) :=
    Finset.filter_subset _ _
  have hfull := sum_sq_rotated_fullPerturbedResidualGaussian_le
    (k := k) p hN hQ
  calc
    ∑ I ∈ s,
        (∫ x : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
        ∑ I : Fin k → Fin (N + 1 + 1),
          (∫ x : Fin (N + 1 + 1) → ℝ,
            fullPerturbedResidualGaussian p x * hermiteTensorForm x
              (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
            ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (by
        intro I hI hIs
        exact sq_nonneg _)
    _ ≤ (Nat.factorial k : ℝ) *
        (2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2 := hfull

/-- For each degree bound `D` and tensor degree `k` there is `C > 0` such that the filtered
coefficient family of `fullPerturbedResidualGaussian` has squared sum at most
`C ‖p‖² / (N+2)²` for every `p` with `deg p ≤ D`, every `N ≥ 4(deg p + 3) + 1`, every co-isometry
`Q` and every excluded index `l`. -/

theorem exists_sum_sq_rotated_fullPerturbedResidual_hyperplane_coeff_le_of_natDegree_le
    (D k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {N : ℕ}, 4 * (p.natDegree + 3) + 1 ≤ N →
          ∀ {Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ},
            IsCoIsometry Q → ∀ l : Fin (N + 1 + 1),
              ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
                  ∀ j, I j ≠ l)),
                (∫ x : Fin (N + 1 + 1) → ℝ,
                  fullPerturbedResidualGaussian p x * hermiteTensorForm x
                    (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
                  ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
              C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := residualConst_le_of_natDegree_le D
  obtain ⟨C₂, hC₂pos, hC₂⟩ := perturbedResidualConst_le_of_natDegree_le D
  let C : ℝ := (Nat.factorial k : ℝ) * (2 * C₁ + 2 * C₂)
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro p hp N hN Q hQ l
  have hres := hC₁ p hp
  have hpert := hC₂ p hp
  have hsum :
      2 * residualConst p + 2 * perturbedResidualConst p ≤
        (2 * C₁ + 2 * C₂) * ‖polynomialGaussianL2 p‖ ^ 2 := by
    linarith
  have hfactor : 0 ≤
      (Nat.factorial k : ℝ) / ((N : ℝ) + 2) ^ 2 := by
    positivity
  have hmain := sum_sq_rotated_fullPerturbedResidual_hyperplane_coeff_le
    (k := k) p hN hQ l
  calc
    ∑ I ∈ (Finset.univ.filter (fun I : Fin k → Fin (N + 1 + 1) =>
        ∀ j, I j ≠ l)),
        (∫ x : Fin (N + 1 + 1) → ℝ,
          fullPerturbedResidualGaussian p x * hermiteTensorForm x
            (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(_root_.gaussianPi (N + 1 + 1))) ^ 2 ≤
      (Nat.factorial k : ℝ) *
        (2 * residualConst p + 2 * perturbedResidualConst p) /
          ((N : ℝ) + 2) ^ 2 := hmain
    _ = ((Nat.factorial k : ℝ) / ((N : ℝ) + 2) ^ 2) *
          (2 * residualConst p + 2 * perturbedResidualConst p) := by ring
    _ ≤ ((Nat.factorial k : ℝ) / ((N : ℝ) + 2) ^ 2) *
          ((2 * C₁ + 2 * C₂) * ‖polynomialGaussianL2 p‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hsum hfactor
    _ = C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2 := by
      dsimp [C]
      ring

end

end UniqueGames.EldanMoshkovitz
