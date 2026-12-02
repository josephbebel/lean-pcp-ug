import UniqueGames.EldanMoshkovitz.Residual.Assembly
import UniqueGames.EldanMoshkovitz.Polynomial.Lipschitz
import UniqueGames.EldanMoshkovitz.SignedConditionalHeat
import Gaussian.Borell.RtDeriv.SwapBase
import Gaussian.Bivariate.Zero
import Gaussian.Linear.PiSplitLast

/-!
# The §6.3 heat term

In §6.3 of Eldan–Moshkovitz the coefficient of the unperturbed affine source
`p((s x_N + a x_{N+1}) / √(|Γ|²/(N+2)))`, with `s = √(1 - a²)` and `Γ` the spectator
coordinates, is computed by conditioning on the spectators and applying the heat (Mehler)
eigenvalue identity to the two active Gaussian coordinates: the coefficient against a Hermite
entry of active degree `|α|` equals `s^{|α|}` times the coefficient of the source with `a = 0`.

This file proves the integrability facts this needs (products of affine polynomial evaluations
under a bivariate Gaussian, obtained from the polynomial-growth majorant and, at correlation
zero, by the `arrowProdEquivProdArrow` transport), the coordinate transport to
`spectators × active × active`, the heat identity
(`integral_canonicalResidual_intact_affine_eq_rpow_single`), and the resulting decomposition of
the source coefficient difference into residual and heat terms, equations (20) and (21)
(`canonicalResidualAffineFrame_source_difference_eq_residual_add_heat`).
-/

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

namespace UniqueGames.EldanMoshkovitz

noncomputable section

lemma polynomial_eval_abs_le_absCoeffSum (p : Polynomial ℝ) (x : ℝ) :
    |p.eval x| ≤ absCoeffSum p * (1 + |x|) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i| ≤
        ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * |x| ^ i := by
      congr 1
      ext i
      rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
        |p.coeff i| * (1 + |x|) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hi' : i ≤ p.natDegree := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc
        |x| ^ i ≤ (1 + |x|) ^ i :=
          pow_le_pow_left₀ (abs_nonneg x) (by linarith) _
        _ ≤ (1 + |x|) ^ p.natDegree :=
          pow_le_pow_right₀ (by linarith [abs_nonneg x]) hi'
    _ = absCoeffSum p * (1 + |x|) ^ p.natDegree := by
      rw [absCoeffSum]
      rw [← Finset.sum_mul]

lemma one_add_pow_le_two_pow_mul (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (1 + x) ^ m ≤ (2 : ℝ) ^ m * (1 + x ^ m) := by
  by_cases hx1 : x ≤ 1
  · have h1 : (1 + x) ^ m ≤ (2 : ℝ) ^ m := by
      apply pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x)
      linarith
    have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 + x ^ m) := by
      have hxm : 0 ≤ x ^ m := pow_nonneg hx m
      have hxm1 : (1 : ℝ) ≤ 1 + x ^ m := le_add_of_nonneg_right hxm
      have hmul := mul_le_mul_of_nonneg_left hxm1
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)
      simpa using hmul
    exact h1.trans h2
  · have hx1' : 1 < x := lt_of_not_ge hx1
    have h1 : 1 + x ≤ 2 * x := by linarith
    have h2 : (1 + x) ^ m ≤ (2 * x) ^ m := by
      apply pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x) h1
    calc
      (1 + x) ^ m ≤ (2 * x) ^ m := h2
      _ = (2 : ℝ) ^ m * x ^ m := by ring
      _ ≤ (2 : ℝ) ^ m * (1 + x ^ m) := by
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m)

/-- Products of affine polynomial evaluations are integrable under a bivariate Gaussian law. -/
lemma integrable_poly_mul_affine_bivariate
    (ρ : ℝ) (hρ : |ρ| < 1) (p q : Polynomial ℝ)
    (a b c d : ℝ) :
    Integrable
      (fun xy : Fin 1 → ℝ × ℝ =>
        p.eval (a * (xy 0).1 + b * (xy 0).2) *
          q.eval (c * (xy 0).1 + d * (xy 0).2))
      (Measure.pi (fun _ : Fin 1 => Gaussian.bivariateGaussian ρ)) := by
  let r : (Fin 1 → ℝ × ℝ) → ℝ :=
    fun xy => ∑ i : Fin 1, (‖(xy i).1‖ + ‖(xy i).2‖)
  let K₁ : ℝ := 1 + |a| + |b|
  let K₂ : ℝ := 1 + |c| + |d|
  let M : ℕ := p.natDegree + q.natDegree
  let C : ℝ := absCoeffSum p * K₁ ^ p.natDegree *
    (absCoeffSum q * K₂ ^ q.natDegree)
  let Cdom : ℝ := C * (2 : ℝ) ^ M
  have hK₁ : 0 ≤ K₁ := by
    dsimp [K₁]
    positivity
  have hK₂ : 0 ≤ K₂ := by
    dsimp [K₂]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (absCoeffSum_nonneg p) (pow_nonneg hK₁ _))
      (mul_nonneg (absCoeffSum_nonneg q) (pow_nonneg hK₂ _))
  have hCdom : 0 ≤ Cdom := by
    dsimp [Cdom]
    exact mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hdom :=
    Gaussian.integrable_polynomial_bivariateGaussian' (n := 1) ρ hρ Cdom
      (M : ℝ) (by positivity : (0 : ℝ) ≤ (M : ℝ))
  apply hdom.mono'
  · fun_prop
  · refine ae_of_all _ ?_
    intro xy
    have hu :
        1 + |a * (xy 0).1 + b * (xy 0).2| ≤ K₁ * (1 + r xy) := by
      have hu' :
          |a * (xy 0).1 + b * (xy 0).2| ≤
            |a| * ‖(xy 0).1‖ + |b| * ‖(xy 0).2‖ := by
        calc
          |a * (xy 0).1 + b * (xy 0).2| ≤
              |a * (xy 0).1| + |b * (xy 0).2| := abs_add_le _ _
          _ = |a| * ‖(xy 0).1‖ + |b| * ‖(xy 0).2‖ := by
            rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hr :
          ‖(xy 0).1‖ + ‖(xy 0).2‖ ≤ r xy := by
        dsimp [r]
        simp
      dsimp [K₁]
      nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg ((xy 0).1),
        norm_nonneg ((xy 0).2), hu', hr]
    have hv :
        1 + |c * (xy 0).1 + d * (xy 0).2| ≤ K₂ * (1 + r xy) := by
      have hv' :
          |c * (xy 0).1 + d * (xy 0).2| ≤
            |c| * ‖(xy 0).1‖ + |d| * ‖(xy 0).2‖ := by
        calc
          |c * (xy 0).1 + d * (xy 0).2| ≤
              |c * (xy 0).1| + |d * (xy 0).2| := abs_add_le _ _
          _ = |c| * ‖(xy 0).1‖ + |d| * ‖(xy 0).2‖ := by
            rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hr :
          ‖(xy 0).1‖ + ‖(xy 0).2‖ ≤ r xy := by
        dsimp [r]
        simp
      dsimp [K₂]
      nlinarith [abs_nonneg c, abs_nonneg d, norm_nonneg ((xy 0).1),
        norm_nonneg ((xy 0).2), hv', hr]
    have hp := polynomial_eval_abs_le_absCoeffSum p
      (a * (xy 0).1 + b * (xy 0).2)
    have hq := polynomial_eval_abs_le_absCoeffSum q
      (c * (xy 0).1 + d * (xy 0).2)
    have hp' :
        |p.eval (a * (xy 0).1 + b * (xy 0).2)| ≤
          absCoeffSum p * K₁ ^ p.natDegree * (1 + r xy) ^ p.natDegree := by
      calc
        |p.eval (a * (xy 0).1 + b * (xy 0).2)| ≤
            absCoeffSum p * (1 + |a * (xy 0).1 + b * (xy 0).2|) ^ p.natDegree := hp
        _ ≤ absCoeffSum p * (K₁ * (1 + r xy)) ^ p.natDegree := by
          apply mul_le_mul_of_nonneg_left
          · exact pow_le_pow_left₀ (by positivity) hu _
          · exact absCoeffSum_nonneg p
        _ = absCoeffSum p * K₁ ^ p.natDegree * (1 + r xy) ^ p.natDegree := by
          rw [mul_pow]
          ring
    have hq' :
        |q.eval (c * (xy 0).1 + d * (xy 0).2)| ≤
          absCoeffSum q * K₂ ^ q.natDegree * (1 + r xy) ^ q.natDegree := by
      calc
        |q.eval (c * (xy 0).1 + d * (xy 0).2)| ≤
            absCoeffSum q * (1 + |c * (xy 0).1 + d * (xy 0).2|) ^ q.natDegree := hq
        _ ≤ absCoeffSum q * (K₂ * (1 + r xy)) ^ q.natDegree := by
          apply mul_le_mul_of_nonneg_left
          · exact pow_le_pow_left₀ (by positivity) hv _
          · exact absCoeffSum_nonneg q
        _ = absCoeffSum q * K₂ ^ q.natDegree * (1 + r xy) ^ q.natDegree := by
          rw [mul_pow]
          ring
    have hprod :
        |p.eval (a * (xy 0).1 + b * (xy 0).2) *
          q.eval (c * (xy 0).1 + d * (xy 0).2)| ≤
          C * (1 + r xy) ^ M := by
      rw [abs_mul]
      calc
        |p.eval (a * (xy 0).1 + b * (xy 0).2)| *
            |q.eval (c * (xy 0).1 + d * (xy 0).2)| ≤
            (absCoeffSum p * K₁ ^ p.natDegree * (1 + r xy) ^ p.natDegree) *
              (absCoeffSum q * K₂ ^ q.natDegree * (1 + r xy) ^ q.natDegree) :=
          mul_le_mul hp' hq'
            (abs_nonneg _)
            (mul_nonneg
              (mul_nonneg (absCoeffSum_nonneg p) (pow_nonneg hK₁ _))
              (pow_nonneg (by positivity) _))
        _ = (absCoeffSum p * K₁ ^ p.natDegree) *
            (absCoeffSum q * K₂ ^ q.natDegree) *
            ((1 + r xy) ^ p.natDegree * (1 + r xy) ^ q.natDegree) := by
          ring
        _ = C * (1 + r xy) ^ M := by
          dsimp [C, M]
          rw [← pow_add]
    have hr_nonneg : 0 ≤ r xy := by
      dsimp [r]
      apply Finset.sum_nonneg
      intro i hi
      exact add_nonneg (by positivity) (by positivity)
    have hpow :
        (1 + r xy) ^ M ≤ (2 : ℝ) ^ M * (1 + (r xy) ^ M) :=
      one_add_pow_le_two_pow_mul (r xy) hr_nonneg M
    have hfinal :
        C * (1 + r xy) ^ M ≤ Cdom * (1 + (r xy) ^ M) := by
      calc
        C * (1 + r xy) ^ M ≤ C * ((2 : ℝ) ^ M * (1 + (r xy) ^ M)) :=
          mul_le_mul_of_nonneg_left hpow hC
        _ = Cdom * (1 + (r xy) ^ M) := by
          ring
    calc
      ‖p.eval (a * (xy 0).1 + b * (xy 0).2) *
          q.eval (c * (xy 0).1 + d * (xy 0).2)‖ =
        |p.eval (a * (xy 0).1 + b * (xy 0).2) *
          q.eval (c * (xy 0).1 + d * (xy 0).2)| := by
            rw [Real.norm_eq_abs]
      _ ≤ C * (1 + r xy) ^ M := hprod
      _ ≤ Cdom * (1 + (r xy) ^ M) := hfinal
      _ = Cdom * (1 + (∑ i : Fin 1,
          (‖(xy i).1‖ + ‖(xy i).2‖)) ^ (M : ℝ)) := by
        dsimp [r]
        rw [Real.rpow_natCast]

/-- Products of affine polynomial evaluations `p(a z₁ + b z₂) q(c z₁ + d z₂)` are integrable for
two independent standard Gaussians `z₁, z₂`. -/

lemma integrable_poly_mul_affine_gaussian
    (p q : Polynomial ℝ) (a b c d : ℝ) :
    Integrable
      (fun z₁z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        p.eval (a * z₁z₂.1 0 + b * z₁z₂.2 0) *
          q.eval (c * z₁z₂.1 0 + d * z₁z₂.2 0))
      ((gaussianPi 1).prod (gaussianPi 1)) := by
  let E := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 1)
  let hE := MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 1)
    (fun _ : Fin 1 => gaussianReal 0 1) (fun _ : Fin 1 => gaussianReal 0 1)
  let F : (Fin 1 → ℝ × ℝ) → ℝ := fun xy =>
    p.eval (a * (xy 0).1 + b * (xy 0).2) *
      q.eval (c * (xy 0).1 + d * (xy 0).2)
  let G : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ := fun z₁z₂ =>
    p.eval (a * z₁z₂.1 0 + b * z₁z₂.2 0) *
      q.eval (c * z₁z₂.1 0 + d * z₁z₂.2 0)
  have hF := integrable_poly_mul_affine_bivariate
    (ρ := (0 : ℝ)) (by norm_num) p q a b c d
  have hF' : Integrable F
      (Measure.pi (fun _ : Fin 1 =>
        (gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    simpa [F, Gaussian.bivariateGaussian_at_zero] using hF
  have hG_meas : Measurable G := by
    fun_prop
  have hG : Integrable G ((gaussianPi 1).prod (gaussianPi 1)) := by
    have hcomp := (hE.integrable_comp hG_meas.aestronglyMeasurable).mp hF'
    simpa [E, F, G, Function.comp_def] using hcomp
  exact hG

/-- The radial model is bounded: `|p(x_i √n / |x|)| ≤ absCoeffSum p · (1 + √n)^{deg p}`, since
`x_i / |x|` is a coordinate of a unit vector.  This gives the global integrability used when the
nested heat identity is transported back to one Gaussian vector. -/

lemma norm_radialPolynomialFunction_le
    {n : ℕ} (p : Polynomial ℝ) (i : Fin n) :
    ∀ x : Fin n → ℝ,
      ‖radialPolynomialFunction p i x‖ ≤
        absCoeffSum p * (1 + Real.sqrt (n : ℝ)) ^ p.natDegree := by
  intro x
  have hcoord : x i ^ 2 ≤ x ⬝ᵥ x := by
    simpa [dotProduct, pow_two] using
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
        (Finset.mem_univ i) : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2)
  have harg :
      |x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x)| ≤
        Real.sqrt (n : ℝ) := by
    by_cases hdot : x ⬝ᵥ x = 0
    · have hxi_sq : x i ^ 2 = 0 := by
        have hle : x i ^ 2 ≤ 0 := by simpa [hdot] using hcoord
        exact le_antisymm hle (sq_nonneg _)
      have hxi : x i = 0 := by nlinarith
      simp [hxi, hdot]
    · have hdotpos : 0 < x ⬝ᵥ x :=
        lt_of_le_of_ne (radial_dotProduct_self_nonneg x) (Ne.symm hdot)
      have hsqrtpos : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.2 hdotpos
      have habsxi : |x i| ≤ Real.sqrt (x ⬝ᵥ x) := by
        have hsqrtdot : (Real.sqrt (x ⬝ᵥ x)) ^ 2 = x ⬝ᵥ x :=
          Real.sq_sqrt (radial_dotProduct_self_nonneg x)
        nlinarith [hcoord, sq_abs (x i)]
      rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos hsqrtpos]
      apply (div_le_iff₀ hsqrtpos).2
      calc
        |x i| * Real.sqrt (n : ℝ) ≤
            Real.sqrt (x ⬝ᵥ x) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right habsxi (Real.sqrt_nonneg _)
        _ = Real.sqrt (n : ℝ) * Real.sqrt (x ⬝ᵥ x) := by ring
  have hp := polynomial_eval_abs_le_absCoeffSum p
    (x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x))
  have harg' :
      1 + |x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x)| ≤
        1 + Real.sqrt (n : ℝ) := by linarith
  have hpow :
      (1 + |x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x)|) ^ p.natDegree ≤
        (1 + Real.sqrt (n : ℝ)) ^ p.natDegree :=
    pow_le_pow_left₀ (by positivity) harg' _
  have hC : 0 ≤ absCoeffSum p := absCoeffSum_nonneg p
  change |p.eval (x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x))| ≤ _
  calc
    |p.eval (x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x))| ≤
        absCoeffSum p *
          (1 + |x i * Real.sqrt (n : ℝ) / Real.sqrt (x ⬝ᵥ x)|) ^ p.natDegree := hp
    _ ≤ absCoeffSum p * (1 + Real.sqrt (n : ℝ)) ^ p.natDegree :=
      mul_le_mul_of_nonneg_left hpow hC

lemma integrable_radialPolynomialFunction_mul_hermiteTensorEntry
    {n k : ℕ} (p : Polynomial ℝ) (i : Fin n) (I : Fin k → Fin n) :
    Integrable
      (fun x : Fin n → ℝ =>
        radialPolynomialFunction p i x * hermiteTensorEntry x I)
      (gaussianPi n) := by
  let C : ℝ := absCoeffSum p * (1 + Real.sqrt (n : ℝ)) ^ p.natDegree
  have hhermite : Integrable
      (fun x : Fin n → ℝ => hermiteTensorEntry x I) (gaussianPi n) := by
    have h :=
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx I)).integrable
        (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    simpa [hermiteTensorEntry] using h
  have hrad : Measurable
      (radialPolynomialFunction p i : (Fin n → ℝ) → ℝ) :=
    measurable_radialPolynomialFunction p i
  have hbound : ∀ x : Fin n → ℝ,
      ‖radialPolynomialFunction p i x‖ ≤ C := by
    simpa [C] using norm_radialPolynomialFunction_le p i
  exact hhermite.bdd_mul hrad.aestronglyMeasurable
    (ae_of_all _ hbound)

/-- The coordinate map `ℝ^N × ℝ × ℝ → ℝ^{N+2}` placing the spectator block first and the two active
coordinates in positions `N` and `N + 1`; it preserves the standard Gaussian measure
(`measurePreserving_canonicalResidualCoordinateMap`). -/

def canonicalResidualCoordinateMap (N : ℕ) :
    (Fin N → ℝ) × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →
      (Fin (N + 1 + 1) → ℝ) :=
  fun zxy =>
    (Gaussian.splitLast (N + 1)).symm
      ((Gaussian.splitLast N).symm (zxy.1, zxy.2.1 0), zxy.2.2 0)

theorem measurePreserving_canonicalResidualCoordinateMap (N : ℕ) :
    MeasurePreserving (canonicalResidualCoordinateMap N)
      ((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1)))
      (gaussianPi (N + 1 + 1)) := by
  let μN : Measure (Fin N → ℝ) := gaussianPi N
  let μ1 : Measure (Fin 1 → ℝ) := gaussianPi 1
  let γ : Measure ℝ := gaussianReal 0 1
  let e1 : (Fin 1 → ℝ) → ℝ :=
    MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hpi1 : MeasurePreserving e1 μ1 γ := by
    simpa [e1, μ1, γ] using
      (MeasureTheory.measurePreserving_piUnique
        (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1))
  let mapPair :
      ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → (ℝ × ℝ) :=
    Prod.map e1 e1
  have hpiPair : MeasurePreserving mapPair (μ1.prod μ1) (γ.prod γ) := by
    simpa [mapPair] using hpi1.prod hpi1
  let hleftMap :
      ((Fin N → ℝ) × ((Fin 1 → ℝ) × (Fin 1 → ℝ))) →
        ((Fin N → ℝ) × (ℝ × ℝ)) :=
    Prod.map (id : (Fin N → ℝ) → (Fin N → ℝ)) mapPair
  have hleft :
      MeasurePreserving hleftMap (μN.prod (μ1.prod μ1))
        (μN.prod (γ.prod γ)) := by
    simpa [hleftMap] using (MeasurePreserving.id μN).prod hpiPair
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm)
      (μN.prod (γ.prod γ)) ((μN.prod γ).prod γ) := by
    simpa [μN, γ] using
      (MeasureTheory.measurePreserving_prodAssoc
        (gaussianPi N) (gaussianReal 0 1) (gaussianReal 0 1)).symm
  have hsplitN : MeasurePreserving
      (Gaussian.splitLast N).symm
      (μN.prod γ) (gaussianPi (N + 1)) := by
    refine ⟨(Gaussian.splitLast N).symm.measurable, ?_⟩
    simpa [μN, γ] using Gaussian.gaussianPi_map_splitLast_symm N
  have hinner : MeasurePreserving
      (Prod.map (Gaussian.splitLast N).symm (id : ℝ → ℝ))
      ((μN.prod γ).prod γ) ((gaussianPi (N + 1)).prod γ) :=
    hsplitN.prod (MeasurePreserving.id γ)
  have hsplitOuter : MeasurePreserving
      (Gaussian.splitLast (N + 1)).symm
      ((gaussianPi (N + 1)).prod γ) (gaussianPi (N + 1 + 1)) := by
    refine ⟨(Gaussian.splitLast (N + 1)).symm.measurable, ?_⟩
    simpa [γ] using Gaussian.gaussianPi_map_splitLast_symm (N + 1)
  let F :
      ((Fin N → ℝ) × ((Fin 1 → ℝ) × (Fin 1 → ℝ))) →
        (Fin (N + 1 + 1) → ℝ) :=
    (Gaussian.splitLast (N + 1)).symm ∘
      Prod.map (Gaussian.splitLast N).symm (id : ℝ → ℝ) ∘
      (MeasurableEquiv.prodAssoc.symm) ∘ hleftMap
  have hcomp : MeasurePreserving F
      (μN.prod (μ1.prod μ1)) (gaussianPi (N + 1 + 1)) := by
    have h := hsplitOuter.comp (hinner.comp (hassoc.comp hleft))
    simpa [F, Function.comp_def] using h
  have hF : F = canonicalResidualCoordinateMap N := by
    funext zxy
    simp [F, canonicalResidualCoordinateMap, hleftMap, mapPair, e1,
      Function.comp_def, MeasurableEquiv.piUnique_apply, Fin.default_eq_zero,
      MeasurableEquiv.prodAssoc]
  rw [hF] at hcomp
  simpa [μN, μ1, canonicalResidualCoordinateMap] using hcomp

/-- The coefficient of the unperturbed affine source against `hermiteTensorEntry x I` is
integrable.  It is written as the full radial coefficient minus the rotated residual, which is
how the paper controls the spectator denominator before Fubini. -/

lemma integrable_canonicalResidual_intact_affine_coeff
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    (I : Fin k → Fin (N + 1 + 1)) (ha : a ^ 2 ≤ 1) :
    Integrable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        p.eval
          ((Real.sqrt (1 - a ^ 2) * x (Fin.castSucc (Fin.last N)) +
              a * x (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry x I)
      (gaussianPi (N + 1 + 1)) := by
  let s : ℝ := Real.sqrt (1 - a ^ 2)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a s
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  have hs : a ^ 2 + s ^ 2 = 1 := by
    dsimp [s]
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    exact canonicalResidualAffineFrame_isCoIsometry N a s hs
  have hherm : MemLp
      (fun x : Fin (N + 1 + 1) → ℝ => hermiteTensorEntry x I) 2
      (gaussianPi (N + 1 + 1)) := by
    simpa [hermiteTensorEntry] using
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx I))
  have hres : MemLp (fullPerturbedResidualGaussian p) 2
      (gaussianPi (N + 1 + 1)) :=
    memLp_two_fullPerturbedResidualGaussian p hN
  have hresQ : MemLp
      (fun x : Fin (N + 1 + 1) → ℝ =>
        fullPerturbedResidualGaussian p (Q *ᵥ x)) 2
      (gaussianPi (N + 1 + 1)) := by
    have hcomp := hres.comp_measurePreserving (measurePreserving_mulVec hQ)
    simpa [Q, Function.comp_def] using hcomp
  have hfull : Integrable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        fullPerturbedResidualGaussian p (Q *ᵥ x) * hermiteTensorEntry x I)
      (gaussianPi (N + 1 + 1)) :=
    hresQ.integrable_mul hherm
  have hradMeas : Measurable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ x)) :=
    (measurable_radialPolynomialFunction p l).comp (measurable_mulVec Q)
  let C : ℝ := absCoeffSum p *
    (1 + Real.sqrt (N + 1 + 1 : ℕ)) ^ p.natDegree
  have hbound : ∀ x : Fin (N + 1 + 1) → ℝ,
      ‖radialPolynomialFunction p l (Q *ᵥ x)‖ ≤ C := by
    intro x
    simpa [C] using norm_radialPolynomialFunction_le p l (Q *ᵥ x)
  have hrad : Integrable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        radialPolynomialFunction p l (Q *ᵥ x) * hermiteTensorEntry x I)
      (gaussianPi (N + 1 + 1)) :=
    (hherm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).bdd_mul
      hradMeas.aestronglyMeasurable (ae_of_all _ hbound)
  have hdiff0 := hrad.sub hfull
  have hdiff : Integrable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        (radialPolynomialFunction p l (Q *ᵥ x) -
          fullPerturbedResidualGaussian p (Q *ᵥ x)) * hermiteTensorEntry x I)
      (gaussianPi (N + 1 + 1)) := by
    have heq :
        (fun x : Fin (N + 1 + 1) → ℝ =>
          (radialPolynomialFunction p l (Q *ᵥ x) -
            fullPerturbedResidualGaussian p (Q *ᵥ x)) * hermiteTensorEntry x I) =
          (fun x => radialPolynomialFunction p l (Q *ᵥ x) * hermiteTensorEntry x I) -
            (fun x => fullPerturbedResidualGaussian p (Q *ᵥ x) * hermiteTensorEntry x I) := by
      funext x
      change (radialPolynomialFunction p l (Q *ᵥ x) -
        fullPerturbedResidualGaussian p (Q *ᵥ x)) * hermiteTensorEntry x I =
        radialPolynomialFunction p l (Q *ᵥ x) * hermiteTensorEntry x I -
          fullPerturbedResidualGaussian p (Q *ᵥ x) * hermiteTensorEntry x I
      ring
    rw [heq]
    exact hdiff0
  apply hdiff.congr
  filter_upwards [] with x
  have hdecomp :=
    canonicalResidualAffineFrame_radialPolynomialFunction_eq_fullResidual_add_intact
      N p a s hs x
  dsimp [Q, l, s] at hdecomp ⊢
  rw [hdecomp]
  ring

/-! ## The heat step for the unperturbed coefficient -/

/-- The active Hermite index (the multiplicity of coordinate `N` in `I`), as a one-variable
multi-index, in the residual coordinate order `(Γ₃, Γ₁, Γ₂)`. -/
def canonicalResidualIntactAlpha {N k : ℕ}
    (I : Fin k → Fin (N + 1 + 1)) : Fin 1 → ℕ :=
  fun _ => multIdx I (Fin.castSucc (Fin.last N))

/-- The spectator Hermite factor `∏_{i < N} h_{α_i}(z_i)` of the unperturbed coefficient, with
`α` the multiplicities of `I`. -/
def canonicalResidualIntactSpectator {N k : ℕ}
    (I : Fin k → Fin (N + 1 + 1)) (z : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N,
    Polynomial.aeval (z i)
      (Polynomial.hermite (multIdx I (Fin.castSucc (Fin.castSucc i))))

/-- The radial scale `√(|z|² / (N + 2))` left after conditioning on the spectator block `z`. -/
def canonicalResidualIntactScale (N : ℕ) (z : Fin N → ℝ) : ℝ :=
  Real.sqrt (gammaNorm z ^ 2 / ((N : ℝ) + 2))

/-- The paper's conditioning step: for an index tuple `I` avoiding the last coordinate, the
coefficient of the unperturbed affine source equals the nested integral over the spectator block
`z` of the spectator factor times the integral over the two active coordinates `u, v` of the
active Hermite factor at `u` times `p((s u + a v) / scale(z))`. -/

theorem integral_canonicalResidual_intact_affine_eq_nested
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    (I : Fin k → Fin (N + 1 + 1))
    (hI : ∀ j, I j ≠ Fin.last (N + 1))
    (ha : a ^ 2 ≤ 1) :
    (∫ x : Fin (N + 1 + 1) → ℝ,
      p.eval
          ((Real.sqrt (1 - a ^ 2) * x (Fin.castSucc (Fin.last N)) +
              a * x (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry x I
      ∂(gaussianPi (N + 1 + 1))) =
      ∫ z : Fin N → ℝ,
        canonicalResidualIntactSpectator I z *
          ∫ u : Fin 1 → ℝ,
            Gaussian.hermiteMulti (canonicalResidualIntactAlpha I) u *
              ∫ v : Fin 1 → ℝ,
                p.eval
                  ((Real.sqrt (1 - a ^ 2) * u 0 + a * v 0) /
                    canonicalResidualIntactScale N z)
                ∂(gaussianPi 1)
            ∂(gaussianPi 1)
        ∂(gaussianPi N) := by
  let s : ℝ := Real.sqrt (1 - a ^ 2)
  let α : Fin 1 → ℕ := canonicalResidualIntactAlpha I
  let J : (Fin N → ℝ) → ℝ := canonicalResidualIntactSpectator I
  let scale : (Fin N → ℝ) → ℝ := canonicalResidualIntactScale N
  let F : (Fin (N + 1 + 1) → ℝ) → ℝ := fun x =>
    p.eval
      ((s * x (Fin.castSucc (Fin.last N)) + a * x (Fin.last (N + 1))) /
        Real.sqrt (gammaNorm (fun i : Fin N =>
          x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
      hermiteTensorEntry x I
  have hF : Integrable F (gaussianPi (N + 1 + 1)) := by
    simpa [F, s] using
      (integrable_canonicalResidual_intact_affine_coeff p a hN I ha)
  have hcoord := measurePreserving_canonicalResidualCoordinateMap N
  let q : Polynomial ℝ :=
    Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite (α 0))
  have hq_eval (x : Fin 1 → ℝ) :
      q.eval (x 0) = Gaussian.hermiteMulti α x := by
    dsimp [q]
    have hmap : (Int.castRingHom ℝ) = algebraMap ℤ ℝ := RingHom.ext_int _ _
    rw [hmap]
    unfold Gaussian.hermiteMulti
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [← Polynomial.eval_map_algebraMap]
  have hfactor (z : Fin N → ℝ)
      (uv : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
      F (canonicalResidualCoordinateMap N (z, uv)) =
        J z * Gaussian.hermiteMulti α uv.1 *
          p.eval ((s * uv.1 0 + a * uv.2 0) / scale z) := by
    dsimp [F]
    rw [hermiteTensorEntry_canonicalResidualAffine_split I hI
      (canonicalResidualCoordinateMap N (z, uv))]
    simp [J, α, canonicalResidualIntactSpectator, canonicalResidualIntactAlpha,
      scale, canonicalResidualIntactScale, canonicalResidualCoordinateMap,
      Gaussian.splitLast, Slice.HarmonicDecomp.extendLast, Fin.lastCases,
      Gaussian.hermiteMulti]
    ring
  have hprod (z : Fin N → ℝ) :
      Integrable
        (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          Gaussian.hermiteMulti α uv.1 *
            p.eval ((s * uv.1 0 + a * uv.2 0) / scale z))
        ((gaussianPi 1).prod (gaussianPi 1)) := by
    have hint := integrable_poly_mul_affine_gaussian q p
      1 0 (s / scale z) (a / scale z)
    convert hint using 1
    funext uv
    simp only [one_mul, zero_mul, add_zero]
    rw [hq_eval]
    congr 1
    ring_nf
  have hinner (z : Fin N → ℝ) :
      Integrable
        (fun uv : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          F (canonicalResidualCoordinateMap N (z, uv)))
        ((gaussianPi 1).prod (gaussianPi 1)) := by
    have hc := (hprod z).const_mul (J z)
    apply hc.congr
    filter_upwards [] with w
    simpa [mul_assoc] using (hfactor z w).symm
  have hcomp :
      Integrable
        (fun zxy => F (canonicalResidualCoordinateMap N zxy))
        ((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1))) := by
    simpa [Function.comp_def] using
      (hcoord.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hFmap :
      AEStronglyMeasurable F
        (Measure.map (canonicalResidualCoordinateMap N)
          ((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1)))) := by
    rw [hcoord.map_eq]
    exact hF.aestronglyMeasurable
  have hchange :
      (∫ x : Fin (N + 1 + 1) → ℝ, F x ∂(gaussianPi (N + 1 + 1))) =
        ∫ zxy, F (canonicalResidualCoordinateMap N zxy)
          ∂((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1))) := by
    calc
      (∫ x : Fin (N + 1 + 1) → ℝ, F x ∂(gaussianPi (N + 1 + 1))) =
          ∫ x : Fin (N + 1 + 1) → ℝ, F x
            ∂(Measure.map (canonicalResidualCoordinateMap N)
              ((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1)))) := by
        rw [hcoord.map_eq]
      _ = ∫ zxy, F (canonicalResidualCoordinateMap N zxy)
          ∂((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1))) := by
        exact integral_map hcoord.measurable.aemeasurable hFmap
  have hsplit :
      (∫ x : Fin (N + 1 + 1) → ℝ, F x ∂(gaussianPi (N + 1 + 1))) =
        ∫ z : Fin N → ℝ,
          J z *
            ∫ u : Fin 1 → ℝ,
              Gaussian.hermiteMulti α u *
                ∫ v : Fin 1 → ℝ,
                  p.eval ((s * u 0 + a * v 0) / scale z)
                    ∂(gaussianPi 1)
              ∂(gaussianPi 1)
          ∂(gaussianPi N) := by
    calc
      (∫ x : Fin (N + 1 + 1) → ℝ, F x ∂(gaussianPi (N + 1 + 1))) =
          ∫ zxy, F (canonicalResidualCoordinateMap N zxy)
            ∂((gaussianPi N).prod ((gaussianPi 1).prod (gaussianPi 1))) := hchange
      _ = ∫ z : Fin N → ℝ,
          ∫ uv : (Fin 1 → ℝ) × (Fin 1 → ℝ),
            F (canonicalResidualCoordinateMap N (z, uv))
              ∂((gaussianPi 1).prod (gaussianPi 1))
          ∂(gaussianPi N) := MeasureTheory.integral_prod _ hcomp
      _ = ∫ z : Fin N → ℝ,
          ∫ u : Fin 1 → ℝ,
            ∫ v : Fin 1 → ℝ,
              F (canonicalResidualCoordinateMap N (z, (u, v)))
                ∂(gaussianPi 1) ∂(gaussianPi 1)
          ∂(gaussianPi N) := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact MeasureTheory.integral_prod _ (hinner z)
      _ = ∫ z : Fin N → ℝ,
          ∫ u : Fin 1 → ℝ,
            ∫ v : Fin 1 → ℝ,
              (J z * Gaussian.hermiteMulti α u) *
                p.eval ((s * u 0 + a * v 0) / scale z)
                ∂(gaussianPi 1) ∂(gaussianPi 1)
          ∂(gaussianPi N) := by
        apply integral_congr_ae
        filter_upwards [] with z
        apply integral_congr_ae
        filter_upwards [] with u
        apply integral_congr_ae
        filter_upwards [] with v
        exact hfactor z (u, v)
      _ = ∫ z : Fin N → ℝ,
          J z *
            ∫ u : Fin 1 → ℝ,
              Gaussian.hermiteMulti α u *
                ∫ v : Fin 1 → ℝ,
                  p.eval ((s * u 0 + a * v 0) / scale z)
                    ∂(gaussianPi 1)
              ∂(gaussianPi 1)
          ∂(gaussianPi N) := by
        apply integral_congr_ae
        filter_upwards [] with z
        calc
          (∫ u : Fin 1 → ℝ,
              ∫ v : Fin 1 → ℝ,
                (J z * Gaussian.hermiteMulti α u) *
                  p.eval ((s * u 0 + a * v 0) / scale z)
                  ∂(gaussianPi 1)
              ∂(gaussianPi 1)) =
              ∫ u : Fin 1 → ℝ,
                (J z * Gaussian.hermiteMulti α u) *
                  ∫ v : Fin 1 → ℝ,
                    p.eval ((s * u 0 + a * v 0) / scale z)
                    ∂(gaussianPi 1)
                ∂(gaussianPi 1) := by
            apply integral_congr_ae
            filter_upwards [] with u
            rw [integral_const_mul]
          _ = ∫ u : Fin 1 → ℝ,
                J z * (Gaussian.hermiteMulti α u *
                  ∫ v : Fin 1 → ℝ,
                    p.eval ((s * u 0 + a * v 0) / scale z)
                    ∂(gaussianPi 1))
                ∂(gaussianPi 1) := by
            apply integral_congr_ae
            filter_upwards [] with u
            ring
          _ = J z *
              ∫ u : Fin 1 → ℝ,
                Gaussian.hermiteMulti α u *
                  ∫ v : Fin 1 → ℝ,
                    p.eval ((s * u 0 + a * v 0) / scale z)
                    ∂(gaussianPi 1)
                ∂(gaussianPi 1) := by
            rw [integral_const_mul]
  simpa [F, s, α, J, scale] using hsplit

/-- The conditional heat eigenvalue identity for the nested coefficient: with `s = √(1 - a²)`,
integrating out the second active coordinate `y` in `p((s x + a y) / scale(z))` against the
active Hermite factor of degree `|α|` produces the factor `s^{|α|}` and leaves
`p(x / scale(z))`.  The spectator factor stays inside the nested integral. -/
theorem integral_canonicalResidual_intact_affine_eq_rpow
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ) (ha : a ^ 2 ≤ 1)
    (I : Fin k → Fin (N + 1 + 1)) :
    (∫ z : Fin N → ℝ,
      canonicalResidualIntactSpectator I z *
        ∫ x : Fin 1 → ℝ,
          Gaussian.hermiteMulti (canonicalResidualIntactAlpha I) x *
            ∫ y : Fin 1 → ℝ,
              p.eval
                ((Real.sqrt (1 - a ^ 2) * x 0 + a * y 0) /
                  canonicalResidualIntactScale N z)
              ∂(gaussianPi 1)
          ∂(gaussianPi 1)
      ∂(gaussianPi N)) =
      (Real.sqrt (1 - a ^ 2)) ^
          (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
        ∫ z : Fin N → ℝ,
          canonicalResidualIntactSpectator I z *
            ∫ x : Fin 1 → ℝ,
              Gaussian.hermiteMulti (canonicalResidualIntactAlpha I) x *
                p.eval (x 0 / canonicalResidualIntactScale N z)
            ∂(gaussianPi 1)
        ∂(gaussianPi N) := by
  by_cases ha0 : a = 0
  · subst a
    simp [canonicalResidualIntactSpectator, canonicalResidualIntactScale]
  · let s : ℝ := Real.sqrt (1 - a ^ 2)
    let α : Fin 1 → ℕ := canonicalResidualIntactAlpha I
    let J : (Fin N → ℝ) → ℝ := canonicalResidualIntactSpectator I
    let scale : (Fin N → ℝ) → ℝ := canonicalResidualIntactScale N
    let hfun : (Fin 1 → ℝ) → ℝ := fun x => p.eval (x 0)
    let q : Polynomial ℝ :=
      Polynomial.map (algebraMap ℤ ℝ) (Polynomial.hermite (α 0))
    have hs0 : 0 ≤ s := by
      dsimp [s]
      exact Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - a ^ 2 := by
      dsimp [s]
      exact Real.sq_sqrt (by linarith)
    have hs1 : s < 1 := by
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
      nlinarith
    have hsa : a ^ 2 = 1 - s ^ 2 := by
      nlinarith [hs_sq]
    have hq_eval (x : Fin 1 → ℝ) :
        q.eval (x 0) = Gaussian.hermiteMulti α x := by
      dsimp [q]
      have hmap : (Int.castRingHom ℝ) = algebraMap ℤ ℝ := RingHom.ext_int _ _
      rw [hmap]
      unfold Gaussian.hermiteMulti
      rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rw [← Polynomial.eval_map_algebraMap]
    have hq_eval_affine (x y : Fin 1 → ℝ) (u v : ℝ) :
        q.eval (u * x 0 + v * y 0) =
          Gaussian.hermiteMulti α (fun i => u * x i + v * y i) := by
      simpa using hq_eval (fun i => u * x i + v * y i)
    have hh : Measurable hfun := by
      dsimp [hfun]
      exact p.continuous.measurable.comp (measurable_pi_apply 0)
    have hleft : ∀ z : Fin N → ℝ,
        Integrable
          (fun z₁z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
            Gaussian.hermiteMulti α z₁z₂.1 *
              hfun (fun i =>
                (s * z₁z₂.1 i + Real.sqrt (1 - s ^ 2) * z₁z₂.2 i) /
                  scale z))
          ((gaussianPi 1).prod (gaussianPi 1)) := by
      intro z
      have hint := integrable_poly_mul_affine_gaussian q p
        1 0 (s / scale z) (Real.sqrt (1 - s ^ 2) / scale z)
      convert hint using 1
      funext z₁z₂
      dsimp [hfun]
      simp only [one_mul, zero_mul, add_zero]
      rw [hq_eval]
      congr 1
      ring_nf
    have hright : ∀ z : Fin N → ℝ,
        Integrable
          (fun z₁z₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
            hfun (fun i => z₁z₂.1 i / scale z) *
              Gaussian.hermiteMulti α
                (fun i => s * z₁z₂.1 i + Real.sqrt (1 - s ^ 2) * z₁z₂.2 i))
          ((gaussianPi 1).prod (gaussianPi 1)) := by
      intro z
      have hint := integrable_poly_mul_affine_gaussian p q
        (1 / scale z) 0 s (Real.sqrt (1 - s ^ 2))
      convert hint using 1
      funext z₁z₂
      dsimp [hfun]
      simp only [zero_mul, add_zero]
      rw [hq_eval_affine]
      congr 1
      ring_nf
    have hbiv : ∀ z : Fin N → ℝ,
        Integrable
          (fun xy : Fin 1 → ℝ × ℝ =>
            Gaussian.hermiteMulti α (fun i => (xy i).1) *
              hfun (fun i => (xy i).2 / scale z))
          (Measure.pi (fun _ : Fin 1 => Gaussian.bivariateGaussian s)) := by
      intro z
      have hint := integrable_poly_mul_affine_bivariate s (by
        have hsabs : |s| = s := abs_of_nonneg hs0
        rw [hsabs]
        exact hs1) q p 1 0 0 (1 / scale z)
      convert hint using 1
      funext xy
      dsimp [hfun]
      simp only [one_mul, zero_mul, add_zero]
      rw [← hq_eval]
      congr 1
      ring_nf
    have hheat := integral_signed_spectator_hermite_mul_affine_gaussian_eq_rpow
      (α := α) (ρ := s) (τ := a) hs0 hs1 hsa J hfun scale hh hleft hright hbiv
    simpa [s, α, J, scale, hfun]
      using hheat

/-- The heat identity on the original Gaussian vector: for `I` avoiding the last coordinate and
`a² ≤ 1`, the coefficient of `p((s x_N + a x_{N+1}) / √(|Γ|²/(N+2)))` against
`hermiteTensorEntry x I` equals `s^{|α|}` times the coefficient of `p(x_N / √(|Γ|²/(N+2)))`,
where `s = √(1 - a²)` and `|α|` is the active degree. -/

theorem integral_canonicalResidual_intact_affine_eq_rpow_single
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    (I : Fin k → Fin (N + 1 + 1))
    (hI : ∀ j, I j ≠ Fin.last (N + 1))
    (ha : a ^ 2 ≤ 1) :
    (∫ x : Fin (N + 1 + 1) → ℝ,
      p.eval
          ((Real.sqrt (1 - a ^ 2) * x (Fin.castSucc (Fin.last N)) +
              a * x (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry x I
      ∂(gaussianPi (N + 1 + 1))) =
      (Real.sqrt (1 - a ^ 2)) ^
          (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
        ∫ x : Fin (N + 1 + 1) → ℝ,
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
            hermiteTensorEntry x I
          ∂(gaussianPi (N + 1 + 1)) := by
  have hzero := integral_canonicalResidual_intact_affine_eq_nested
    p (0 : ℝ) hN I hI (by norm_num)
  have hzero' :
      (∫ x : Fin (N + 1 + 1) → ℝ,
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
            hermiteTensorEntry x I
          ∂(gaussianPi (N + 1 + 1))) =
        ∫ z : Fin N → ℝ,
          canonicalResidualIntactSpectator I z *
            ∫ u : Fin 1 → ℝ,
              Gaussian.hermiteMulti (canonicalResidualIntactAlpha I) u *
                p.eval (u 0 / canonicalResidualIntactScale N z)
              ∂(gaussianPi 1)
          ∂(gaussianPi N) := by
    simpa [MeasureTheory.integral_const] using hzero
  calc
    (∫ x : Fin (N + 1 + 1) → ℝ,
        p.eval
          ((Real.sqrt (1 - a ^ 2) * x (Fin.castSucc (Fin.last N)) +
              a * x (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry x I
        ∂(gaussianPi (N + 1 + 1))) =
      ∫ z : Fin N → ℝ,
        canonicalResidualIntactSpectator I z *
          ∫ u : Fin 1 → ℝ,
            Gaussian.hermiteMulti (canonicalResidualIntactAlpha I) u *
              ∫ v : Fin 1 → ℝ,
                p.eval
                  ((Real.sqrt (1 - a ^ 2) * u 0 + a * v 0) /
                    canonicalResidualIntactScale N z)
                  ∂(gaussianPi 1)
            ∂(gaussianPi 1)
        ∂(gaussianPi N) :=
      integral_canonicalResidual_intact_affine_eq_nested p a hN I hI ha
    _ = (Real.sqrt (1 - a ^ 2)) ^
          (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
        ∫ z : Fin N → ℝ,
          canonicalResidualIntactSpectator I z *
            ∫ u : Fin 1 → ℝ,
              Gaussian.hermiteMulti (canonicalResidualIntactAlpha I) u *
                p.eval (u 0 / canonicalResidualIntactScale N z)
              ∂(gaussianPi 1)
          ∂(gaussianPi N) :=
      integral_canonicalResidual_intact_affine_eq_rpow p a ha I
    _ = (Real.sqrt (1 - a ^ 2)) ^
          (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
        (∫ x : Fin (N + 1 + 1) → ℝ,
          p.eval
            (x (Fin.castSucc (Fin.last N)) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                x (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
            hermiteTensorEntry x I
          ∂(gaussianPi (N + 1 + 1))) := by
      rw [hzero']

/-- The full-Gaussian coefficient of the radial source in the canonical frame splits as the
coefficient of the rotated full perturbed residual plus `s^{|α|}` times the coefficient of the
unperturbed source `p(x_N / √(|Γ|²/(N+2)))`. -/

theorem canonicalResidualAffineFrame_full_source_eq_rotated_residual_add_rpow_intact
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    (I : Fin k → Fin (N + 1 + 1))
    (hI : ∀ j, I j ≠ Fin.last (N + 1))
    (ha : a ^ 2 ≤ 1) :
    (∫ x, radialPolynomialFunction p (Fin.last (N + 1)) x * hermiteTensorForm x
        (fun j => canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
          Pi.single (I j) (1 : ℝ))
      ∂(gaussianPi (N + 1 + 1))) =
      (∫ y, fullPerturbedResidualGaussian p
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ y) *
        hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) +
      (Real.sqrt (1 - a ^ 2)) ^
          (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
        (∫ y, p.eval
          (y (Fin.castSucc (Fin.last N)) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) := by
  let s : ℝ := Real.sqrt (1 - a ^ 2)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a s
  have hs : a ^ 2 + s ^ 2 = 1 := by
    dsimp [s]
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    exact canonicalResidualAffineFrame_isCoIsometry N a s hs
  have hres : MemLp (fullPerturbedResidualGaussian p) 2
      (gaussianPi (N + 1 + 1)) :=
    memLp_two_fullPerturbedResidualGaussian p hN
  have hresQ : MemLp
      (fun y : Fin (N + 1 + 1) → ℝ =>
        fullPerturbedResidualGaussian p (Q *ᵥ y)) 2
      (gaussianPi (N + 1 + 1)) := by
    have hcomp := hres.comp_measurePreserving (measurePreserving_mulVec hQ)
    simpa [Q, Function.comp_def] using hcomp
  have hherm : MemLp
      (fun y : Fin (N + 1 + 1) → ℝ => hermiteTensorEntry y I) 2
      (gaussianPi (N + 1 + 1)) := by
    simpa [hermiteTensorEntry] using
      (Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx I))
  have hfull : Integrable
      (fun y : Fin (N + 1 + 1) → ℝ =>
        fullPerturbedResidualGaussian p (Q *ᵥ y) * hermiteTensorEntry y I)
      (gaussianPi (N + 1 + 1)) :=
    hresQ.integrable_mul hherm
  have hint :
      Integrable
        (fun y : Fin (N + 1 + 1) → ℝ =>
          p.eval
              ((s * y (Fin.castSucc (Fin.last N)) + a * y (Fin.last (N + 1))) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
            hermiteTensorEntry y I)
        (gaussianPi (N + 1 + 1)) := by
    simpa [s] using
      (integrable_canonicalResidual_intact_affine_coeff p a hN I ha)
  have hsource := canonicalResidualAffineFrame_full_source_eq_rotated_residual_plus_intact
    N p a ha I
  have hsplit :
      (∫ y : Fin (N + 1 + 1) → ℝ,
          (fullPerturbedResidualGaussian p (Q *ᵥ y) +
            p.eval
              ((s * y (Fin.castSucc (Fin.last N)) + a * y (Fin.last (N + 1))) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) *
            hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) =
        (∫ y : Fin (N + 1 + 1) → ℝ,
            fullPerturbedResidualGaussian p (Q *ᵥ y) *
              hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) +
          ∫ y : Fin (N + 1 + 1) → ℝ,
            p.eval
              ((s * y (Fin.castSucc (Fin.last N)) + a * y (Fin.last (N + 1))) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
              hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1)) := by
    calc
      (∫ y : Fin (N + 1 + 1) → ℝ,
          (fullPerturbedResidualGaussian p (Q *ᵥ y) +
            p.eval
              ((s * y (Fin.castSucc (Fin.last N)) + a * y (Fin.last (N + 1))) /
                Real.sqrt (gammaNorm (fun i : Fin N =>
                  y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) *
            hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) =
          ∫ y : Fin (N + 1 + 1) → ℝ,
            (fullPerturbedResidualGaussian p (Q *ᵥ y) *
              hermiteTensorEntry y I +
              p.eval
                ((s * y (Fin.castSucc (Fin.last N)) + a * y (Fin.last (N + 1))) /
                  Real.sqrt (gammaNorm (fun i : Fin N =>
                    y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
                hermiteTensorEntry y I)
            ∂(gaussianPi (N + 1 + 1)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _ = _ := integral_add hfull hint
  calc
    (∫ x, radialPolynomialFunction p (Fin.last (N + 1)) x * hermiteTensorForm x
        (fun j => canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ
          Pi.single (I j) (1 : ℝ))
      ∂(gaussianPi (N + 1 + 1))) =
        ∫ y, (fullPerturbedResidualGaussian p
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ y) +
          p.eval
            ((Real.sqrt (1 - a ^ 2) * y (Fin.castSucc (Fin.last N)) +
                a * y (Fin.last (N + 1))) /
              Real.sqrt (gammaNorm (fun i : Fin N =>
                y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))) *
          hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1)) := hsource
    _ = (∫ y, fullPerturbedResidualGaussian p
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ y) *
        hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) +
      ∫ y, p.eval
          ((Real.sqrt (1 - a ^ 2) * y (Fin.castSucc (Fin.last N)) +
              a * y (Fin.last (N + 1))) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1)) := by
      simpa [Q, s] using hsplit
    _ = (∫ y, fullPerturbedResidualGaussian p
          (canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2)) *ᵥ y) *
        hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) +
      (Real.sqrt (1 - a ^ 2)) ^
          (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
        (∫ y, p.eval
          (y (Fin.castSucc (Fin.last N)) /
            Real.sqrt (gammaNorm (fun i : Fin N =>
              y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2))) *
          hermiteTensorEntry y I ∂(gaussianPi (N + 1 + 1))) := by
      rw [integral_canonicalResidual_intact_affine_eq_rpow_single p a hN I hI ha]

/-- Equations (20) and (21) at the level of one coefficient: the difference between the
hyperplane and full Gaussian coefficients of the radial source in the canonical frame equals
`-c_hyp - c_full + (1 - s^{|α|}) C`, where `c_hyp` and `c_full` are the hyperplane and full
residual coefficients and `C` is the coefficient of the unperturbed source. -/

theorem canonicalResidualAffineFrame_source_difference_eq_residual_add_heat
    {N k : ℕ} (p : Polynomial ℝ) (a : ℝ)
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N)
    (I : Fin k → Fin (N + 1 + 1))
    (hI : ∀ j, I j ≠ Fin.last (N + 1))
    (ha : a ^ 2 ≤ 1) :
    let l : Fin (N + 1 + 1) := Fin.last (N + 1)
    let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
      canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
    let s : ℝ := Real.sqrt (1 - a ^ 2)
    let B : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y =>
      p.eval
        (y (Fin.castSucc (Fin.last N)) /
          Real.sqrt (gammaNorm (fun i : Fin N =>
            y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
    let H : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y => hermiteTensorEntry y I
    let C : ℝ := ∫ y, B y * H y ∂(gaussianPi (N + 1 + 1))
    (∫ x, radialPolynomialFunction p l x *
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
      (∫ x, radialPolynomialFunction p l x *
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianPi (N + 1 + 1))) =
      - (∫ x, radialResidualGaussianInFrame p a Q x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
        (∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) * H y
          ∂(gaussianPi (N + 1 + 1))) +
        (1 - s ^ (Gaussian.multiDegree (canonicalResidualIntactAlpha I))) * C := by
  dsimp
  let l : Fin (N + 1 + 1) := Fin.last (N + 1)
  let Q : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ :=
    canonicalResidualAffineFrame N a (Real.sqrt (1 - a ^ 2))
  let s : ℝ := Real.sqrt (1 - a ^ 2)
  let B : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y =>
    p.eval
      (y (Fin.castSucc (Fin.last N)) /
        Real.sqrt (gammaNorm (fun i : Fin N =>
          y (Fin.castSucc (Fin.castSucc i))) ^ 2 / ((N : ℝ) + 2)))
  let H : (Fin (N + 1 + 1) → ℝ) → ℝ := fun y => hermiteTensorEntry y I
  have hs : a ^ 2 + s ^ 2 = 1 := by
    dsimp [s]
    have hnonneg : 0 ≤ 1 - a ^ 2 := by linarith
    rw [Real.sq_sqrt hnonneg]
    ring
  have hQ : IsCoIsometry Q := by
    dsimp [Q]
    exact canonicalResidualAffineFrame_isCoIsometry N a s hs
  have hBmeas : Measurable B := by
    dsimp [B]
    have hactive : Measurable
        (fun y : Fin (N + 1 + 1) → ℝ => y (Fin.castSucc (Fin.last N))) :=
      measurable_pi_apply _
    have htail : Measurable
        (fun y : Fin (N + 1 + 1) → ℝ =>
          fun i : Fin N => y (Fin.castSucc (Fin.castSucc i))) := by
      exact Measurable.of_eval (fun i => measurable_pi_apply _)
    have hrad : Measurable
        (fun y : Fin (N + 1 + 1) → ℝ =>
          gammaNorm (fun i : Fin N => y (Fin.castSucc (Fin.castSucc i)))) :=
      (measurable_gammaNorm N).comp htail
    have hden : Measurable
        (fun y : Fin (N + 1 + 1) → ℝ =>
          gammaNorm (fun i : Fin N => y (Fin.castSucc (Fin.castSucc i))) ^ 2 /
            ((N : ℝ) + 2)) :=
      (hrad.pow_const 2).div measurable_const
    exact p.continuous.measurable.comp (hactive.div hden.sqrt)
  have hHmeas : Measurable H := by
    dsimp [H]
    exact measurable_hermiteTensorEntry I
  have hBfull :
      Integrable (fun y : Fin (N + 1 + 1) → ℝ => B y * H y)
        (gaussianPi (N + 1 + 1)) := by
    simpa [B, H] using
      (integrable_canonicalResidual_intact_affine_coeff p 0 hN I (by norm_num))
  have hHlp : MemLp H 2 (gaussianPi (N + 1 + 1)) := by
    change MemLp (Gaussian.hermiteMulti (multIdx I)) 2 (gaussianPi (N + 1 + 1))
    exact Gaussian.Hermite.hermiteMulti_memLp_two_gaussianPi (multIdx I)
  have hRfull :
      Integrable
        (fun y : Fin (N + 1 + 1) → ℝ =>
          radialResidualGaussian p a y * H y)
        (gaussianPi (N + 1 + 1)) := by
    exact (memLp_two_radialResidualGaussian p a hN ha).integrable_mul hHlp
  have hBinv : ∀ x : Fin (N + 1 + 1) → ℝ,
      B (Function.update x l 0) = B x := by
    intro x
    dsimp [B, l]
    simp [Function.update_of_ne]
  have hRinv : ∀ x : Fin (N + 1 + 1) → ℝ,
      radialResidualGaussian p a (Function.update x l 0) =
        radialResidualGaussian p a x := by
    intro x
    simp [radialResidualGaussian, Function.update_of_ne, l]
  have hHupd : ∀ x : Fin (N + 1 + 1) → ℝ,
      H (Function.update x l 0) = H x := by
    intro x
    exact hermiteTensorEntry_update_axis_of_forall_ne l I hI x
  have hBaxis :
      Integrable (fun y : Fin (N + 1 + 1) → ℝ => B y * H y)
        (gaussianHyperplane (Pi.single l (1 : ℝ))) := by
    change Integrable (fun y : Fin (N + 1 + 1) → ℝ => B y * H y)
      ((gaussianPi (N + 1 + 1)).map
        (fun x => projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x))
    apply (integrable_map_measure
      ((hBmeas.mul hHmeas).aestronglyMeasurable)
      (measurable_mulVec _).aemeasurable).2
    convert hBfull using 1
    funext x
    change B (projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x) *
      H (projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x) = B x * H x
    rw [projPerpMatrix_single_mulVec, hBinv, hHupd]
  have hRaxis :
      Integrable
        (fun y : Fin (N + 1 + 1) → ℝ =>
          radialResidualGaussian p a y * H y)
        (gaussianHyperplane (Pi.single l (1 : ℝ))) := by
    change Integrable
      (fun y : Fin (N + 1 + 1) → ℝ =>
        radialResidualGaussian p a y * H y)
      ((gaussianPi (N + 1 + 1)).map
        (fun x => projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x))
    apply (integrable_map_measure
      ((measurable_radialResidualGaussian p a).mul hHmeas).aestronglyMeasurable
      (measurable_mulVec _).aemeasurable).2
    convert hRfull using 1
    funext x
    change radialResidualGaussian p a
        (projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x) *
          H (projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x) =
      radialResidualGaussian p a x * H x
    rw [projPerpMatrix_single_mulVec, hRinv, hHupd]
  have hsourceH :
      (∫ x, radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) =
        ∫ y, (B y - radialResidualGaussian p a y) * H y
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
    simpa [B, H, Q, l, s] using
      (canonicalResidualAffineFrame_hyperplane_source_eq_axis_residual
        N p a ha I)
  have hsourceF :
      (∫ x, radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianPi (N + 1 + 1))) =
        (∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) * H y
          ∂(gaussianPi (N + 1 + 1))) +
        s ^ (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
          (∫ y, B y * H y ∂(gaussianPi (N + 1 + 1))) := by
    simpa [B, H, Q, l, s] using
      (canonicalResidualAffineFrame_full_source_eq_rotated_residual_add_rpow_intact
        p a hN I hI ha)
  have hres :
      (∫ x, radialResidualGaussianInFrame p a Q x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) =
        ∫ y, radialResidualGaussian p a y * H y
          ∂(gaussianPi (N + 1 + 1)) := by
    simpa [H, Q, l] using
      (integral_rotated_radialResidual_hyperplane_coefficient_eq_gaussian
        p a hQ I hI)
  have hresAxis :
      (∫ y, radialResidualGaussian p a y * H y
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ)))) =
        ∫ y, radialResidualGaussian p a y * H y
          ∂(gaussianPi (N + 1 + 1)) := by
    simpa [H, l] using
      (integral_axis_hyperplane_coefficient_eq_gaussian_of_invariant
        (l := l) (g := radialResidualGaussian p a)
        (measurable_radialResidualGaussian p a) hRinv I hI)
  have hbase :
      (∫ y, B y * H y ∂(gaussianHyperplane (Pi.single l (1 : ℝ)))) =
        ∫ y, B y * H y ∂(gaussianPi (N + 1 + 1)) := by
    simpa [B, H, l] using
      (integral_axis_hyperplane_coefficient_eq_gaussian_of_invariant
        (l := l) (g := B) hBmeas hBinv I hI)
  have hsourceHsplit :
      (∫ x, radialPolynomialFunction p l x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) =
        (∫ y, B y * H y
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ)))) -
        (∫ y, radialResidualGaussian p a y * H y
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ)))) := by
    calc
      _ = ∫ y, (B y - radialResidualGaussian p a y) * H y
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := hsourceH
      _ = ∫ y, (B y * H y - radialResidualGaussian p a y * H y)
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ))) := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _ = _ := by
        simpa only [Pi.sub_apply] using (integral_sub hBaxis hRaxis)
  calc
    (∫ x, radialPolynomialFunction p l x *
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
      (∫ x, radialPolynomialFunction p l x *
        hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
        ∂(gaussianPi (N + 1 + 1))) =
        ((∫ y, B y * H y
          ∂(gaussianHyperplane (Pi.single l (1 : ℝ)))) -
          (∫ y, radialResidualGaussian p a y * H y
            ∂(gaussianHyperplane (Pi.single l (1 : ℝ)))) -
          ((∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) * H y
            ∂(gaussianPi (N + 1 + 1))) +
            s ^ (Gaussian.multiDegree (canonicalResidualIntactAlpha I)) *
              (∫ y, B y * H y ∂(gaussianPi (N + 1 + 1))))) := by
          rw [hsourceHsplit, hsourceF]
    _ = - (∫ x, radialResidualGaussianInFrame p a Q x *
          hermiteTensorForm x (fun j => Q *ᵥ Pi.single (I j) (1 : ℝ))
          ∂(gaussianHyperplane (Q *ᵥ Pi.single l (1 : ℝ)))) -
        (∫ y, fullPerturbedResidualGaussian p (Q *ᵥ y) * H y
          ∂(gaussianPi (N + 1 + 1))) +
        (1 - s ^ (Gaussian.multiDegree (canonicalResidualIntactAlpha I))) *
          (∫ y, B y * H y ∂(gaussianPi (N + 1 + 1))) := by
          rw [hresAxis, hres, hbase]
          ring

end

end UniqueGames.EldanMoshkovitz
