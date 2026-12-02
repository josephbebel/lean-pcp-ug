import UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion
import UniqueGames.EldanMoshkovitz.Radial.Weighted
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The arbitrary-degree diagonal trace contraction

This file proves an identity used in §6 of Eldan–Moshkovitz, *Reduction From Non-Unique Games
To Boolean Unique Games* (ECCC TR20-093). For a `0`-homogeneous `f ∈ L²(γⁿ)` and an index tuple
`I : Fin k → Fin n`, the two-slot diagonal trace of the `(k+2)`-barycenter is `-k` times the
`k`-barycenter (`sum_barycenter_cons_diag_eq_neg_mul`):

```text
∑ j : Fin n, barycenter (k + 2) f (Fin.cons j (Fin.cons j I)) = -(k : ℝ) * barycenter k f I.
```

The proof has three independent ingredients.

* **Pointwise (algebraic).**  `sum_hermiteMulti_addUnit_two` is the multivariate shadow of
  `t²·He_m = He_{m+2} + (2m+1)·He_m + m(m−1)·He_{m−2}`; summed over the coordinate it gives
  `∑ⱼ H^{(k+2)}(x)_{j,j,I} = (‖x‖² − n − 2k)·H^{(k)}(x)_I − Δ H^{(k)}(x)_I`, where the second
  term is the coordinatewise Laplacian written out as `∑ᵢ αᵢ(αᵢ−1)·H_{α−2eᵢ}`.

* **Radial (analytic).**  `integral_zeroHomogeneous_monomial_normSq_sub_eq_zero`: for a
  `0`-homogeneous `f` and *any* monomial `x^α` of degree `d`,
  `∫ f·x^α·(‖x‖² − n − d) dγ = 0`.  It generalizes the cases `d = 0, 1, 2, 3`
  proved separately; it is proved by polar decomposition and the Gamma recurrence
  `∫₀^∞ r^{q+2} e^{−r²/2} dr = (q+1)·∫₀^∞ r^q e^{−r²/2} dr`.

* **Euler transfer.**  `integral_zeroHomogeneous_normSq_sub_eq_euler`: by linearity the
  radial fact upgrades from monomials to arbitrary polynomials in the form
  `∫ f·P·(‖x‖² − n) dγ = ∫ f·(∑ᵢ xᵢ ∂ᵢ P) dγ`.  Applied to `P = H_α`, Hermite's differential
  equation `∑ᵢ xᵢ ∂ᵢ H_α = |α|·H_α + Δ H_α` turns the pointwise identity into the target.
-/

open scoped BigOperators InnerProductSpace ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Function
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz
open Gaussian

noncomputable section

variable {k n : ℕ}

/-! ## Part A — the pointwise Hermite identity -/

lemma addUnit_subUnit_of_pos (α : Fin n → ℕ) (i : Fin n) (hi : 0 < α i) :
    addUnit (n := n) (subUnit (n := n) α i) i = α := by
  funext j
  by_cases h : i = j
  · subst h
    simp [addUnit, subUnit]
    omega
  · simp [addUnit, subUnit, h]

/-- The multivariate shadow of `t²·He_m = He_{m+2} + (2m+1)·He_m + m(m−1)·He_{m−2}`. -/
lemma coord_sq_mul_hermiteMulti (α : Fin n → ℕ) (i : Fin n) (x : Fin n → ℝ) :
    x i ^ 2 * hermiteMulti (n := n) α x =
      hermiteMulti (n := n) (addUnit (n := n) (addUnit (n := n) α i) i) x
        + (2 * (α i : ℝ) + 1) * hermiteMulti (n := n) α x
        + (α i : ℝ) * ((α i : ℝ) - 1) *
            hermiteMulti (n := n) (subUnit (n := n) (subUnit (n := n) α i) i) x := by
  have h1 := coord_mul_hermiteMulti (n := n) α i x
  have h2 := coord_mul_hermiteMulti (n := n) (addUnit (n := n) α i) i x
  have hsa : subUnit (n := n) (addUnit (n := n) α i) i = α := subUnit_addUnit (n := n) α i
  have hai : (addUnit (n := n) α i) i = α i + 1 := addUnit_apply_self (n := n) α i
  rw [hsa, hai] at h2
  rcases Nat.eq_zero_or_pos (α i) with hz | hpos
  · have hsub : subUnit (n := n) α i = α := by
      funext j
      by_cases h : i = j
      · subst h; simp [subUnit, hz]
      · simp [subUnit, h]
    have hx : x i ^ 2 * hermiteMulti (n := n) α x
        = x i * (x i * hermiteMulti (n := n) α x) := by ring
    rw [hx, h1, hz]
    push_cast
    simp only [zero_mul, add_zero, mul_zero]
    rw [h2, hz]
    push_cast
    ring
  · have h3 := coord_mul_hermiteMulti (n := n) (subUnit (n := n) α i) i x
    have has : addUnit (n := n) (subUnit (n := n) α i) i = α :=
      addUnit_subUnit_of_pos (n := n) α i hpos
    have hsi : (subUnit (n := n) α i) i = α i - 1 := by simp [subUnit]
    rw [has, hsi] at h3
    have hcast : ((α i - 1 : ℕ) : ℝ) = (α i : ℝ) - 1 := by
      have := hpos
      push_cast [Nat.cast_sub (by omega : 1 ≤ α i)]
      ring
    rw [hcast] at h3
    have hx : x i ^ 2 * hermiteMulti (n := n) α x
        = x i * (x i * hermiteMulti (n := n) α x) := by ring
    rw [hx, h1, mul_add, h2, ← mul_assoc, mul_comm (x i) ((α i : ℝ)), mul_assoc, h3]
    push_cast
    ring

/-- Summing the coordinate identity over `i`: the two-slot Hermite trace. -/
lemma sum_hermiteMulti_addUnit_two (α : Fin n → ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n, hermiteMulti (n := n) (addUnit (n := n) (addUnit (n := n) α i) i) x =
      ((x ⬝ᵥ x) - (n : ℝ) - 2 * (multiDegree (n := n) α : ℝ)) * hermiteMulti (n := n) α x
        - ∑ i : Fin n, (α i : ℝ) * ((α i : ℝ) - 1) *
            hermiteMulti (n := n) (subUnit (n := n) (subUnit (n := n) α i) i) x := by
  have hsum : ∑ i : Fin n, x i ^ 2 * hermiteMulti (n := n) α x
      = (x ⬝ᵥ x) * hermiteMulti (n := n) α x := by
    rw [← Finset.sum_mul]
    congr 1
    simp only [dotProduct]
    exact Finset.sum_congr rfl (fun i _ => sq (x i))
  have hexp : ∑ i : Fin n, x i ^ 2 * hermiteMulti (n := n) α x
      = (∑ i : Fin n, hermiteMulti (n := n) (addUnit (n := n) (addUnit (n := n) α i) i) x)
        + (∑ i : Fin n, (2 * (α i : ℝ) + 1)) * hermiteMulti (n := n) α x
        + ∑ i : Fin n, (α i : ℝ) * ((α i : ℝ) - 1) *
            hermiteMulti (n := n) (subUnit (n := n) (subUnit (n := n) α i) i) x := by
    rw [Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => coord_sq_mul_hermiteMulti (n := n) α i x)
  have hcoeff : ∑ i : Fin n, (2 * (α i : ℝ) + 1)
      = 2 * (multiDegree (n := n) α : ℝ) + (n : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [multiDegree]
  rw [hsum, hcoeff] at hexp
  linarith [hexp]

/-! ## Part B — transporting to the Hermite tensor -/

lemma multIdx_cons_cons (j : Fin n) (I : Fin k → Fin n) :
    multIdx (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n)
      = addUnit (n := n) (addUnit (n := n) (multIdx I) j) j := by
  rw [multIdx_cons, multIdx_cons, addUnit_eq_add_ite, addUnit_eq_add_ite]

/-- The arbitrary-degree pointwise diagonal trace of the Hermite tensor. -/
lemma sum_hermiteTensorEntry_cons_diag_eq (x : Fin n → ℝ) (I : Fin k → Fin n) :
    ∑ j : Fin n, hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n) =
      ((x ⬝ᵥ x) - (n : ℝ) - 2 * (k : ℝ)) * hermiteTensorEntry x I
        - ∑ i : Fin n, (multIdx I i : ℝ) * ((multIdx I i : ℝ) - 1) *
            hermiteMulti (n := n)
              (subUnit (n := n) (subUnit (n := n) (multIdx I) i) i) x := by
  have hlhs : ∀ j : Fin n,
      hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n)
        = hermiteMulti (n := n)
            (addUnit (n := n) (addUnit (n := n) (multIdx I) j) j) x := by
    intro j
    rw [hermiteTensorEntry, multIdx_cons_cons]
  simp_rw [hlhs]
  rw [sum_hermiteMulti_addUnit_two (n := n) (multIdx I) x]
  rw [multiDegree_multIdx]
  rfl

/-! ## Part C — the arbitrary-degree radial cancellation -/

/-- The Gaussian radial moment recurrence `∫₀^∞ r^{q+2} e^{−r²/2} dr = (q+1)·∫₀^∞ r^q e^{−r²/2} dr`,
at arbitrary order. -/
lemma integral_gaussianRadial_step (q : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (q + 2) * Real.exp (-(x ^ 2 / 2)) =
      ((q : ℝ) + 1) * ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-(x ^ 2 / 2)) := by
  rw [integral_gaussianRadial (q + 2), integral_gaussianRadial q]
  have hrec := gaussianRadial_gamma_step (((q : ℝ) + 1) / 2) (by positivity)
  have hexp : -(((q + 2 : ℕ) : ℝ) + 1) / 2 = -(((q : ℝ) + 1) / 2 + 1) := by
    push_cast
    ring
  have hgam : (((q + 2 : ℕ) : ℝ) + 1) / 2 = ((q : ℝ) + 1) / 2 + 1 := by
    push_cast
    ring
  have hneg : (-((q : ℝ) + 1) / 2) = -(((q : ℝ) + 1) / 2) := by ring
  have htwo : 2 * (((q : ℝ) + 1) / 2) = (q : ℝ) + 1 := by ring
  rw [hneg, hexp, hgam, hrec, htwo]

/-- The same recurrence against the polar radial measure `r^{n−1} dr`. -/
lemma integral_volumeIoiPow_gaussian_step (hn : 0 < n) (d : ℕ) :
    ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (d + 2) * Real.exp (-(r.1 ^ 2 / 2))
        ∂Measure.volumeIoiPow (n - 1) =
      ((n : ℝ) + (d : ℝ)) *
        ∫ r : Set.Ioi (0 : ℝ), r.1 ^ d * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1) := by
  have hleft :
      (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (d + 2) * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1)) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ (n - 1 + d + 2) * Real.exp (-(x ^ 2 / 2)) := by
    rw [integral_volumeIoiPow (n - 1) (fun x : ℝ => x ^ (d + 2) * Real.exp (-(x ^ 2 / 2)))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change x ^ (n - 1) * (x ^ (d + 2) * Real.exp (-(x ^ 2 / 2))) = _
    rw [← mul_assoc, ← pow_add]
    rfl
  have hright :
      (∫ r : Set.Ioi (0 : ℝ), r.1 ^ d * Real.exp (-(r.1 ^ 2 / 2))
          ∂Measure.volumeIoiPow (n - 1)) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ (n - 1 + d) * Real.exp (-(x ^ 2 / 2)) := by
    rw [integral_volumeIoiPow (n - 1) (fun x : ℝ => x ^ d * Real.exp (-(x ^ 2 / 2)))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change x ^ (n - 1) * (x ^ d * Real.exp (-(x ^ 2 / 2))) = _
    rw [← mul_assoc, ← pow_add]
  rw [hleft, hright, integral_gaussianRadial_step (n - 1 + d)]
  congr 1
  have h : n - 1 + d + 1 = n + d := by omega
  calc ((n - 1 + d : ℕ) : ℝ) + 1 = ((n - 1 + d + 1 : ℕ) : ℝ) := by push_cast; ring
    _ = ((n + d : ℕ) : ℝ) := by rw [h]
    _ = (n : ℝ) + (d : ℝ) := by push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The arbitrary-degree radial cancellation.**  For a `0`-homogeneous `f` and any monomial
`x^α` of degree `d = |α|`, `∫ f·x^α·(‖x‖² − n − d) dγ = 0`.

Its instances at `d = 0, 1, 2, 3` are, respectively,
`integral_zeroHomogeneous_normSq_sub_gaussian_eq_zero`, `integral_coord_dot_gaussian_eq`,
the diagonal input of `sum_barycenter_four_diagIndex_eq_neg_two_barycenter_two`, and
`integral_zeroHomogeneous_three_coord_normSq_sub_gaussian_eq_zero`. -/
theorem integral_zeroHomogeneous_monomial_normSq_sub_eq_zero (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (α : Fin n → ℕ) :
    ∫ x, f x * (∏ i : Fin n, x i ^ α i) *
        ((x ⬝ᵥ x) - (n : ℝ) - (multiDegree (n := n) α : ℝ))
      ∂(_root_.gaussianPi n) = 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set d : ℕ := multiDegree (n := n) α with hd
  let q : MvPolynomial (Fin n) ℝ :=
    (∏ i : Fin n, MvPolynomial.X i ^ α i) *
      ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
        MvPolynomial.C ((n : ℝ) + (d : ℝ)))
  have hpoly : MemLp (fun x : Fin n → ℝ =>
      (∏ i : Fin n, x i ^ α i) * ((x ⬝ᵥ x) - (n : ℝ) - (d : ℝ))) 2
      (_root_.gaussianPi n) := by
    have hp : MemLp (mvEval q) 2 (_root_.gaussianPi n) := memLp_mvEval q
    convert hp using 1
    funext x
    show _ = MvPolynomial.eval x q
    simp only [q, map_mul, map_prod, map_pow, MvPolynomial.eval_X, map_sub, map_sum,
      MvPolynomial.eval_C, dotProduct]
    ring
  let g : (Fin n → ℝ) → ℝ :=
    fun x => f x * (∏ i : Fin n, x i ^ α i) * ((x ⬝ᵥ x) - (n : ℝ) - (d : ℝ))
  have hg : Integrable g (_root_.gaussianPi n) := by
    apply (hf.integrable_mul hpoly).congr
    filter_upwards [] with x
    dsimp [g]
    ring
  have hgd := integrable_gaussian_density_of_integrable hg
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    g y.ofLp * (C * Real.exp (-(‖y‖ ^ 2 / 2)))
  have hG : Integrable G (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    change Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2))))
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
    exact integrable_density_to_euclidean (g := g) hgd
  have hgauss :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ x, g x * ∏ r : Fin n, gaussianPDFReal 0 1 (x r) := by
    change (∫ y : EuclideanSpace ℝ (Fin n),
      g y.ofLp * ((Real.sqrt (2 * Real.pi))⁻¹ ^ n *
        Real.exp (-(‖y‖ ^ 2 / 2)))) = _
    exact integral_density_to_euclidean (g := g) hgd
  have hpolar :
      (∫ y : EuclideanSpace ℝ (Fin n), G y) =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)
            ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    simpa only [finrank_euclideanSpace_fin] using
      (polar_integral_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hG)
  have hradial :
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r : Set.Ioi (0 : ℝ), G (r.1 • (u : EuclideanSpace ℝ (Fin n)))
            ∂Measure.volumeIoiPow (n - 1)) = 0 := by
    intro u
    let a : ℝ := f u.1.ofLp * ∏ i : Fin n, u.1.ofLp i ^ α i
    have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.property
    have hdu : u.1.ofLp ⬝ᵥ u.1.ofLp = 1 := by
      calc
        u.1.ofLp ⬝ᵥ u.1.ofLp = ∑ r : Fin n, u.1.ofLp r ^ 2 := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl (fun r _ => (sq (u.1.ofLp r)).symm)
        _ = ‖(u : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
        _ = 1 := by rw [hu]; norm_num
    have hdot (r : ℝ) : (r • u.1.ofLp) ⬝ᵥ (r • u.1.ofLp) = r ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, hdu]
      simp [smul_eq_mul, pow_two]
    have hprod (r : ℝ) :
        ∏ i : Fin n, (r • u.1.ofLp : Fin n → ℝ) i ^ α i
          = r ^ d * ∏ i : Fin n, u.1.ofLp i ^ α i := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    have hgray (r : ℝ) (hr : 0 < r) :
        g (r • u.1.ofLp) = a * (r ^ (d + 2) - ((n : ℝ) + (d : ℝ)) * r ^ d) := by
      show f (r • u.1.ofLp) * (∏ i : Fin n, (r • u.1.ofLp : Fin n → ℝ) i ^ α i) *
        (((r • u.1.ofLp) ⬝ᵥ (r • u.1.ofLp)) - (n : ℝ) - (d : ℝ)) = _
      rw [hhom r hr u.1.ofLp, hprod r, hdot r]
      dsimp [a]
      ring
    have hrad (r : Set.Ioi (0 : ℝ)) :
        G (r.1 • (u : EuclideanSpace ℝ (Fin n))) =
          a * C * (r.1 ^ (d + 2) * Real.exp (-(r.1 ^ 2 / 2)) -
            ((n : ℝ) + (d : ℝ)) * (r.1 ^ d * Real.exp (-(r.1 ^ 2 / 2)))) := by
      show g ((r.1 • (u : EuclideanSpace ℝ (Fin n))).ofLp) *
        (C * Real.exp (-(‖r.1 • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2))) = _
      have h1 : ((r.1 • (u : EuclideanSpace ℝ (Fin n))).ofLp) = r.1 • u.1.ofLp := rfl
      rw [h1, hgray r.1 r.2, norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hu]
      ring_nf
    rw [show (fun r : Set.Ioi (0 : ℝ) =>
        G (r.1 • (u : EuclideanSpace ℝ (Fin n)))) =
        (fun r : Set.Ioi (0 : ℝ) =>
          a * C * (r.1 ^ (d + 2) * Real.exp (-(r.1 ^ 2 / 2)) -
            ((n : ℝ) + (d : ℝ)) * (r.1 ^ d * Real.exp (-(r.1 ^ 2 / 2))))) by
      funext r
      exact hrad r]
    rw [integral_const_mul]
    have hint2 := integrable_gaussian_radial_pow (n := n) (q := d + 2)
    have hint0 := integrable_gaussian_radial_pow (n := n) (q := d)
    have hint0c : Integrable (fun r : Set.Ioi (0 : ℝ) =>
        ((n : ℝ) + (d : ℝ)) * (r.1 ^ d * Real.exp (-(r.1 ^ 2 / 2))))
        (Measure.volumeIoiPow (n - 1)) := hint0.const_mul _
    rw [integral_sub hint2 hint0c, integral_const_mul,
      integral_volumeIoiPow_gaussian_step (n := n) hn d]
    ring
  have hzeroE : (∫ y : EuclideanSpace ℝ (Fin n), G y) = 0 := by
    rw [hpolar, integral_congr_ae (Filter.Eventually.of_forall hradial)]
    simp
  change (∫ x, g x ∂(_root_.gaussianPi n)) = 0
  calc
    ∫ x, g x ∂(_root_.gaussianPi n) =
        ∫ x, g x * ∏ r : Fin n, gaussianPDFReal 0 1 (x r) :=
      integral_gaussian_density g
    _ = ∫ y : EuclideanSpace ℝ (Fin n), G y := hgauss.symm
    _ = 0 := hzeroE

/-! ## Part D — Euler transfer from monomials to arbitrary polynomials -/

/-- The Euler operator `P ↦ ∑ᵢ Xᵢ·∂ᵢP`. -/
def eulerOp (P : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i P

lemma eulerOp_add (P Q : MvPolynomial (Fin n) ℝ) :
    eulerOp (P + Q) = eulerOp P + eulerOp Q := by
  simp only [eulerOp, map_add, mul_add]
  rw [Finset.sum_add_distrib]

lemma eulerOp_monomial (u : Fin n →₀ ℕ) (c : ℝ) :
    eulerOp (MvPolynomial.monomial u c) = u.degree • MvPolynomial.monomial u c :=
  MvPolynomial.IsHomogeneous.sum_X_mul_pderiv (MvPolynomial.isHomogeneous_monomial c rfl)

lemma mvEval_monomial_eq (u : Fin n →₀ ℕ) (c : ℝ) (x : Fin n → ℝ) :
    mvEval (MvPolynomial.monomial u c) x = c * ∏ i : Fin n, x i ^ u i := by
  show MvPolynomial.eval x (MvPolynomial.monomial u c) = _
  rw [MvPolynomial.eval_monomial]
  congr 1
  exact Finsupp.prod_fintype u (fun i k => x i ^ k) (fun i => pow_zero (x i))

lemma mvEval_add_eq (P Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    mvEval (P + Q) x = mvEval P x + mvEval Q x := by
  show MvPolynomial.eval x (P + Q) = _
  rw [map_add]
  rfl

/-- **Euler transfer.**  For a `0`-homogeneous `f` the radial cancellation upgrades from monomials
to arbitrary polynomials: multiplication by `‖x‖² − n` acts, under `∫ f · − dγ`, as the Euler
degree operator. -/
theorem integral_zeroHomogeneous_normSq_sub_eq_euler (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (P : MvPolynomial (Fin n) ℝ) :
    ∫ x, f x * mvEval P x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n) =
      ∫ x, f x * mvEval (eulerOp P) x ∂(_root_.gaussianPi n) := by
  have hintPlain : ∀ Q : MvPolynomial (Fin n) ℝ,
      Integrable (fun x : Fin n → ℝ => f x * mvEval Q x) (_root_.gaussianPi n) :=
    fun Q => hf.integrable_mul (memLp_mvEval Q)
  have hint : ∀ Q : MvPolynomial (Fin n) ℝ,
      Integrable (fun x : Fin n → ℝ => f x * mvEval Q x * ((x ⬝ᵥ x) - (n : ℝ)))
        (_root_.gaussianPi n) := by
    intro Q
    refine (hintPlain (Q * ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
      MvPolynomial.C (n : ℝ)))).congr ?_
    filter_upwards [] with x
    show f x * MvPolynomial.eval x (Q * _) = f x * mvEval Q x * ((x ⬝ᵥ x) - (n : ℝ))
    simp only [map_mul, map_sub, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
      dotProduct, mvEval]
    ring
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    have hzero := integral_zeroHomogeneous_monomial_normSq_sub_eq_zero (n := n) hn hf hhom
      (fun i => u i)
    have hdeg : (multiDegree (n := n) (fun i => u i) : ℝ) = ((u.degree : ℕ) : ℝ) := by
      rw [Finsupp.degree_eq_sum u]
      rfl
    rw [hdeg] at hzero
    let Qm : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, MvPolynomial.X i ^ u i
    have hQm : ∀ x : Fin n → ℝ, mvEval Qm x = ∏ i : Fin n, x i ^ u i := by
      intro x
      show MvPolynomial.eval x Qm = _
      simp [Qm]
    have hmono : Integrable (fun x : Fin n → ℝ => f x * (∏ i : Fin n, x i ^ u i))
        (_root_.gaussianPi n) := by
      refine (hintPlain Qm).congr ?_
      filter_upwards [] with x
      rw [hQm x]
    have hmononorm : Integrable (fun x : Fin n → ℝ =>
        f x * (∏ i : Fin n, x i ^ u i) * ((x ⬝ᵥ x) - (n : ℝ))) (_root_.gaussianPi n) := by
      refine (hint Qm).congr ?_
      filter_upwards [] with x
      rw [hQm x]
    have hkey :
        ∫ x, f x * (∏ i : Fin n, x i ^ u i) * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n)
          = ((u.degree : ℕ) : ℝ) *
              ∫ x, f x * (∏ i : Fin n, x i ^ u i) ∂(_root_.gaussianPi n) := by
      have hsub : (fun x : Fin n → ℝ =>
          f x * (∏ i : Fin n, x i ^ u i) * ((x ⬝ᵥ x) - (n : ℝ) - ((u.degree : ℕ) : ℝ)))
            = fun x : Fin n → ℝ =>
              f x * (∏ i : Fin n, x i ^ u i) * ((x ⬝ᵥ x) - (n : ℝ))
                - ((u.degree : ℕ) : ℝ) * (f x * (∏ i : Fin n, x i ^ u i)) := by
        funext x
        ring
      rw [hsub, integral_sub hmononorm (hmono.const_mul _), integral_const_mul] at hzero
      linarith
    have hev2 : ∀ x : Fin n → ℝ,
        mvEval (eulerOp (MvPolynomial.monomial u c)) x
          = ((u.degree : ℕ) : ℝ) * (c * ∏ i : Fin n, x i ^ u i) := by
      intro x
      rw [eulerOp_monomial]
      show MvPolynomial.eval x (u.degree • MvPolynomial.monomial u c) = _
      rw [map_nsmul, nsmul_eq_mul]
      congr 1
      exact mvEval_monomial_eq u c x
    calc
      ∫ x, f x * mvEval (MvPolynomial.monomial u c) x * ((x ⬝ᵥ x) - (n : ℝ))
          ∂(_root_.gaussianPi n)
          = ∫ x, c * (f x * (∏ i : Fin n, x i ^ u i) * ((x ⬝ᵥ x) - (n : ℝ)))
              ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [mvEval_monomial_eq u c x]
        ring
      _ = c * ∫ x, f x * (∏ i : Fin n, x i ^ u i) * ((x ⬝ᵥ x) - (n : ℝ))
              ∂(_root_.gaussianPi n) := integral_const_mul _ _
      _ = (((u.degree : ℕ) : ℝ) * c) *
            ∫ x, f x * (∏ i : Fin n, x i ^ u i) ∂(_root_.gaussianPi n) := by
        rw [hkey]; ring
      _ = ∫ x, (((u.degree : ℕ) : ℝ) * c) * (f x * (∏ i : Fin n, x i ^ u i))
              ∂(_root_.gaussianPi n) := (integral_const_mul _ _).symm
      _ = ∫ x, f x * mvEval (eulerOp (MvPolynomial.monomial u c)) x
              ∂(_root_.gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hev2 x]
        ring
  | add P Q hP hQ =>
    rw [eulerOp_add]
    have hL :
        ∫ x, f x * mvEval (P + Q) x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n)
          = (∫ x, f x * mvEval P x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n))
            + ∫ x, f x * mvEval Q x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n) := by
      rw [← integral_add (hint P) (hint Q)]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [mvEval_add_eq P Q x]
      ring
    have hR :
        ∫ x, f x * mvEval (eulerOp P + eulerOp Q) x ∂(_root_.gaussianPi n)
          = (∫ x, f x * mvEval (eulerOp P) x ∂(_root_.gaussianPi n))
            + ∫ x, f x * mvEval (eulerOp Q) x ∂(_root_.gaussianPi n) := by
      rw [← integral_add (hintPlain (eulerOp P)) (hintPlain (eulerOp Q))]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [mvEval_add_eq (eulerOp P) (eulerOp Q) x]
      ring
    rw [hL, hR, hP, hQ]

/-! ## Part E — Hermite's differential equation for the Euler operator -/

lemma algebraMap_int_mvPolynomial (a : ℤ) :
    algebraMap ℤ (MvPolynomial (Fin n) ℝ) a = MvPolynomial.C ((a : ℝ)) := by
  rw [IsScalarTower.algebraMap_apply ℤ ℝ (MvPolynomial (Fin n) ℝ)]
  simp [MvPolynomial.algebraMap_eq]

/-- `∂ᵢ` commutes with substituting `Xᵢ` into a univariate polynomial. -/
lemma pderiv_polyAeval_X (i : Fin n) (P : Polynomial ℤ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) P)
      = Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
          (Polynomial.derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      algebraMap_int_mvPolynomial, algebraMap_int_mvPolynomial, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    push_cast
    simp only [MvPolynomial.C_mul, MvPolynomial.C_eq_coe_nat]
    ring

/-- `∂ᵢ` annihilates a univariate polynomial in another variable. -/
lemma pderiv_polyAeval_X_of_ne {i j : Fin n} (hij : j ≠ i) (P : Polynomial ℤ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) P)
      = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, algebraMap_int_mvPolynomial, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hij]
    simp

/-- The polynomial form of `xᵢ·H_α = H_{α+eᵢ} + αᵢ·H_{α−eᵢ}`. -/
lemma X_mul_hermiteMv (α : Fin n → ℕ) (i : Fin n) :
    MvPolynomial.X i * hermiteMv (n := n) α
      = hermiteMv (n := n) (addUnit (n := n) α i)
        + (α i : ℝ) • hermiteMv (n := n) (subUnit (n := n) α i) := by
  apply MvPolynomial.funext
  intro x
  have heval : ∀ β : Fin n → ℕ,
      MvPolynomial.eval x (hermiteMv (n := n) β) = hermiteMulti (n := n) β x :=
    fun β => congrFun (mvEval_hermiteMv (n := n) β) x
  rw [map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.smul_eval, heval, heval, heval]
  exact coord_mul_hermiteMulti (n := n) α i x

lemma pderiv_hermiteMv (α : Fin n → ℕ) (i : Fin n) :
    MvPolynomial.pderiv i (hermiteMv (n := n) α)
      = (α i : ℝ) • hermiteMv (n := n) (subUnit (n := n) α i) := by
  classical
  set φ : Fin n → MvPolynomial (Fin n) ℝ := fun j =>
    Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)
      (Polynomial.hermite (α j)) with hφ
  set R : MvPolynomial (Fin n) ℝ := ∏ j ∈ Finset.univ.erase i, φ j with hR
  have hprod : hermiteMv (n := n) α = φ i * R := by
    rw [hermiteMv, hR, hφ]
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hprodAdd : hermiteMv (n := n) (addUnit (n := n) α i)
      = Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
          (Polynomial.hermite (α i + 1)) * R := by
    rw [hermiteMv, hR, hφ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [addUnit]
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hij : i ≠ j := Ne.symm (Finset.mem_erase.1 hj).1
      simp [addUnit, hij]
  have hRzero : MvPolynomial.pderiv i R = 0 := by
    rw [hR]
    refine Finset.prod_induction _ (fun p => MvPolynomial.pderiv i p = 0) ?_ ?_ ?_
    · intro p q hp hq
      rw [MvPolynomial.pderiv_mul, hp, hq]
      simp
    · exact MvPolynomial.pderiv_one
    · intro j hj
      exact pderiv_polyAeval_X_of_ne (Finset.mem_erase.1 hj).1 _
  have hderiv : Polynomial.derivative (Polynomial.hermite (α i))
      = Polynomial.X * Polynomial.hermite (α i) - Polynomial.hermite (α i + 1) := by
    rw [Polynomial.hermite_succ]
    ring
  have hφderiv : MvPolynomial.pderiv i (φ i)
      = MvPolynomial.X i * φ i -
        Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
          (Polynomial.hermite (α i + 1)) := by
    rw [hφ]
    rw [pderiv_polyAeval_X i (Polynomial.hermite (α i)), hderiv]
    simp
  have hmain : MvPolynomial.pderiv i (hermiteMv (n := n) α)
      = MvPolynomial.X i * hermiteMv (n := n) α
        - hermiteMv (n := n) (addUnit (n := n) α i) := by
    rw [hprod, MvPolynomial.pderiv_mul, hRzero, hφderiv, hprodAdd]
    ring
  rw [hmain, X_mul_hermiteMv (n := n) α i]
  ring

lemma X_mul_smul_hermiteMv_subUnit (α : Fin n → ℕ) (i : Fin n) :
    MvPolynomial.X i * ((α i : ℝ) • hermiteMv (n := n) (subUnit (n := n) α i))
      = (α i : ℝ) • hermiteMv (n := n) α
        + ((α i : ℝ) * ((α i : ℝ) - 1)) •
            hermiteMv (n := n) (subUnit (n := n) (subUnit (n := n) α i) i) := by
  rcases Nat.eq_zero_or_pos (α i) with hz | hpos
  · rw [hz]
    simp
  · rw [mul_smul_comm, X_mul_hermiteMv (n := n) (subUnit (n := n) α i) i,
      addUnit_subUnit_of_pos (n := n) α i hpos]
    have hsi : (subUnit (n := n) α i) i = α i - 1 := by simp [subUnit]
    rw [hsi]
    have hcast : ((α i - 1 : ℕ) : ℝ) = (α i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ α i)]
      norm_num
    rw [hcast, smul_add, smul_smul]

/-- **Hermite's differential equation**, in Euler-operator form:
`∑ᵢ xᵢ ∂ᵢ H_α = |α|·H_α + Δ H_α`, with the Laplacian written out coordinatewise. -/
lemma eulerOp_hermiteMv (α : Fin n → ℕ) :
    eulerOp (hermiteMv (n := n) α)
      = (multiDegree (n := n) α : ℝ) • hermiteMv (n := n) α
        + ∑ i : Fin n, ((α i : ℝ) * ((α i : ℝ) - 1)) •
            hermiteMv (n := n) (subUnit (n := n) (subUnit (n := n) α i) i) := by
  rw [eulerOp]
  simp_rw [pderiv_hermiteMv, X_mul_smul_hermiteMv_subUnit]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  simp [multiDegree]

/-! ## Part F — assembling the diagonal trace contraction -/

lemma memLp_hermiteMulti (β : Fin n → ℕ) :
    MemLp (hermiteMulti (n := n) β) 2 (_root_.gaussianPi n) := by
  have h := memLp_mvEval (hermiteMv (n := n) β)
  rwa [mvEval_hermiteMv] at h

lemma eval_hermiteMv_eq (β : Fin n → ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (hermiteMv (n := n) β) = hermiteMulti (n := n) β x :=
  congrFun (mvEval_hermiteMv (n := n) β) x

/-- The Euler transfer, specialized to a Hermite polynomial: multiplication by `‖x‖² − n` costs
the degree plus the Laplacian. -/
lemma integral_hermiteMulti_normSq_sub_eq (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (α : Fin n → ℕ) :
    ∫ x, f x * hermiteMulti (n := n) α x * ((x ⬝ᵥ x) - (n : ℝ)) ∂(_root_.gaussianPi n)
      = (multiDegree (n := n) α : ℝ) *
          (∫ x, f x * hermiteMulti (n := n) α x ∂(_root_.gaussianPi n))
        + ∑ i : Fin n, ((α i : ℝ) * ((α i : ℝ) - 1)) *
            ∫ x, f x * hermiteMulti (n := n)
              (subUnit (n := n) (subUnit (n := n) α i) i) x ∂(_root_.gaussianPi n) := by
  have hint : ∀ β : Fin n → ℕ,
      Integrable (fun x : Fin n → ℝ => f x * hermiteMulti (n := n) β x)
        (_root_.gaussianPi n) := fun β => hf.integrable_mul (memLp_hermiteMulti β)
  have hkey := integral_zeroHomogeneous_normSq_sub_eq_euler (n := n) hn hf hhom
    (hermiteMv (n := n) α)
  have hevalR : ∀ x : Fin n → ℝ,
      f x * mvEval (eulerOp (hermiteMv (n := n) α)) x
        = (multiDegree (n := n) α : ℝ) * (f x * hermiteMulti (n := n) α x)
          + ∑ i : Fin n, ((α i : ℝ) * ((α i : ℝ) - 1)) *
              (f x * hermiteMulti (n := n)
                (subUnit (n := n) (subUnit (n := n) α i) i) x) := by
    intro x
    show f x * MvPolynomial.eval x (eulerOp (hermiteMv (n := n) α)) = _
    rw [eulerOp_hermiteMv (n := n) α, map_add, MvPolynomial.smul_eval, map_sum,
      eval_hermiteMv_eq, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [MvPolynomial.smul_eval, eval_hermiteMv_eq]
      ring
  have hL :
      (∫ x, f x * mvEval (hermiteMv (n := n) α) x * ((x ⬝ᵥ x) - (n : ℝ))
          ∂(_root_.gaussianPi n))
        = ∫ x, f x * hermiteMulti (n := n) α x * ((x ⬝ᵥ x) - (n : ℝ))
            ∂(_root_.gaussianPi n) := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show mvEval (hermiteMv (n := n) α) x = hermiteMulti (n := n) α x from
      eval_hermiteMv_eq α x]
  have hR :
      (∫ x, f x * mvEval (eulerOp (hermiteMv (n := n) α)) x ∂(_root_.gaussianPi n))
        = (multiDegree (n := n) α : ℝ) *
            (∫ x, f x * hermiteMulti (n := n) α x ∂(_root_.gaussianPi n))
          + ∑ i : Fin n, ((α i : ℝ) * ((α i : ℝ) - 1)) *
              ∫ x, f x * hermiteMulti (n := n)
                (subUnit (n := n) (subUnit (n := n) α i) i) x ∂(_root_.gaussianPi n) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hevalR),
      integral_add ((hint α).const_mul _)
        (integrable_finsetSum _ (fun i _ => (hint _).const_mul _)),
      integral_const_mul,
      integral_finsetSum _ (fun i _ => (hint _).const_mul _)]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
  rw [← hL, hkey, hR]

/-- **The diagonal trace contraction** (Eldan–Moshkovitz, §6). For a `0`-homogeneous
`f ∈ L²(γⁿ)` with `n > 0` and any `I : Fin k → Fin n`, contracting the first two slots of the
`(k+2)`-barycenter along the diagonal gives `−k` times the `k`-barycenter at `I`. -/
theorem sum_barycenter_cons_diag_eq_neg_mul (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f) (I : Fin k → Fin n) :
    ∑ j : Fin n, barycenter (k + 2) f (Fin.cons j (Fin.cons j I)) =
      -(k : ℝ) * barycenter k f I := by
  have hint : ∀ β : Fin n → ℕ,
      Integrable (fun x : Fin n → ℝ => f x * hermiteMulti (n := n) β x)
        (_root_.gaussianPi n) := fun β => hf.integrable_mul (memLp_hermiteMulti β)
  have h1 : ∑ j : Fin n, barycenter (k + 2) f (Fin.cons j (Fin.cons j I))
      = ∫ x, f x * (∑ j : Fin n,
          hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n))
          ∂(_root_.gaussianPi n) := by
    have hswap :
        (∫ x, (∑ j : Fin n, f x *
            hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n))
            ∂(_root_.gaussianPi n))
          = ∑ j : Fin n, ∫ x, f x *
              hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n)
              ∂(_root_.gaussianPi n) :=
      integral_finsetSum _ (fun j _ =>
        hint (multIdx (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n)))
    have hpt :
        (∫ x, (∑ j : Fin n, f x *
            hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n))
            ∂(_root_.gaussianPi n))
          = ∫ x, f x * (∑ j : Fin n,
              hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n))
              ∂(_root_.gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Finset.mul_sum]
    rw [← hpt, hswap]
    rfl
  have h2 : ∀ x : Fin n → ℝ,
      f x * (∑ j : Fin n,
          hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n))
        = (f x * hermiteMulti (n := n) (multIdx I) x * ((x ⬝ᵥ x) - (n : ℝ))
            - 2 * (k : ℝ) * (f x * hermiteMulti (n := n) (multIdx I) x))
          - ∑ i : Fin n, ((multIdx I i : ℝ) * ((multIdx I i : ℝ) - 1)) *
              (f x * hermiteMulti (n := n)
                (subUnit (n := n) (subUnit (n := n) (multIdx I) i) i) x) := by
    intro x
    rw [sum_hermiteTensorEntry_cons_diag_eq x I]
    have hti : hermiteTensorEntry x I = hermiteMulti (n := n) (multIdx I) x := rfl
    rw [hti, mul_sub, Finset.mul_sum]
    rw [show (∑ i : Fin n, f x * (((multIdx I i : ℝ) * ((multIdx I i : ℝ) - 1)) *
          hermiteMulti (n := n)
            (subUnit (n := n) (subUnit (n := n) (multIdx I) i) i) x))
        = ∑ i : Fin n, ((multIdx I i : ℝ) * ((multIdx I i : ℝ) - 1)) *
            (f x * hermiteMulti (n := n)
              (subUnit (n := n) (subUnit (n := n) (multIdx I) i) i) x) from
      Finset.sum_congr rfl (fun i _ => by ring)]
    ring
  have hA : Integrable (fun x : Fin n → ℝ =>
      f x * hermiteMulti (n := n) (multIdx I) x * ((x ⬝ᵥ x) - (n : ℝ)))
      (_root_.gaussianPi n) := by
    refine (hf.integrable_mul (memLp_mvEval (hermiteMv (n := n) (multIdx I) *
      ((∑ r : Fin n, MvPolynomial.X r * MvPolynomial.X r) -
        MvPolynomial.C (n : ℝ))))).congr ?_
    filter_upwards [] with x
    show f x * MvPolynomial.eval x (hermiteMv (n := n) (multIdx I) * _) = _
    rw [map_mul, eval_hermiteMv_eq]
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      dotProduct]
    ring
  have hB : Integrable (fun x : Fin n → ℝ =>
      2 * (k : ℝ) * (f x * hermiteMulti (n := n) (multIdx I) x))
      (_root_.gaussianPi n) := (hint _).const_mul _
  have hC : Integrable (fun x : Fin n → ℝ =>
      ∑ i : Fin n, ((multIdx I i : ℝ) * ((multIdx I i : ℝ) - 1)) *
        (f x * hermiteMulti (n := n)
          (subUnit (n := n) (subUnit (n := n) (multIdx I) i) i) x))
      (_root_.gaussianPi n) :=
    integrable_finsetSum _ (fun i _ => (hint _).const_mul _)
  have h3 :
      (∫ x, f x * (∑ j : Fin n,
          hermiteTensorEntry x (Fin.cons j (Fin.cons j I) : Fin (k + 2) → Fin n))
          ∂(_root_.gaussianPi n))
        = ((∫ x, f x * hermiteMulti (n := n) (multIdx I) x * ((x ⬝ᵥ x) - (n : ℝ))
              ∂(_root_.gaussianPi n))
            - 2 * (k : ℝ) *
                ∫ x, f x * hermiteMulti (n := n) (multIdx I) x ∂(_root_.gaussianPi n))
          - ∑ i : Fin n, ((multIdx I i : ℝ) * ((multIdx I i : ℝ) - 1)) *
              ∫ x, f x * hermiteMulti (n := n)
                (subUnit (n := n) (subUnit (n := n) (multIdx I) i) i) x
                ∂(_root_.gaussianPi n) := by
    have hAB : Integrable (fun x : Fin n → ℝ =>
        f x * hermiteMulti (n := n) (multIdx I) x * ((x ⬝ᵥ x) - (n : ℝ))
          - 2 * (k : ℝ) * (f x * hermiteMulti (n := n) (multIdx I) x))
        (_root_.gaussianPi n) := hA.sub hB
    rw [integral_congr_ae (Filter.Eventually.of_forall h2),
      integral_sub hAB hC, integral_sub hA hB, integral_const_mul,
      integral_finsetSum _ (fun i _ => (hint _).const_mul _)]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => integral_const_mul _ _)
  have hkey := integral_hermiteMulti_normSq_sub_eq (n := n) hn hf hhom (multIdx I)
  rw [multiDegree_multIdx] at hkey
  have hb : barycenter k f I
      = ∫ x, f x * hermiteMulti (n := n) (multIdx I) x ∂(_root_.gaussianPi n) := rfl
  rw [h1, h3, hkey, hb]
  ring

end

end UniqueGames.EldanMoshkovitz
