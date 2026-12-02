import UniqueGames.EldanMoshkovitz.Radial.FrameAggregate

/-!
# The ambient norm of the radial source

The bound `exists_lintegral_levelDefectSq_radial_le_of_natDegree_le` for the radial model
`f(x) = p(x_l √n / |x|)` of §6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean
Unique Games*, still contains the ambient Gaussian norm of `f = radialPolynomialFunction p l`.
This file compares that norm with the one-dimensional Gaussian norm of `p`.

* `integrable_and_integral_radial_middle_coordinate_pow_le`: writing the Gaussian on `ℝ^(N+2)`
  as a product, the even moments of the scaled radial coordinate are at most
  `6^q · 𝔼 (1 + |g|)^(2q)`, by the scaled radial argument bound `integral_radialArg_pow_le`.
* `exists_norm_sq_radialPolynomialFunction_le_of_natDegree_le`: for `deg p ≤ D`,
  `‖f‖² ≤ C ‖p‖²_γ` with `C` depending only on `D`; the proof bounds `p` by its absolute
  coefficient sum, and a rotation moves the axis `l` to the coordinate treated above.
* `exists_lintegral_levelDefectSq_radial_le_of_natDegree_le_of_polynomialGaussianL2`: the
  resulting level-defect bound `C ‖p‖²_γ / (N + 2)²`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The full radial coordinate moment -/

/-- For `4q + 1 ≤ N`, the function `x ↦ (x_m √(N + 2) / |x|)^(2q)` on `ℝ^(N+2)`, with `m` the
second-to-last coordinate, is Gaussian-integrable and its integral is at most
`6^q · oneAddAbsMoment (2q)`. -/
theorem integrable_and_integral_radial_middle_coordinate_pow_le
    {N q : ℕ} (hN : 4 * q + 1 ≤ N) :
    Integrable
      (fun x : Fin (N + 1 + 1) → ℝ =>
        (x (Fin.castSucc (Fin.last N)) * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (x ⬝ᵥ x)) ^ (2 * q))
      (gaussianPi (N + 1 + 1)) ∧
    ∫ x : Fin (N + 1 + 1) → ℝ,
        (x (Fin.castSucc (Fin.last N)) * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (x ⬝ᵥ x)) ^ (2 * q)
        ∂(gaussianPi (N + 1 + 1)) ≤
      6 ^ q * oneAddAbsMoment (2 * q) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let μN : Measure (Fin N → ℝ) := _root_.gaussianPi N
  let φ : ((ℝ × (Fin N → ℝ)) × ℝ) → (Fin (N + 1 + 1) → ℝ) :=
    fun z => (Gaussian.splitLast (N + 1)).symm
      ((Gaussian.splitLast N).symm (z.1.2, z.1.1), z.2)
  have hid : MeasurePreserving (id : ℝ → ℝ) γ γ :=
    MeasureTheory.MeasurePreserving.id γ
  have hs1 : MeasurePreserving Prod.swap (γ.prod μN) (μN.prod γ) :=
    MeasureTheory.Measure.measurePreserving_swap
  have hinner : MeasurePreserving (Gaussian.splitLast N).symm
      (μN.prod γ) (_root_.gaussianPi (N + 1)) := by
    refine ⟨(Gaussian.splitLast N).symm.measurable, ?_⟩
    simpa [μN, γ] using Gaussian.gaussianPi_map_splitLast_symm N
  have houter : MeasurePreserving (Gaussian.splitLast (N + 1)).symm
      ((_root_.gaussianPi (N + 1)).prod γ)
      (_root_.gaussianPi (N + 1 + 1)) := by
    refine ⟨(Gaussian.splitLast (N + 1)).symm.measurable, ?_⟩
    simpa [γ] using Gaussian.gaussianPi_map_splitLast_symm (N + 1)
  have hfirst : MeasurePreserving
      (Prod.map Prod.swap id)
      ((γ.prod μN).prod γ)
      ((μN.prod γ).prod γ) :=
    hs1.prod hid
  have hsecond : MeasurePreserving
      (Prod.map (Gaussian.splitLast N).symm id)
      ((μN.prod γ).prod γ)
      ((_root_.gaussianPi (N + 1)).prod γ) :=
    hinner.prod hid
  have hfull : MeasurePreserving φ
      ((residualLaw N).prod (gaussianReal 0 1))
      (_root_.gaussianPi (N + 1 + 1)) := by
    have h := houter.comp (hsecond.comp hfirst)
    change MeasurePreserving
      (fun z : (ℝ × (Fin N → ℝ)) × ℝ =>
        (Gaussian.splitLast (N + 1)).symm
          ((Gaussian.splitLast N).symm (z.1.2, z.1.1), z.2))
      ((γ.prod μN).prod γ) (_root_.gaussianPi (N + 1 + 1)) at h
    simpa [φ, residualLaw, γ, μN] using h
  let F : (Fin (N + 1 + 1) → ℝ) → ℝ := fun x =>
    (x (Fin.castSucc (Fin.last N)) * Real.sqrt ((N : ℝ) + 2) /
      Real.sqrt (x ⬝ᵥ x)) ^ (2 * q)
  have hFmeas : Measurable F := by
    dsimp [F]
    exact (((measurable_pi_apply (Fin.castSucc (Fin.last N))).mul_const _).div
      (Real.continuous_sqrt.measurable.comp measurable_dotProduct_self)).pow_const _
  have hRint : Integrable
      (fun z : ((ℝ × (Fin N → ℝ)) × ℝ) => radialArg z.1 ^ (2 * q))
      ((residualLaw N).prod (gaussianReal 0 1)) :=
    (integrable_radialArg_pow (by omega)).comp_fst (gaussianReal 0 1)
  have hzero : ∀ᵐ z : ((ℝ × (Fin N → ℝ)) × ℝ)
      ∂((residualLaw N).prod (gaussianReal 0 1)), z.1.2 ≠ 0 := by
    have hm : Measurable
        (fun z : ((ℝ × (Fin N → ℝ)) × ℝ) => z.1.2) :=
      measurable_snd.comp measurable_fst
    have hset : MeasurableSet ({0} : Set (Fin N → ℝ)) :=
      measurableSet_singleton 0
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
      (hset.preimage hm).compl).2
    filter_upwards [ae_snd_ne_zero N (by omega)] with z hz
    exact Filter.Eventually.of_forall (fun s => hz)
  have harg :
      ∀ z : ((ℝ × (Fin N → ℝ)) × ℝ),
        (φ z) (Fin.castSucc (Fin.last N)) * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt ((φ z) ⬝ᵥ (φ z)) =
          z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2) := by
    intro z
    dsimp [φ]
    simp [Gaussian.splitLast, Slice.HarmonicDecomp.extendLast,
      Fin.lastCases, dotProduct, Fin.sum_univ_castSucc]
    congr 1
    norm_num [pow_two]
    ring_nf
  have hle : ∀ᵐ z : ((ℝ × (Fin N → ℝ)) × ℝ)
      ∂((residualLaw N).prod (gaussianReal 0 1)), F (φ z) ≤ radialArg z.1 ^ (2 * q) := by
    filter_upwards [hzero] with z hz
    have hu : 0 < z.1.2 ⬝ᵥ z.1.2 := dotProduct_self_pos hz
    have hden : z.1.2 ⬝ᵥ z.1.2 ≤
        z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2 := by
      nlinarith [sq_nonneg z.2, sq_nonneg z.1.1]
    have hgamma : gammaNorm z.1.2 ^ 2 = z.1.2 ⬝ᵥ z.1.2 := by
      rw [gammaNorm, norm_toLp_eq_sqrt_dotProduct]
      exact Real.sq_sqrt (radial_dotProduct_self_nonneg z.1.2)
    have hfullpos : 0 <
        z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2 := by
      nlinarith
    have ha2 :
        (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2)) ^ 2 =
          z.1.1 ^ 2 * ((N : ℝ) + 2) /
            (z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2) := by
      rw [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hfullpos)]
    have hb2 :
        (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ 2 =
          z.1.1 ^ 2 * ((N : ℝ) + 2) /
            (z.1.2 ⬝ᵥ z.1.2) := by
      rw [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hu)]
    have hsq :
        (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2)) ^ 2 ≤
          (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ 2 := by
      rw [ha2, hb2]
      exact div_le_div_of_nonneg_left (by positivity) hu hden
    have hpow := pow_le_pow_left₀ (by positivity :
      0 ≤ (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
        Real.sqrt (z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2)) ^ 2) hsq q
    have hpow' :
        (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (z.1.2 ⬝ᵥ z.1.2 + z.2 ^ 2 + z.1.1 ^ 2)) ^ (2 * q) ≤
        (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ (2 * q) := by
      calc
        _ ≤ ((z.1.1 * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ 2) ^ q := by
            simpa [pow_mul] using hpow
        _ = (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ (2 * q) := by
            rw [← pow_mul]
    have hrad2 :
        radialArg z.1 ^ 2 =
          (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ 2 := by
      unfold radialArg
      rw [div_pow, hgamma, Real.sq_sqrt
        (div_nonneg (le_of_lt hu) (by positivity)), div_pow, mul_pow,
        Real.sq_sqrt (le_of_lt hu), Real.sq_sqrt (by positivity)]
      field_simp
    have hradpow :
        radialArg z.1 ^ (2 * q) =
          (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ (2 * q) := by
      calc
        radialArg z.1 ^ (2 * q) = (radialArg z.1 ^ 2) ^ q := by
          rw [pow_mul]
        _ = (z.1.1 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (z.1.2 ⬝ᵥ z.1.2)) ^ (2 * q) := by
          rw [hrad2]
          rw [← pow_mul]
    dsimp [F]
    rw [harg z]
    rw [hradpow]
    exact hpow'
  have hFprod_meas : AEStronglyMeasurable (F ∘ φ)
      ((residualLaw N).prod (gaussianReal 0 1)) :=
    (hFmeas.comp hfull.measurable).aestronglyMeasurable
  have hFprod_int : Integrable (F ∘ φ)
      ((residualLaw N).prod (gaussianReal 0 1)) :=
    hRint.mono' hFprod_meas (by
      filter_upwards [hle] with z hz
      have hnonneg : 0 ≤ (F ∘ φ) z := by
        dsimp [F]
        exact even_pow_nonneg _ q
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hz)
  have hFint : Integrable F (_root_.gaussianPi (N + 1 + 1)) :=
    (hfull.integrable_comp hFmeas.aestronglyMeasurable).mp hFprod_int
  have hmap :
      ∫ x, F x ∂(_root_.gaussianPi (N + 1 + 1)) =
        ∫ z, F (φ z) ∂((residualLaw N).prod (gaussianReal 0 1)) := by
    rw [← hfull.map_eq]
    exact integral_map hfull.measurable.aemeasurable
      hFmeas.aestronglyMeasurable
  have hmon :
      ∫ z, F (φ z) ∂((residualLaw N).prod (gaussianReal 0 1)) ≤
        ∫ z, radialArg z.1 ^ (2 * q) ∂((residualLaw N).prod (gaussianReal 0 1)) :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun z => by
        dsimp [F]
        exact even_pow_nonneg _ q))
      hRint hle
  have hprod :
      ∫ z, radialArg z.1 ^ (2 * q)
          ∂((residualLaw N).prod (gaussianReal 0 1)) =
        ∫ z : ℝ × (Fin N → ℝ), radialArg z ^ (2 * q) ∂residualLaw N := by
    have hprod' :
        ∫ z : ((ℝ × (Fin N → ℝ)) × ℝ), radialArg z.1 ^ (2 * q)
            ∂((residualLaw N).prod (gaussianReal 0 1)) =
          ∫ w : ℝ × (Fin N → ℝ),
            ∫ s : ℝ, radialArg w ^ (2 * q) ∂(gaussianReal 0 1)
              ∂(residualLaw N) :=
      MeasureTheory.integral_prod _ hRint
    rw [hprod']
    simp
  have hbound := integral_radialArg_pow_le (N := N) (i := q) (by omega)
  constructor
  · simpa [F] using hFint
  · rw [show (∫ x, F x ∂(_root_.gaussianPi (N + 1 + 1))) =
      ∫ z, F (φ z) ∂((residualLaw N).prod (gaussianReal 0 1)) from hmap]
    calc
      ∫ z, F (φ z) ∂((residualLaw N).prod (gaussianReal 0 1)) ≤
          ∫ z, radialArg z.1 ^ (2 * q)
            ∂((residualLaw N).prod (gaussianReal 0 1)) := hmon
      _ = ∫ z : ℝ × (Fin N → ℝ), radialArg z ^ (2 * q) ∂(residualLaw N) := hprod
      _ ≤ 6 ^ q * oneAddAbsMoment (2 * q) := hbound

/-! ## The bounded-degree source norm -/

/-- The ambient Gaussian norm of a bounded-degree radial source is controlled by the
one-dimensional Gaussian norm of its polynomial: there is `C > 0`, depending only on `D`, such
that `‖radialPolynomialFunction p l‖²_{L²(γ_{N+2})} ≤ C ‖p‖²_γ` for every `p` of degree at most
`D`, every `N ≥ 4 (deg p + 3) + 1` and every axis `l`. -/
theorem exists_norm_sq_radialPolynomialFunction_le_of_natDegree_le (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
        ∀ {N : ℕ}, 4 * (p.natDegree + 3) + 1 ≤ N →
          ∀ {l : Fin (N + 1 + 1)},
          ∀ hf : MemLp (radialPolynomialFunction p l) 2
            (gaussianPi (N + 1 + 1)),
            ‖hf.toLp (radialPolynomialFunction p l)‖ ^ 2 ≤
              C * ‖polynomialGaussianL2 p‖ ^ 2 := by
  obtain ⟨A, hApos, hA⟩ := exists_absCoeffSum_le_of_natDegree_le D
  let C : ℝ :=
    1 + A ^ 2 * (2 : ℝ) ^ (2 * D) *
      (1 + (6 : ℝ) ^ D * oneAddAbsMoment (2 * D))
  have hMomD : 0 ≤ oneAddAbsMoment (2 * D) :=
    oneAddAbsMoment_nonneg _
  have hInnerD :
      0 ≤ 1 + (6 : ℝ) ^ D * oneAddAbsMoment (2 * D) := by
    positivity
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro p hp N hN l hf
  let l0 : Fin (N + 1 + 1) := Fin.castSucc (Fin.last N)
  have hqN : 4 * p.natDegree + 1 ≤ N := by omega
  have hcoord := integrable_and_integral_radial_middle_coordinate_pow_le hqN
  have hcoordint :
      Integrable
        (fun x : Fin (N + 1 + 1) → ℝ =>
          (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree))
        (gaussianPi (N + 1 + 1)) := by
    simpa [l0] using hcoord.1
  have hcoordmom :
      ∫ x : Fin (N + 1 + 1) → ℝ,
          (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree)
          ∂(gaussianPi (N + 1 + 1)) ≤
        6 ^ p.natDegree * oneAddAbsMoment (2 * p.natDegree) := by
    simpa [l0] using hcoord.2
  have hscalar :
      ∫ x : Fin (N + 1 + 1) → ℝ,
          (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x))) ^ 2
          ∂(gaussianPi (N + 1 + 1)) ≤
        (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
          (1 + (6 : ℝ) ^ p.natDegree *
            oneAddAbsMoment (2 * p.natDegree)) := by
    have hdom :
        Integrable
          (fun x : Fin (N + 1 + 1) → ℝ =>
            (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
              (1 + (x l0 * Real.sqrt ((N : ℝ) + 2) /
                Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree)))
          (gaussianPi (N + 1 + 1)) := by
      have hsum := (integrable_const (1 : ℝ)).add hcoordint
      have hconst := hsum.const_mul
        ((absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree))
      simpa [mul_add, mul_assoc] using hconst
    have hle : ∀ᵐ x : (Fin (N + 1 + 1) → ℝ)
        ∂(gaussianPi (N + 1 + 1)),
        (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (x ⬝ᵥ x))) ^ 2 ≤
          (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
            (1 + (x l0 * Real.sqrt ((N : ℝ) + 2) /
              Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree)) := by
      filter_upwards [] with x
      have hpabs := polynomial_eval_abs_le_absCoeffSum p
        (x l0 * Real.sqrt ((N : ℝ) + 2) / Real.sqrt (x ⬝ᵥ x))
      have hp2 := pow_le_pow_left₀
        (abs_nonneg (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
          Real.sqrt (x ⬝ᵥ x)))) hpabs 2
      rw [sq_abs] at hp2
      have hpow' := one_add_abs_pow_le
        (x l0 * Real.sqrt ((N : ℝ) + 2) / Real.sqrt (x ⬝ᵥ x))
        p.natDegree
      calc
        (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x))) ^ 2 ≤
            ((absCoeffSum p) *
              (1 + |x l0 * Real.sqrt ((N : ℝ) + 2) /
                Real.sqrt (x ⬝ᵥ x)|) ^ p.natDegree) ^ 2 := hp2
        _ = (absCoeffSum p) ^ 2 *
            (1 + |x l0 * Real.sqrt ((N : ℝ) + 2) /
              Real.sqrt (x ⬝ᵥ x)|) ^ (2 * p.natDegree) := by ring
        _ ≤ (absCoeffSum p) ^ 2 *
            ((2 : ℝ) ^ (2 * p.natDegree) *
              (1 + (x l0 * Real.sqrt ((N : ℝ) + 2) /
                Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree))) :=
          mul_le_mul_of_nonneg_left hpow' (sq_nonneg _)
        _ = (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
            (1 + (x l0 * Real.sqrt ((N : ℝ) + 2) /
              Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree)) := by ring
    have hnn : (0 : ((Fin (N + 1 + 1) → ℝ) → ℝ)) ≤ᵐ[
        gaussianPi (N + 1 + 1)] (fun x =>
          (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x))) ^ 2) :=
      Filter.Eventually.of_forall (fun x => sq_nonneg _)
    have hmono := integral_mono_of_nonneg hnn hdom hle
    calc
      ∫ x : Fin (N + 1 + 1) → ℝ,
          (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x))) ^ 2
          ∂(gaussianPi (N + 1 + 1)) ≤
          ∫ x : Fin (N + 1 + 1) → ℝ,
            (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
              (1 + (x l0 * Real.sqrt ((N : ℝ) + 2) /
                Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree))
            ∂(gaussianPi (N + 1 + 1)) := hmono
      _ = (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
          (1 + ∫ x : (Fin (N + 1 + 1) → ℝ),
            (x l0 * Real.sqrt ((N : ℝ) + 2) /
              Real.sqrt (x ⬝ᵥ x)) ^ (2 * p.natDegree)
              ∂(gaussianPi (N + 1 + 1))) := by
        rw [integral_const_mul,
          integral_add (integrable_const (1 : ℝ)) hcoordint]
        simp
      _ ≤ (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
          (1 + (6 : ℝ) ^ p.natDegree *
            oneAddAbsMoment (2 * p.natDegree)) := by
        have hcoef : 0 ≤
            (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) := by
          positivity
        exact mul_le_mul_of_nonneg_left
          (by simpa [add_comm] using (add_le_add_left hcoordmom 1)) hcoef
  have habs := hA p hp
  have hsq :
      (absCoeffSum p) ^ 2 ≤ A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 := by
    calc
      (absCoeffSum p) ^ 2 ≤
          (A * ‖polynomialGaussianL2 p‖) ^ 2 :=
        pow_le_pow_left₀ (absCoeffSum_nonneg p) habs 2
      _ = A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 := by ring
  have hqD : p.natDegree ≤ D := hp
  have hpow2 :
      (2 : ℝ) ^ (2 * p.natDegree) ≤ 2 ^ (2 * D) := by
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow6 :
      (6 : ℝ) ^ p.natDegree ≤ 6 ^ D :=
    pow_le_pow_right₀ (by norm_num) hqD
  have hmoment :
      oneAddAbsMoment (2 * p.natDegree) ≤ oneAddAbsMoment (2 * D) :=
    oneAddAbsMoment_mono (by omega)
  have hprodMoment :
      (6 : ℝ) ^ p.natDegree * oneAddAbsMoment (2 * p.natDegree) ≤
        6 ^ D * oneAddAbsMoment (2 * D) :=
    mul_le_mul hpow6 hmoment (oneAddAbsMoment_nonneg _) (by positivity)
  have hinner :
      1 + (6 : ℝ) ^ p.natDegree * oneAddAbsMoment (2 * p.natDegree) ≤
        1 + 6 ^ D * oneAddAbsMoment (2 * D) := by
    linarith
  have hinnerQ :
      0 ≤ 1 + (6 : ℝ) ^ p.natDegree * oneAddAbsMoment (2 * p.natDegree) := by
    have hmomentQ : 0 ≤ oneAddAbsMoment (2 * p.natDegree) :=
      oneAddAbsMoment_nonneg _
    positivity
  have hfirst :
      (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) ≤
        A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D) := by
    exact mul_le_mul hsq hpow2 (by positivity)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfirstR :
      0 ≤ A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hsecond :
      ((absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree)) *
          (1 + (6 : ℝ) ^ p.natDegree *
            oneAddAbsMoment (2 * p.natDegree)) ≤
        (A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D)) *
          (1 + 6 ^ D * oneAddAbsMoment (2 * D)) :=
    mul_le_mul hfirst hinner hinnerQ hfirstR
  calc
    ‖hf.toLp (radialPolynomialFunction p l)‖ ^ 2 =
        ∫ x : Fin (N + 1 + 1) → ℝ,
          (radialPolynomialFunction p l x) ^ 2
          ∂(gaussianPi (N + 1 + 1)) := by
      exact Gaussian.Hypercontractivity.norm_toLp_sq
        (radialPolynomialFunction p l) hf
    _ = ∫ x : Fin (N + 1 + 1) → ℝ,
          (radialPolynomialFunction p l0 x) ^ 2
          ∂(gaussianPi (N + 1 + 1)) := by
      have hu : (Pi.single l0 (1 : ℝ)) ⬝ᵥ Pi.single l0 (1 : ℝ) = 1 :=
        Gaussian.dotProduct_self_single_one l0
      have hv : (Pi.single l (1 : ℝ)) ⬝ᵥ Pi.single l (1 : ℝ) = 1 :=
        Gaussian.dotProduct_self_single_one l
      obtain ⟨Q, hQ, hQl⟩ := exists_rotation_map hu hv
      have hmeas : Measurable
          (fun x : Fin (N + 1 + 1) → ℝ =>
            (radialPolynomialFunction p l x) ^ 2) :=
        (measurable_radialPolynomialFunction p l).pow_const 2
      have hcomp := integral_comp_mulVec (isCoIsometry_transpose hQ)
        (fun x : Fin (N + 1 + 1) → ℝ =>
          (radialPolynomialFunction p l x) ^ 2)
        hmeas.aestronglyMeasurable
      have hcov : ∀ x : Fin (N + 1 + 1) → ℝ,
          radialPolynomialFunction p l (Q.transpose *ᵥ x) =
            radialPolynomialFunction p l0 x := by
        intro x
        exact radialPolynomialFunction_comp_transpose_mulVec_of_axis_map
          p l l0 hQ hQl x
      calc
        ∫ x : Fin (N + 1 + 1) → ℝ,
            (radialPolynomialFunction p l x) ^ 2
            ∂(gaussianPi (N + 1 + 1)) =
            ∫ x : Fin (N + 1 + 1) → ℝ,
              (radialPolynomialFunction p l (Q.transpose *ᵥ x)) ^ 2
              ∂(gaussianPi (N + 1 + 1)) := by
          exact hcomp.symm
        _ = ∫ x : Fin (N + 1 + 1) → ℝ,
            (radialPolynomialFunction p l0 x) ^ 2
            ∂(gaussianPi (N + 1 + 1)) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hcov]
    _ = ∫ x : Fin (N + 1 + 1) → ℝ,
          (p.eval (x l0 * Real.sqrt ((N : ℝ) + 2) /
            Real.sqrt (x ⬝ᵥ x))) ^ 2
          ∂(gaussianPi (N + 1 + 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [radialPolynomialFunction, l0]
      congr 1
      ring_nf
    _ ≤ (absCoeffSum p) ^ 2 * (2 : ℝ) ^ (2 * p.natDegree) *
        (1 + (6 : ℝ) ^ p.natDegree *
          oneAddAbsMoment (2 * p.natDegree)) := hscalar
    _ ≤ (A ^ 2 * ‖polynomialGaussianL2 p‖ ^ 2 * 2 ^ (2 * D)) *
        (1 + 6 ^ D * oneAddAbsMoment (2 * D)) := by
      simpa [mul_assoc] using hsecond
    _ ≤ C * ‖polynomialGaussianL2 p‖ ^ 2 := by
      dsimp [C]
      have hnormsq : 0 ≤ ‖polynomialGaussianL2 p‖ ^ 2 := sq_nonneg _
      nlinarith

/-! ## The radial full-defect endpoint -/

/-- The level-defect bound for the radial model in terms of the one-dimensional norm of `p`:
given `d`, `D` and `N`, there is `C > 0` such that for every `p` of degree at most `D` with
`4 (deg p + 3) + 1 ≤ N`, every axis `l` and every uniform frame law `ν`, the `ν`-integral of
`∑_{k ≤ d} levelDefectSq k f A` is at most `C ‖p‖²_γ / (N + 2)²`. As in
`exists_lintegral_levelDefectSq_radial_le_of_natDegree_le`, `C` is quantified after `N`. -/
theorem exists_lintegral_levelDefectSq_radial_le_of_natDegree_le_of_polynomialGaussianL2
    (d D N : ℕ) :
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
            levelDefectSq k (radialPolynomialFunction p l) hres A ∂ν ≤
          ENNReal.ofReal
            (C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2) := by
  obtain ⟨Ctop, hCtop, htop⟩ :=
    exists_lintegral_levelDefectSq_radial_le_of_natDegree_le d D N
  obtain ⟨Csrc, hCsrc, hsrc⟩ :=
    exists_norm_sq_radialPolynomialFunction_le_of_natDegree_le D
  let L : ℝ := genericTargetLowerTotalConst d
  let C : ℝ := Ctop + L * Csrc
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
  have hCpos : 0 < C := by
    dsimp [C]
    have hmul : 0 ≤ L * Csrc := mul_nonneg hL hCsrc.le
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro p hp l hN ν hν hres
  have hfmeas : Measurable (radialPolynomialFunction p l :
      (Fin (N + 1 + 1) → ℝ) → ℝ) := measurable_radialPolynomialFunction p l
  let B : ℝ := absCoeffSum p *
    (1 + Real.sqrt (N + 1 + 1 : ℝ)) ^ p.natDegree
  have hf : MemLp (radialPolynomialFunction p l) 2 (gaussianPi (N + 1 + 1)) :=
    MemLp.of_bound hfmeas.aestronglyMeasurable B
      (ae_of_all _ (fun x => by
        simpa [B] using norm_radialPolynomialFunction_le p l x))
  have htop' := htop p hp (l := l) hN ν hν hf hres
  have hsrc' := hsrc p hp hN (l := l) hf
  let pNormSq : ℝ := ‖polynomialGaussianL2 p‖ ^ 2
  let S : ℝ := ‖hf.toLp (radialPolynomialFunction p l)‖ ^ 2
  let den : ℝ := ((N : ℝ) + 2) ^ 2
  have hden : 0 < den := by
    dsimp [den]
    positivity
  have hden_cast : (((N + 1 + 1 : ℕ) : ℝ) ^ 2) = den := by
    dsimp [den]
    norm_num [Nat.cast_add, add_assoc]
  rw [hden_cast] at htop'
  have hnorm : S ≤ Csrc * pNormSq := by
    simpa [S, pNormSq] using hsrc'
  have hmul : L * S ≤ L * (Csrc * pNormSq) :=
    mul_le_mul_of_nonneg_left hnorm hL
  have hsource : L * S / den ≤ (L * Csrc * pNormSq) / den := by
    apply div_le_div_of_nonneg_right
    · simpa [mul_assoc] using hmul
    · exact hden.le
  have hsource_enn : ENNReal.ofReal (L * S / den) ≤
      ENNReal.ofReal (L * Csrc * pNormSq / den) := by
    exact ENNReal.ofReal_le_ofReal hsource
  have htop_nonneg : 0 ≤ Ctop * pNormSq / den := by
    dsimp [pNormSq]
    positivity
  have hsource_nonneg : 0 ≤ L * Csrc * pNormSq / den := by
    dsimp [pNormSq]
    positivity
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
        levelDefectSq k (radialPolynomialFunction p l) hres A ∂ν ≤
        ENNReal.ofReal (Ctop * pNormSq / den) + ENNReal.ofReal (L * S / den) := by
      simpa [pNormSq, S, den, L] using htop'
    _ ≤ ENNReal.ofReal (Ctop * pNormSq / den) +
        ENNReal.ofReal (L * Csrc * pNormSq / den) := by
      exact add_le_add_right hsource_enn _
    _ = ENNReal.ofReal (Ctop * pNormSq / den + L * Csrc * pNormSq / den) := by
      rw [ENNReal.ofReal_add htop_nonneg hsource_nonneg]
    _ = ENNReal.ofReal (C * pNormSq / den) := by
      congr 1
      dsimp [C]
      ring
    _ = ENNReal.ofReal
        (C * ‖polynomialGaussianL2 p‖ ^ 2 / ((N : ℝ) + 2) ^ 2) := by
      rfl

end
end UniqueGames.EldanMoshkovitz
