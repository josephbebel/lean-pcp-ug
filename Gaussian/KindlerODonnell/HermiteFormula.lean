import Gaussian.KindlerODonnell.RotationSensitivity
import Gaussian.NoiseStability.Basic
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Hermite.Expansion.TruncationBounds
import Invariance.FKMW.Applications.Bourgain.GaussianTail
import Mathlib.RingTheory.MvPolynomial.Basic
import UniqueGames.EldanMoshkovitz.Restriction

/-!
# Kindler–O'Donnell §2.4: Hermite weights and formula (3)

This file defines the Hermite weights of a function in `L²` of Gaussian space (Definition 2.8 of
G. Kindler and R. O'Donnell, *Gaussian noise sensitivity and Fourier tails*), proves Mehler's
formula for every correlation `ρ ∈ [-1, 1]`, and derives the paper's formula (3) expressing
rotation sensitivity through the Hermite weights.

## Main definitions and results

* Definition 2.8: `hermiteWeight d f k = W^k[f] = ∑_{|β| = k} f̂(β)²` and
  `hermiteTail d f k = W^{>k}[f]` (definitionally `Gaussian.Hermite.highDegreeCoeffMass`).
* `Var[f] = W^{>0}[f]`: `gaussVar_eq_hermiteTail_zero`.
* `W^{>k}[f] = min {𝔼[(f - p)²] : deg p ≤ k}`, the `≤` half:
  `hermiteTail_le_integral_sub_sq`.
* Mehler / correlated Parseval on the whole range `ρ ∈ [-1, 1]`:
  `gaussianNoiseStability_eq_tsum`.
* Formula (3): `rotSens_eq_tsum`, `RS_f(ε) = ½ ∑_j (1 - cos^j ε) W^j[f]`, all `ε ∈ ℝ`.

Formula (3) for all `ε`: the paper uses it for all `ε`, including `cos ε < 0`; it is valid there
(Mehler's formula holds for `ρ ∈ [-1,1]`), but `Gaussian.Hermite.correlatedParseval_coeff`
covers only `0 < ρ < 1`.  The extension to `[-1, 0]` and the endpoints is
`gaussianNoiseStability_eq_tsum`, using Hermite parity `h_j(-x) = (-1)^j h_j(x)` and the fact
that `bivariateGaussian (-ρ)` is the law of `(X, -Y)` under `bivariateGaussian ρ`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

namespace Gaussian.KindlerODonnell
section

/-- Definition 2.8: the Hermite weight of `f` at degree `k`, `W^k[f] = ∑_{|β| = k} f̂(β)²`. -/
def hermiteWeight (d : ℕ) (f : (Fin d → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ∑' α : Fin d → ℕ, if multiDegree α = k then hermiteCoeff f α ^ 2 else 0

/-- Definition 2.8: the tail weight beyond degree `k`, `W^{>k}[f] = ∑_{j > k} W^j[f]`. -/
abbrev hermiteTail (d : ℕ) (f : (Fin d → ℝ) → ℝ) (k : ℕ) : ℝ :=
  Gaussian.Hermite.highDegreeCoeffMass (n := d) k f

lemma hermiteWeight_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) (k : ℕ) : 0 ≤ hermiteWeight d f k :=
  tsum_nonneg fun α => by split_ifs <;> positivity

lemma hermiteTail_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) (k : ℕ) : 0 ≤ hermiteTail d f k :=
  tsum_nonneg fun α => by split_ifs <;> positivity

/-- Regrouping by degree: if `∑_α c(|α|) f̂(α)² = a` then `∑_j c(j) W^j[f] = a`. -/
lemma hasSum_regroup_degree {d : ℕ} (f : (Fin d → ℝ) → ℝ) (c : ℕ → ℝ) {a : ℝ}
    (hs : HasSum (fun α : Fin d → ℕ => c (multiDegree α) * hermiteCoeff f α ^ 2) a) :
    HasSum (fun j => c j * hermiteWeight d f j) a := by
  have h := hs.tsum_fiberwise (fun α => multiDegree α)
  convert h using 1
  funext j
  rw [tsum_subtype _ (fun α => c (multiDegree α) * hermiteCoeff f α ^ 2), hermiteWeight,
    ← tsum_mul_left]
  congr 1
  funext α
  by_cases hα : multiDegree α = j <;> simp [Set.indicator, hα]

/-- Parseval as a `HasSum` over multi-indices. -/
lemma hasSum_hermiteCoeff_sq {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi d)) :
    HasSum (fun α : Fin d → ℕ => hermiteCoeff f α ^ 2) (∫ x, f x ^ 2 ∂_root_.gaussianPi d) := by
  have h := (Gaussian.Hermite.summable_hermiteCoeff_sq (n := d) f hf).hasSum
  rwa [Gaussian.Hermite.hermiteCoeff_parseval (n := d) f hf] at h

/-- `W^{>k}[f] = ∑_{j > k} W^j[f]` (as a `tsum` over degrees). -/
theorem hermiteTail_eq_tsum_weight (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi d)) (k : ℕ) :
    hermiteTail d f k = ∑' j : ℕ, if k < j then hermiteWeight d f j else 0 := by
  have hs : HasSum (fun α : Fin d → ℕ =>
      (fun j : ℕ => if k < j then (1 : ℝ) else 0) (multiDegree α) * hermiteCoeff f α ^ 2)
      (Gaussian.Hermite.highDegreeCoeffMass (n := d) k f) := by
    have h1 := (Gaussian.Hermite.summable_highDegreeCoeffMass (n := d) k f hf).hasSum
    have h2 : (fun α : Fin d → ℕ =>
        (fun j : ℕ => if k < j then (1 : ℝ) else 0) (multiDegree α) * hermiteCoeff f α ^ 2) =
        fun α => if k < multiDegree α then hermiteCoeff f α ^ 2 else 0 := by
      funext α
      by_cases h : k < multiDegree α <;> simp [h]
    rw [h2]
    exact h1
  have h3 := (hasSum_regroup_degree f (fun j : ℕ => if k < j then (1 : ℝ) else 0) hs).tsum_eq
  have h4 : (fun j : ℕ => (fun j : ℕ => if k < j then (1 : ℝ) else 0) j * hermiteWeight d f j) =
      fun j => if k < j then hermiteWeight d f j else 0 := by
    funext j
    by_cases h : k < j <;> simp [h]
  rw [h4] at h3
  exact h3.symm

/-- Parseval by degrees: `∑_j W^j[f] = 𝔼[f²]`. -/
theorem tsum_hermiteWeight (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi d)) :
    HasSum (fun j => hermiteWeight d f j) (∫ x, f x ^ 2 ∂_root_.gaussianPi d) := by
  have hs : HasSum (fun α : Fin d → ℕ =>
      (fun _ : ℕ => (1 : ℝ)) (multiDegree α) * hermiteCoeff f α ^ 2)
      (∫ x, f x ^ 2 ∂_root_.gaussianPi d) := by
    simpa using hasSum_hermiteCoeff_sq f hf
  simpa using hasSum_regroup_degree f (fun _ : ℕ => (1 : ℝ)) hs

/-- The degree-`0` Hermite coefficient is the mean. -/
lemma hermiteCoeff_zero_eq_integral {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    hermiteCoeff f 0 = ∫ x, f x ∂_root_.gaussianPi d := by
  simp [hermiteCoeff, hermiteMulti_zero]

/-- `Var[f] = W^{>0}[f]`. -/
theorem gaussVar_eq_hermiteTail_zero (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi d)) :
    gaussVar d f = hermiteTail d f 0 := by
  have hsplit := Gaussian.Hermite.lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral
    (n := d) 0 f hf
  have hlow : Gaussian.Hermite.lowDegreeCoeffMass (n := d) 0 f = hermiteCoeff f 0 ^ 2 := by
    unfold Gaussian.Hermite.lowDegreeCoeffMass
    rw [tsum_eq_single 0]
    · simp [multiDegree]
    · intro α hα
      have : ¬ multiDegree α ≤ 0 := by
        intro h
        apply hα
        funext i
        have h0 : multiDegree α = 0 := Nat.le_zero.mp h
        exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
      simp [this]
  rw [gaussVar, ← hsplit, hlow, hermiteCoeff_zero_eq_integral]
  ring

/-- A polynomial of total degree `≤ k` has no Hermite coefficient above degree `k`. -/
lemma hermiteCoeff_sub_poly {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi d))
    (k : ℕ) (p : MvPolynomial (Fin d) ℝ) (hp : p.totalDegree ≤ k) (α : Fin d → ℕ)
    (hα : k < multiDegree α) :
    hermiteCoeff (fun x => f x - MvPolynomial.eval x p) α = hermiteCoeff f α := by
  have hpL : MemLp (fun x : Fin d → ℝ => MvPolynomial.eval x p) 2 (_root_.gaussianPi d) :=
    UniqueGames.EldanMoshkovitz.memLp_mvEval p
  have hg : MemLp (fun x => f x - MvPolynomial.eval x p) 2 (_root_.gaussianPi d) := hf.sub hpL
  rw [Gaussian.Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := d) _ hg,
    Gaussian.Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := d) f hf]
  have hsub : hg.toLp (fun x => f x - MvPolynomial.eval x p) =
      hf.toLp f - UniqueGames.EldanMoshkovitz.mvL2 p := MemLp.toLp_sub hf hpL
  have hzero : inner ℝ (hermiteL2 (n := d) α) (UniqueGames.EldanMoshkovitz.mvL2 p) = 0 := by
    rw [← UniqueGames.EldanMoshkovitz.lowDegreeProjL2_eq_self_of_mem
      (UniqueGames.EldanMoshkovitz.mvL2_mem_lowDegreeSpan hp),
      Gaussian.Hermite.inner_hermiteL2_lowDegreeProjL2]
    simp [Nat.not_le_of_lt hα]
  rw [hsub, inner_sub_right, hzero, sub_zero]

/-- Best degree-`k` polynomial approximation (the `≤` half of
`W^{>k}[f] = min_{deg p ≤ k} 𝔼[(f - p)²]`). -/
theorem hermiteTail_le_integral_sub_sq (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi d)) (k : ℕ) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ k) :
    hermiteTail d f k ≤ ∫ x, (f x - MvPolynomial.eval x p) ^ 2 ∂_root_.gaussianPi d := by
  have hg : MemLp (fun x => f x - MvPolynomial.eval x p) 2 (_root_.gaussianPi d) :=
    hf.sub (UniqueGames.EldanMoshkovitz.memLp_mvEval p)
  have hT : hermiteTail d f k =
      hermiteTail d (fun x => f x - MvPolynomial.eval x p) k := by
    show Gaussian.Hermite.highDegreeCoeffMass (n := d) k f =
      Gaussian.Hermite.highDegreeCoeffMass (n := d) k (fun x => f x - MvPolynomial.eval x p)
    unfold Gaussian.Hermite.highDegreeCoeffMass
    refine tsum_congr fun α => ?_
    split_ifs with hα
    · rw [hermiteCoeff_sub_poly f hf k p hp α hα]
    · rfl
  rw [hT, ← (hasSum_hermiteCoeff_sq _ hg).tsum_eq]
  refine (Gaussian.Hermite.summable_highDegreeCoeffMass (n := d) k _ hg).tsum_le_tsum
    (fun α => ?_) (hasSum_hermiteCoeff_sq _ hg).summable
  split_ifs <;> simp [sq_nonneg]

/-! ### Mehler's formula on `[-1, 1]`

The bilinear identity `𝔼_ρ[f(X) g(Y)] = ∑_α ρ^{|α|} f̂(α) ĝ(α)` follows, for every
`|ρ| ≤ 1`, from the Hilbert-basis expansion in `L²(γ^d)` once the basis identity
`𝔼_ρ[Ĥ_α(X) Ĥ_β(Y)] = ρ^{|α|} δ_{αβ}` is known.  For `ρ ∈ [0, 1]` that identity is
`correlatedExpectation_hermiteNormalizedMulti` (endpoints included); for `ρ < 0` it follows by
the reflection `(X, Y) ↦ (X, -Y)` (which maps the `-ρ`-correlated law to the `ρ`-correlated one)
and Hermite parity `Ĥ_β(-y) = (-1)^{|β|} Ĥ_β(y)`. -/

/-- Negation of the second coordinate, as a measurable equivalence of `ℝ × ℝ`. -/
def mehlerFlip : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.neg ℝ)

@[simp] lemma mehlerFlip_apply (q : ℝ × ℝ) : mehlerFlip q = (q.1, -q.2) := rfl

/-- `(X, -Y)` is a standard Gaussian pair of correlation `-ρ`. -/
lemma bivariateGaussian_neg_eq_map_flip (ρ : ℝ) :
    bivariateGaussian (-ρ) = (bivariateGaussian ρ).map mehlerFlip := by
  have hflip : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map mehlerFlip
      = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have : (mehlerFlip : ℝ × ℝ → ℝ × ℝ) = Prod.map id (fun x : ℝ => -x) := rfl
    rw [this, ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  have hcomm : (mehlerFlip : ℝ × ℝ → ℝ × ℝ) ∘ gaussianCoupling ρ =
      gaussianCoupling (-ρ) ∘ mehlerFlip := by
    funext q
    simp only [Function.comp_apply, mehlerFlip_apply, gaussianCoupling_apply, neg_sq]
    ext <;> simp; ring
  unfold bivariateGaussian
  rw [Measure.map_map mehlerFlip.measurable (gaussianCoupling ρ).measurable, hcomm,
    ← Measure.map_map (gaussianCoupling (-ρ)).measurable mehlerFlip.measurable, hflip]

/-- Reflection for correlated expectations: `𝔼_{-ρ}[F(X, Y)] = 𝔼_ρ[F(X, -Y)]`. -/
lemma gaussianExpectation_neg {d : ℕ} (ρ : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) :
    Gaussian.gaussianExpectation (n := d) (-ρ) F = Gaussian.gaussianExpectation (n := d) ρ (fun x y => F x (-y)) := by
  let e : (Fin d → ℝ × ℝ) ≃ᵐ (Fin d → ℝ × ℝ) := MeasurableEquiv.piCongrRight fun _ => mehlerFlip
  have hmap : Measure.pi (fun _ : Fin d => bivariateGaussian (-ρ)) =
      (Measure.pi (fun _ : Fin d => bivariateGaussian ρ)).map e := by
    simp_rw [bivariateGaussian_neg_eq_map_flip ρ]
    exact (Measure.pi_map_pi (fun _ => mehlerFlip.measurable.aemeasurable)).symm
  unfold Gaussian.gaussianExpectation
  simp only
  rw [hmap, e.measurableEmbedding.integral_map]
  rfl

/-- Parity of the probabilists' Hermite polynomials: `h_k(-x) = (-1)^k h_k(x)`. -/
lemma aeval_hermite_neg (k : ℕ) (x : ℝ) :
    Polynomial.aeval (-x) (Polynomial.hermite k) =
      (-1) ^ k * Polynomial.aeval x (Polynomial.hermite k) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Even (k + i)
  · have hki : ((-1 : ℝ) ^ i) = (-1) ^ k := by
      rcases Nat.even_or_odd i with hi | hi
      · rw [hi.neg_one_pow, (Nat.even_add.mp h |>.mpr hi).neg_one_pow]
      · have hk : Odd k := by
          rcases Nat.even_or_odd k with hk | hk
          · exact absurd (Nat.even_add.mp h |>.mp hk) (Nat.not_even_iff_odd.mpr hi)
          · exact hk
        rw [hi.neg_one_pow, hk.neg_one_pow]
    rw [neg_pow, hki]
    simp only [zsmul_eq_mul]
    ring
  · rw [Polynomial.coeff_hermite_of_odd_add (Nat.not_even_iff_odd.mp h)]
    simp

/-- Parity of the normalized multivariate Hermite polynomials. -/
lemma hermiteNormalizedMulti_neg {d : ℕ} (β : Fin d → ℕ) (y : Fin d → ℝ) :
    hermiteNormalizedMulti β (-y) = (-1) ^ multiDegree β * hermiteNormalizedMulti β y := by
  simp only [hermiteNormalizedMulti, hermiteMulti, Pi.neg_apply, aeval_hermite_neg,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, multiDegree]
  ring

/-- The basis identity `𝔼_ρ[Ĥ_α(X) Ĥ_β(Y)] = ρ^{|α|} δ_{αβ}` on the whole range `ρ ∈ [-1, 1]`. -/
lemma correlatedExpectation_hermiteNormalizedMulti_Icc {d : ℕ} (α β : Fin d → ℕ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    Gaussian.gaussianExpectation (n := d) ρ (fun x y => hermiteNormalizedMulti α x * hermiteNormalizedMulti β y) =
      if α = β then ρ ^ multiDegree α else 0 := by
  rcases le_or_gt 0 ρ with h0 | h0
  · exact correlatedExpectation_hermiteNormalizedMulti α β ρ ⟨h0, hρ.2⟩
  · have hr : 0 ≤ -ρ ∧ -ρ ≤ 1 := ⟨by linarith, by linarith [hρ.1]⟩
    have key := correlatedExpectation_hermiteNormalizedMulti α β (-ρ) hr
    have hρr : ρ = -(-ρ) := (neg_neg ρ).symm
    rw [hρr, gaussianExpectation_neg]
    simp_rw [hermiteNormalizedMulti_neg]
    have hc : (fun x y : Fin d → ℝ => hermiteNormalizedMulti α x *
        ((-1) ^ multiDegree β * hermiteNormalizedMulti β y)) =
        fun x y => (-1) ^ multiDegree β *
          (hermiteNormalizedMulti α x * hermiteNormalizedMulti β y) := by
      funext x y; ring
    rw [hc]
    unfold Gaussian.gaussianExpectation at key ⊢
    simp only at key ⊢
    rw [integral_const_mul, key]
    split_ifs with hαβ
    · subst hαβ
      rw [← mul_pow]
      simp
    · simp

/-- The second marginal of the `ρ`-correlated pair is standard Gaussian for `|ρ| ≤ 1`. -/
lemma measurePreserving_pairSnd {d : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving (Gaussian.Hermite.Y (n := d)) (Gaussian.Hermite.μbiv (n := d) ρ) (_root_.gaussianPi d) := by
  refine ⟨Gaussian.Hermite.measurable_Y (n := d), ?_⟩
  change Measure.map (fun xy : Fin d → ℝ × ℝ => fun i : Fin d => (xy i).2)
      (Measure.pi (fun _ : Fin d => bivariateGaussian ρ)) =
    Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  rw [Measure.pi_map_pi (fun _ : Fin d => measurable_snd.aemeasurable)]
  congr 1
  funext _i
  rw [← Measure.snd]
  exact bivariateGaussian_snd_marginal ρ (abs_le.mpr hρ)

/-- `𝔼_ρ[f(X) g(Y)]` as an inner product in `L²` of the correlated law, `|ρ| ≤ 1`. -/
lemma gaussianExpectation_eq_inner_Icc {d : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f g : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi d)) (hg : MemLp g 2 (_root_.gaussianPi d)) :
    Gaussian.gaussianExpectation (n := d) ρ (fun x y => f x * g y) =
      inner ℝ (Lp.compMeasurePreserving (Gaussian.Hermite.X (n := d))
          (Gaussian.Hermite.measurePreserving_X (n := d) ρ) (hf.toLp f))
        (Lp.compMeasurePreserving (Gaussian.Hermite.Y (n := d))
          (measurePreserving_pairSnd ρ hρ) (hg.toLp g)) := by
  have hX := Gaussian.Hermite.measurePreserving_X (n := d) ρ
  have hY := measurePreserving_pairSnd (d := d) ρ hρ
  rw [MeasureTheory.L2.inner_def]
  unfold Gaussian.gaussianExpectation
  simp only
  refine integral_congr_ae ?_
  have h1 := Lp.coeFn_compMeasurePreserving (hf.toLp f) hX
  have h2 := Lp.coeFn_compMeasurePreserving (hg.toLp g) hY
  have h3 := hX.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hf)
  have h4 := hY.quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hg)
  filter_upwards [h1, h2, h3, h4] with xy e1 e2 e3 e4
  simp only [Function.comp_apply] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  simp [mul_comm]

/-- **Bilinear Mehler formula** on `ρ ∈ [-1, 1]`:
`𝔼_ρ[f(X) g(Y)] = ∑_α ρ^{|α|} f̂(α) ĝ(α)`. -/
theorem hasSum_gaussianExpectation_mul {d : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f g : (Fin d → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi d)) (hg : MemLp g 2 (_root_.gaussianPi d)) :
    HasSum (fun α : Fin d → ℕ => ρ ^ multiDegree α * hermiteCoeff f α * hermiteCoeff g α)
      (Gaussian.gaussianExpectation (n := d) ρ (fun x y => f x * g y)) := by
  classical
  have hX := Gaussian.Hermite.measurePreserving_X (n := d) ρ
  have hY := measurePreserving_pairSnd (d := d) ρ hρ
  have h_dense : ⊤ ≤ (Submodule.span ℝ (Set.range (hermiteL2 (n := d)))).topologicalClosure := by
    rw [Gaussian.Hermite.hermiteL2_dense_span (n := d)]
  let b : HilbertBasis (Fin d → ℕ) ℝ ((Fin d → ℝ) →₂[_root_.gaussianPi d] ℝ) :=
    HilbertBasis.mk (hermiteL2_orthonormal (n := d)) h_dense
  have hb (α : Fin d → ℕ) : b α = hermiteL2 (n := d) α := by simp [b]
  have hrepr (h : (Fin d → ℝ) → ℝ) (hh : MemLp h 2 (_root_.gaussianPi d)) (α : Fin d → ℕ) :
      b.repr (hh.toLp h) α = hermiteCoeff h α := by
    rw [HilbertBasis.repr_apply_apply, hb,
      Gaussian.Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := d) h hh]
  let CX : ((Fin d → ℝ) →₂[_root_.gaussianPi d] ℝ) →L[ℝ]
      ((Fin d → ℝ × ℝ) →₂[Gaussian.Hermite.μbiv (n := d) ρ] ℝ) :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ENNReal))
      (Gaussian.Hermite.X (n := d)) hX).toContinuousLinearMap
  let CY : ((Fin d → ℝ) →₂[_root_.gaussianPi d] ℝ) →L[ℝ]
      ((Fin d → ℝ × ℝ) →₂[Gaussian.Hermite.μbiv (n := d) ρ] ℝ) :=
    (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ENNReal))
      (Gaussian.Hermite.Y (n := d)) hY).toContinuousLinearMap
  have hCX (F : (Fin d → ℝ) →₂[_root_.gaussianPi d] ℝ) : CX F = Lp.compMeasurePreserving _ hX F := rfl
  have hCY (F : (Fin d → ℝ) →₂[_root_.gaussianPi d] ℝ) : CY F = Lp.compMeasurePreserving _ hY F := rfl
  -- The correlated inner product is diagonal on the basis.
  have hbasis (α β : Fin d → ℕ) :
      inner ℝ (CX (b α)) (CY (b β)) = if α = β then ρ ^ multiDegree α else 0 := by
    rw [hb, hb, hCX, hCY]
    have := gaussianExpectation_eq_inner_Icc ρ hρ _ _
      (hermiteNormalizedMulti_memLp_two_gaussianPi (n := d) α)
      (hermiteNormalizedMulti_memLp_two_gaussianPi (n := d) β)
    exact this.symm.trans (correlatedExpectation_hermiteNormalizedMulti_Icc α β ρ hρ)
  -- Expanding the second argument.
  have hstep (v : (Fin d → ℝ) →₂[_root_.gaussianPi d] ℝ) (α : Fin d → ℕ) :
      inner ℝ (CX (b α)) (CY v) = ρ ^ multiDegree α * b.repr v α := by
    have h1 := (b.hasSum_repr v).mapL ((innerSL ℝ (CX (b α))).comp CY)
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, hbasis] at h1
    have h2 : HasSum (fun β => b.repr v β * if α = β then ρ ^ multiDegree α else 0)
        (ρ ^ multiDegree α * b.repr v α) := by
      convert hasSum_ite_eq α (ρ ^ multiDegree α * b.repr v α) using 1
      funext β
      by_cases h : β = α
      · subst h; simp [mul_comm]
      · simp [h, Ne.symm h]
    exact h1.unique h2
  -- Expanding the first argument.
  have h3 := (b.hasSum_repr (hf.toLp f)).mapL ((innerSL ℝ (CY (hg.toLp g))).comp CX)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul] at h3
  rw [gaussianExpectation_eq_inner_Icc ρ hρ f g hf hg, ← hCX, ← hCY, real_inner_comm]
  convert h3 using 1
  funext α
  rw [real_inner_comm, hstep, hrepr f hf, hrepr g hg]
  ring

/-- Mehler's formula on the full range: for `ρ ∈ [-1, 1]` and `f ∈ L²(γ^d)`,
`𝔼[f(X) f(Y)] = ∑_α ρ^{|α|} f̂(α)²` with `(X, Y)` `ρ`-correlated. -/
theorem gaussianNoiseStability_eq_tsum (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi d)) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    gaussianNoiseStability d ρ f = ∑' α : Fin d → ℕ, ρ ^ multiDegree α * hermiteCoeff f α ^ 2 := by
  have h := hasSum_gaussianExpectation_mul ρ hρ f f hf hf
  have hst : gaussianNoiseStability d ρ f =
      Gaussian.gaussianExpectation (n := d) ρ (fun x y => f x * f y) := rfl
  rw [hst, ← h.tsum_eq]
  congr 1
  funext α
  ring

/-- Mehler's formula regrouped by degree: `Stab_ρ[f] = ∑_j ρ^j W^j[f]`, `ρ ∈ [-1, 1]`. -/
theorem hasSum_gaussianNoiseStability (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : MemLp f 2 (_root_.gaussianPi d)) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j => ρ ^ j * hermiteWeight d f j) (gaussianNoiseStability d ρ f) := by
  refine hasSum_regroup_degree f (fun j => ρ ^ j) ?_
  have h := hasSum_gaussianExpectation_mul ρ hρ f f hf hf
  have hst : gaussianNoiseStability d ρ f =
      Gaussian.gaussianExpectation (n := d) ρ (fun x y => f x * f y) := rfl
  rw [hst]
  convert h using 1
  funext α
  ring

/-- For Boolean-valued measurable `f`, `RS_f(ε) = ½ (1 - Stab_{cos ε}[f])`. -/
theorem rotSens_eq_half_one_sub_stab (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) (ε : ℝ) :
    rotSens d f ε = (1 - gaussianNoiseStability d (Real.cos ε) f) / 2 := by
  set μ := corrPairLaw d (Real.cos ε)
  set S := {xy : Fin d → ℝ × ℝ | f (pairFst xy) ≠ f (pairSnd xy)}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (hf.comp (Gaussian.Hermite.measurable_X (n := d)))
      (hf.comp (Gaussian.Hermite.measurable_Y (n := d)))).compl
  have hpt : ∀ xy, f (pairFst xy) * f (pairSnd xy) =
      1 - 2 * S.indicator (fun _ => (1 : ℝ)) xy := by
    intro xy
    rcases hb (pairFst xy) with h1 | h1 <;> rcases hb (pairSnd xy) with h2 | h2 <;>
      simp [S, Set.indicator, h1, h2] <;> norm_num
  have hstab : gaussianNoiseStability d (Real.cos ε) f = 1 - 2 * μ.real S := by
    show ∫ xy, f (pairFst xy) * f (pairSnd xy) ∂μ = _
    simp_rw [hpt]
    rw [integral_sub (integrable_const _) (((integrable_const (1 : ℝ)).indicator hS).const_mul 2),
      integral_const_mul, integral_indicator_const _ hS]
    simp
  rw [rotSens, hstab]
  ring

/-- **Formula (3).** For Boolean-valued measurable `f` and every `ε ∈ ℝ`,
`RS_f(ε) = ½ ∑_{j ≥ 0} (1 - cos^j ε) W^j[f]`. -/
theorem rotSens_eq_tsum (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hb : IsBooleanValued f) (ε : ℝ) :
    rotSens d f ε = (1 / 2) * ∑' j : ℕ, (1 - Real.cos ε ^ j) * hermiteWeight d f j := by
  have hmem := Invariance.FKMW.Applications.boolean_memLp_two f hf hb
  have h1 := tsum_hermiteWeight d f hmem
  rw [Invariance.FKMW.Applications.boolean_integral_sq f hb] at h1
  have hc : Real.cos ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos ε, Real.cos_le_one ε⟩
  have h2 := hasSum_gaussianNoiseStability d f hmem _ hc
  have h4 : HasSum (fun j => (1 - Real.cos ε ^ j) * hermiteWeight d f j)
      (1 - gaussianNoiseStability d (Real.cos ε) f) := by
    convert h1.sub h2 using 1
    funext j
    ring
  rw [rotSens_eq_half_one_sub_stab d f hf hb ε, h4.tsum_eq]
  ring

end
end Gaussian.KindlerODonnell
