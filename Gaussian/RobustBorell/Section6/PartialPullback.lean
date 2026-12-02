import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Gaussian.NoiseOp.InnerProduct
import Gaussian.OU.Basic
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Hermite.LowDegree.Bounds
import Gaussian.Hermite.Expansion.Parseval

/-!
# The partial pull-back inequality

Lemma 4.6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*: for the
Ornstein–Uhlenbeck semigroup `P_t` and `0 < t < s`,

`E[(P_t h)²] ≤ (E[(P_s h)²])^(t/s) * (E[h²])^(1 - t/s)`.

It transfers an `L²` bound at a later time `s` back to an earlier time `t`, and is used in
Sections 4 and 6 of the paper. The proof expands both sides in the Hermite basis, using the
correlated Parseval identity (`Gaussian.Hermite.correlatedParseval_coeff`) and Parseval
(`Gaussian.Hermite.hermiteCoeff_parseval`): with `cₐ` the Hermite coefficients of `h`, the
inequality becomes `∑ e^{-2t|α|} cₐ² ≤ (∑ e^{-2s|α|} cₐ²)^(t/s) (∑ cₐ²)^(1-t/s)`, which is
Hölder's inequality with exponents `s/t` and `s/(s-t)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

namespace Section6

/-!
## Hölder's inequality for coefficient series

For `0 < θ < 1` and nonnegative `u`, `v`,

`∑ uᵢ^θ vᵢ^(1-θ) ≤ (∑ uᵢ)^θ (∑ vᵢ)^(1-θ)`,

for finite sums and for summable series. Both are Hölder's inequality with exponents `1/θ` and
`1/(1-θ)` (`Real.inner_le_Lp_mul_Lq_of_nonneg`, `Real.inner_le_Lp_mul_Lq_tsum_of_nonneg`).
-/

private lemma sum_rpow_mul_rpow_le
    {ι : Type*} (s : Finset ι)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (u v : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i)
    (hv0 : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, (u i) ^ θ * (v i) ^ (1 - θ)) ≤
      (∑ i ∈ s, u i) ^ θ * (∑ i ∈ s, v i) ^ (1 - θ) := by
  classical
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have hpq : (θ⁻¹).HolderConjugate ((1 - θ)⁻¹) :=
    Real.HolderConjugate.inv_one_sub_inv (a := θ) hθ0 hθ1
  have hf : ∀ i ∈ s, 0 ≤ (u i) ^ θ := by
    intro i hi
    exact Real.rpow_nonneg (hu0 i hi) θ
  have hg : ∀ i ∈ s, 0 ≤ (v i) ^ (1 - θ) := by
    intro i hi
    exact Real.rpow_nonneg (hv0 i hi) (1 - θ)
  have hH :=
    Real.inner_le_Lp_mul_Lq_of_nonneg (s := s) (p := θ⁻¹) (q := (1 - θ)⁻¹)
      (f := fun i => (u i) ^ θ) (g := fun i => (v i) ^ (1 - θ)) hpq hf hg
  have hθne : θ ≠ 0 := hθ0.ne'
  have h1θne : 1 - θ ≠ 0 := h1θ_pos.ne'
  have hsum_u : (∑ i ∈ s, ((u i) ^ θ) ^ θ⁻¹) = ∑ i ∈ s, u i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hx : 0 ≤ u i := hu0 i hi
    calc
      ((u i) ^ θ) ^ θ⁻¹ = (u i) ^ (θ * θ⁻¹) := by
        simpa using (Real.rpow_mul hx θ θ⁻¹).symm
      _ = (u i) ^ (1 : ℝ) := by simp [hθne]
      _ = u i := by simp
  have hsum_v : (∑ i ∈ s, ((v i) ^ (1 - θ)) ^ (1 - θ)⁻¹) = ∑ i ∈ s, v i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hx : 0 ≤ v i := hv0 i hi
    calc
      ((v i) ^ (1 - θ)) ^ (1 - θ)⁻¹ = (v i) ^ ((1 - θ) * (1 - θ)⁻¹) := by
        simpa using (Real.rpow_mul hx (1 - θ) (1 - θ)⁻¹).symm
      _ = (v i) ^ (1 : ℝ) := by simp [h1θne]
      _ = v i := by simp
  simpa [hsum_u, hsum_v, mul_assoc, mul_left_comm, mul_comm] using hH

private lemma tsum_rpow_mul_rpow_le
    {ι : Type*} [DecidableEq ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (u v : ι → ℝ)
    (hu0 : ∀ i, 0 ≤ u i)
    (hv0 : ∀ i, 0 ≤ v i)
    (hu : Summable u) (hv : Summable v) :
    (∑' i, (u i) ^ θ * (v i) ^ (1 - θ)) ≤
      (∑' i, u i) ^ θ * (∑' i, v i) ^ (1 - θ) := by
  classical
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have hpq : (θ⁻¹).HolderConjugate ((1 - θ)⁻¹) :=
    Real.HolderConjugate.inv_one_sub_inv (a := θ) hθ0 hθ1
  have hf : ∀ i, 0 ≤ (u i) ^ θ := fun i => Real.rpow_nonneg (hu0 i) θ
  have hg : ∀ i, 0 ≤ (v i) ^ (1 - θ) := fun i => Real.rpow_nonneg (hv0 i) (1 - θ)
  have hθne : θ ≠ 0 := hθ0.ne'
  have h1θne : 1 - θ ≠ 0 := h1θ_pos.ne'
  have hpow_u : (fun i => ((u i) ^ θ) ^ θ⁻¹) = u := by
    funext i
    have hx : 0 ≤ u i := hu0 i
    calc
      ((u i) ^ θ) ^ θ⁻¹ = (u i) ^ (θ * θ⁻¹) := by
        simpa using (Real.rpow_mul hx θ θ⁻¹).symm
      _ = (u i) ^ (1 : ℝ) := by simp [hθne]
      _ = u i := by simp
  have hpow_v : (fun i => ((v i) ^ (1 - θ)) ^ (1 - θ)⁻¹) = v := by
    funext i
    have hx : 0 ≤ v i := hv0 i
    calc
      ((v i) ^ (1 - θ)) ^ (1 - θ)⁻¹ = (v i) ^ ((1 - θ) * (1 - θ)⁻¹) := by
        simpa using (Real.rpow_mul hx (1 - θ) (1 - θ)⁻¹).symm
      _ = (v i) ^ (1 : ℝ) := by simp [h1θne]
      _ = v i := by simp
  have hsu : Summable fun i => ((u i) ^ θ) ^ θ⁻¹ := by simpa [hpow_u] using hu
  have hsv : Summable fun i => ((v i) ^ (1 - θ)) ^ (1 - θ)⁻¹ := by simpa [hpow_v] using hv
  have hH :=
    Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := θ⁻¹) (q := (1 - θ)⁻¹)
      hpq hf hg hsu hsv
  simpa [hpow_u, hpow_v, one_div, hθne, h1θne] using hH

/-!
## The partial pull-back inequality for `ornsteinUhlenbeck'`
-/

/-- Lemma 4.6 of Mossel–Neeman (partial pull-back): for measurable, bounded `h` and
`0 < t < s`, `E[(P_t h)²] ≤ (E[(P_s h)²])^(t/s) * (E[h²])^(1 - t/s)`, where `P_t` is
`ornsteinUhlenbeck'` and `E` is the standard Gaussian expectation. The paper states it for all
`h ∈ L²`; here `h` is assumed bounded. -/
theorem ornsteinUhlenbeck'_partial_pullback_l2sq
    (h : (Fin n → ℝ) → ℝ)
    (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ x, |h x| ≤ M)
    (hh_L2 : MeasureTheory.MemLp h 2 (gaussianPi n))
    {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    gaussianMean n (fun x => (ornsteinUhlenbeck' n t h x) ^ 2) ≤
      (gaussianMean n (fun x => (ornsteinUhlenbeck' n s h x) ^ 2)) ^ (t / s) *
        (gaussianMean n (fun x => (h x) ^ 2)) ^ (1 - t / s) := by
  classical
  -- Express both sides as Hermite coefficient series (correlated Parseval and Parseval).
  have hs : 0 < s := lt_trans ht hts
  have hρt : 0 < Real.exp (-2 * t) ∧ Real.exp (-2 * t) < 1 := by
    have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hlt : Real.exp (-2 * t) < 1 := by
      have : (-2 : ℝ) * t < 0 := by nlinarith [ht]
      simpa [mul_assoc] using (Real.exp_lt_one_iff.2 this)
    exact ⟨hpos, hlt⟩
  have hρs : 0 < Real.exp (-2 * s) ∧ Real.exp (-2 * s) < 1 := by
    have hpos : 0 < Real.exp (-2 * s) := Real.exp_pos _
    have hlt : Real.exp (-2 * s) < 1 := by
      have : (-2 : ℝ) * s < 0 := by nlinarith [hs]
      simpa [mul_assoc] using (Real.exp_lt_one_iff.2 this)
    exact ⟨hpos, hlt⟩

  -- `E[(P_t h)^2] = E_{exp(-2t)}[h(X)h(Y)]`.
  have hPt_sq :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n t h x) ^ 2) =
        gaussianExpectation (n := n) (Real.exp (-2 * t)) (fun x y => h x * h y) := by
    -- The inner-product identity for the noise operator `T_{e^{-t}}`.
    have hα_sq : (Real.exp (-t)) ^ 2 ≤ 1 := by
      have : (-2 : ℝ) * t ≤ 0 := by nlinarith [ht]
      have : Real.exp (-2 * t) ≤ 1 := (Real.exp_le_one_iff).2 this
      simpa [pow_two, Real.exp_add, add_assoc, two_mul, mul_assoc] using this
    have h :=
        gaussianMean_gaussianNoiseOp_mul_gaussianNoiseOp_eq_gaussianExpectation (n := n)
          (α := Real.exp (-t)) (β := Real.exp (-t)) hα_sq hα_sq
          (f := h) (g := h) hh_meas hh_meas hh_bdd hh_bdd
    have hρ : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      calc
        Real.exp (-t) * Real.exp (-t) = Real.exp ((-t) + (-t)) := by
          simpa using (Real.exp_add (-t) (-t)).symm
        _ = Real.exp (-2 * t) := by
          have : (-t) + (-t) = (-2 : ℝ) * t := by ring
          simp [this]
    simpa [hρ, ornsteinUhlenbeck', gaussianMean, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

  have hPs_sq :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n s h x) ^ 2) =
        gaussianExpectation (n := n) (Real.exp (-2 * s)) (fun x y => h x * h y) := by
    have hα_sq : (Real.exp (-s)) ^ 2 ≤ 1 := by
      have : (-2 : ℝ) * s ≤ 0 := by nlinarith [hs]
      have : Real.exp (-2 * s) ≤ 1 := (Real.exp_le_one_iff).2 this
      simpa [pow_two, Real.exp_add, add_assoc, two_mul, mul_assoc] using this
    have h :=
        gaussianMean_gaussianNoiseOp_mul_gaussianNoiseOp_eq_gaussianExpectation (n := n)
          (α := Real.exp (-s)) (β := Real.exp (-s)) hα_sq hα_sq
          (f := h) (g := h) hh_meas hh_meas hh_bdd hh_bdd
    have hρ : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
      calc
        Real.exp (-s) * Real.exp (-s) = Real.exp ((-s) + (-s)) := by
          simpa using (Real.exp_add (-s) (-s)).symm
        _ = Real.exp (-2 * s) := by
          have : (-s) + (-s) = (-2 : ℝ) * s := by ring
          simp [this]
    simpa [hρ, ornsteinUhlenbeck', gaussianMean, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

  -- Rewrite both correlated expectations as coefficient series.
  have hstab_t :
      gaussianExpectation (n := n) (Real.exp (-2 * t)) (fun x y => h x * h y) =
        ∑' α : Fin n → ℕ,
          (Real.exp (-2 * t) ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) h α) ^ 2 :=
    Hermite.correlatedParseval_coeff (n := n) (ρ := Real.exp (-2 * t)) hρt h hh_L2
  have hstab_s :
      gaussianExpectation (n := n) (Real.exp (-2 * s)) (fun x y => h x * h y) =
        ∑' α : Fin n → ℕ,
          (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) h α) ^ 2 :=
    Hermite.correlatedParseval_coeff (n := n) (ρ := Real.exp (-2 * s)) hρs h hh_L2
  have hL2 :
      gaussianMean n (fun x => (h x) ^ 2) =
        ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) h α) ^ 2 := by
    -- Parseval as an integral identity.
    have := Hermite.hermiteCoeff_parseval (n := n) h hh_L2
    change (∫ x, h x ^ 2 ∂gaussianPi n) =
      ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) h α) ^ 2
    simpa [pow_two] using this.symm

  -- Apply the series inequality with `θ = t/s`.
  set θ : ℝ := t / s
  have hθ0 : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    have : t < s := hts
    exact (div_lt_one (by positivity)).2 this

  -- Hölder with `u α = e^{-2s|α|} cₐ²` and `v α = cₐ²`.
  let b : (Fin n → ℕ) → ℝ := fun α => (hermiteCoeff (n := n) h α) ^ 2
  let u : (Fin n → ℕ) → ℝ := fun α => (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) * b α
  let v : (Fin n → ℕ) → ℝ := b
  have hu0 : ∀ α, 0 ≤ u α := by
    intro α
    have : 0 ≤ (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) := by
      exact pow_nonneg (Real.exp_pos _).le _
    exact mul_nonneg this (sq_nonneg _)
  have hv0 : ∀ α, 0 ≤ v α := fun _ => sq_nonneg _
  have hb_summ : Summable b := Hermite.summable_hermiteCoeff_sq (n := n) h hh_L2
  have hu_summ : Summable u := by
    have hρ0 : 0 ≤ Real.exp (-2 * s) := (Real.exp_pos _).le
    have hρ1 : Real.exp (-2 * s) ≤ 1 := (Real.exp_le_one_iff).2 (by nlinarith [hs])
    simpa [u, b] using Hermite.summable_rho_mul_hermiteCoeff_sq (n := n) (ρ := Real.exp (-2 * s))
      hρ0 hρ1 h hh_L2

  have hseries :
      (∑' α : Fin n → ℕ, (u α) ^ θ * (v α) ^ (1 - θ)) ≤
        (∑' α : Fin n → ℕ, u α) ^ θ * (∑' α : Fin n → ℕ, v α) ^ (1 - θ) :=
    tsum_rpow_mul_rpow_le (θ := θ) hθ0 hθ1 u v hu0 hv0 hu_summ hb_summ

  -- Termwise, `u^θ v^(1-θ) = e^{-2t|α|} cₐ²`.
  have hterm :
      (fun α : Fin n → ℕ => (u α) ^ θ * (v α) ^ (1 - θ)) =
        fun α : Fin n → ℕ =>
          (Real.exp (-2 * t) ^ (multiDegree (n := n) α)) * b α := by
    funext α
    have hdeg : (0 : ℝ) ≤ (multiDegree (n := n) α : ℝ) := by positivity
    dsimp [u, v, b]
    by_cases hb0 : (hermiteCoeff (n := n) h α) = 0
    · have h1θne : 1 - θ ≠ 0 := (sub_pos.2 hθ1).ne'
      simp [hb0, Real.zero_rpow h1θne]
    · have hbpos : 0 < (hermiteCoeff (n := n) h α) ^ 2 := by
        have : (hermiteCoeff (n := n) h α) ^ 2 ≠ 0 := by
          exact pow_ne_zero 2 hb0
        exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm this)
      have hρs_pos : 0 < Real.exp (-2 * s) ^ (multiDegree (n := n) α) := by
        exact pow_pos (Real.exp_pos _) _
      have hρt_id :
          (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) ^ (t / s) =
            Real.exp (-2 * t) ^ (multiDegree (n := n) α) := by
        have hk : (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) =
            Real.exp ((-2 * s) * (multiDegree (n := n) α : ℝ)) := by
          calc
            Real.exp (-2 * s) ^ (multiDegree (n := n) α)
                = (Real.exp (-2 * s)) ^ ((multiDegree (n := n) α : ℝ)) := by
                    simp
            _ = Real.exp ((-2 * s) * (multiDegree (n := n) α : ℝ)) := by
                    simpa [mul_assoc] using
                      (Real.exp_mul (-2 * s) (multiDegree (n := n) α : ℝ)).symm
        have hk' : (Real.exp (-2 * t) ^ (multiDegree (n := n) α)) =
            Real.exp ((-2 * t) * (multiDegree (n := n) α : ℝ)) := by
          calc
            Real.exp (-2 * t) ^ (multiDegree (n := n) α)
                = (Real.exp (-2 * t)) ^ ((multiDegree (n := n) α : ℝ)) := by
                    simp
            _ = Real.exp ((-2 * t) * (multiDegree (n := n) α : ℝ)) := by
                    simpa [mul_assoc] using
                      (Real.exp_mul (-2 * t) (multiDegree (n := n) α : ℝ)).symm
        calc
          (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) ^ (t / s)
              = (Real.exp ((-2 * s) * (multiDegree (n := n) α : ℝ))) ^ (t / s) := by
                  simpa using congrArg (fun z : ℝ => z ^ (t / s)) hk
          _ = Real.exp (((-2 * s) * (multiDegree (n := n) α : ℝ)) * (t / s)) := by
                simpa using
                  (Real.exp_mul ((-2 * s) * (multiDegree (n := n) α : ℝ)) (t / s)).symm
          _ = Real.exp ((-2 * t) * (multiDegree (n := n) α : ℝ)) := by
                have hsne : s ≠ 0 := hs.ne'
                congr 1
                field_simp [hsne]
          _ = Real.exp (-2 * t) ^ (multiDegree (n := n) α) := by simpa [hk'] using hk'.symm
      have ha0 : 0 ≤ Real.exp (-2 * s) ^ (multiDegree (n := n) α) :=
        pow_nonneg (Real.exp_pos _).le _
      have hb0' : 0 ≤ (hermiteCoeff (n := n) h α) ^ 2 := sq_nonneg _
      have h1θ : θ + (1 - θ) = 1 := by ring
      calc
        (Real.exp (-2 * s) ^ (multiDegree (n := n) α) * (hermiteCoeff (n := n) h α) ^ 2) ^ θ *
              ((hermiteCoeff (n := n) h α) ^ 2) ^ (1 - θ)
            = (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) ^ θ *
                (((hermiteCoeff (n := n) h α) ^ 2) ^ θ * ((hermiteCoeff (n := n) h α) ^ 2) ^ (1 - θ)) := by
                rw [Real.mul_rpow ha0 hb0']
                ac_rfl
        _ = (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) ^ θ *
              ((hermiteCoeff (n := n) h α) ^ 2) ^ (θ + (1 - θ)) := by
              have : ((hermiteCoeff (n := n) h α) ^ 2) ^ θ * ((hermiteCoeff (n := n) h α) ^ 2) ^ (1 - θ) =
                  ((hermiteCoeff (n := n) h α) ^ 2) ^ (θ + (1 - θ)) := by
                simpa using
                  (Real.rpow_add hbpos θ (1 - θ)).symm
              simp [this]
        _ = (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) ^ θ * (hermiteCoeff (n := n) h α) ^ 2 := by
              simp [h1θ]
        _ = Real.exp (-2 * t) ^ (multiDegree (n := n) α) * (hermiteCoeff (n := n) h α) ^ 2 := by
              have : (Real.exp (-2 * s) ^ (multiDegree (n := n) α)) ^ θ =
                  Real.exp (-2 * t) ^ (multiDegree (n := n) α) := by
                simpa [θ] using hρt_id
              exact congrArg (fun z : ℝ => z * (hermiteCoeff (n := n) h α) ^ 2) this

  have hL :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n t h x) ^ 2) =
        ∑' α : Fin n → ℕ, (u α) ^ θ * (v α) ^ (1 - θ) := by
    rw [hPt_sq, hstab_t]
    have ht :
        (∑' α : Fin n → ℕ, u α ^ θ * v α ^ (1 - θ)) =
          ∑' α : Fin n → ℕ, Real.exp (-2 * t) ^ (multiDegree (n := n) α) * b α := by
      simpa using congrArg (fun f => ∑' α : Fin n → ℕ, f α) hterm
    calc
      (∑' α : Fin n → ℕ, Real.exp (-2 * t) ^ (multiDegree (n := n) α) * (hermiteCoeff (n := n) h α) ^ 2)
          = ∑' α : Fin n → ℕ, Real.exp (-2 * t) ^ (multiDegree (n := n) α) * b α := by
              simp [b]
      _ = ∑' α : Fin n → ℕ, u α ^ θ * v α ^ (1 - θ) := by
              simpa using ht.symm
  have hR1 :
      gaussianMean n (fun x => (ornsteinUhlenbeck' n s h x) ^ 2) = ∑' α : Fin n → ℕ, u α := by
    rw [hPs_sq, hstab_s]
  have hR2 : gaussianMean n (fun x => (h x) ^ 2) = ∑' α : Fin n → ℕ, v α := by
    simpa [v, b] using hL2

  have := hseries
  simpa [hL, hR1, hR2, θ] using this

end Section6

end

end Gaussian.RobustBorell
