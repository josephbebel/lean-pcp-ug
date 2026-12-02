import Gaussian.KindlerODonnell.Cube.RandomRestriction
import Invariance.MOO.Bernoulli
import Gaussian.KindlerODonnell.Cube.TernaryScalar
import Gaussian.KindlerODonnell.Cube.PiTensor

/-!
# Kindler–O'Donnell §3.5: hypercontractivity of the ternary variable (Prop 3.13, Lemma 3.14,
Corollary 3.15)

This file proves the hypercontractivity of the ternary random variable `w₀` from §3.5 of
G. Kindler and R. O'Donnell, *Gaussian noise sensitivity and Fourier tails*, and its use for
random restrictions of Boolean functions.

## Main definitions and results

* The random variable `w₀` (`0` w.p. `γ`, `±1` w.p. `(1-γ)/2` each) as a finite probability mass
  on `Option Bool` (`none ↦ 0`, `some b ↦ Boolean.Cube.sgn b`): `ternVal`, `ternWt γ`, `ternMass γ`.
* Its `n`-fold product as explicit finite sums: `ternExpect n γ F = 𝔼_{w ∼ w₀^{⊗n}}[F w]`, and the
  multilinear evaluation `multilinEval g w = ∑_S ĝ(S) ∏_{i∈S} w_i` ("identify `g` with its real
  multilinear expansion").
* Proposition 3.13 with `c = ½`: `ternary_hypercontractive`, stated as the predicate
  `Invariance.MOO.ScalarAffineHypercontractive2qReal (ternMass γ) (2 + γ/2) ((1-γ)^{1/4}) ternVal`
  (i.e. `‖a + η b w₀‖_{2+γ/2} ≤ ‖a + b w₀‖₂` for all `a, b`).
* Lemma 3.14: `ternExpect_abs_rpow_le` (`𝔼|g(w)|^{2+γ/2} ≤ Stab_{√(1-γ)}[g]^{1+γ/4}`).
* Corollary 3.15: `restrExpect_fhat_pow_four_le`
  (`𝔼[\hat{f_{R|z}}(i)⁴] ≤ γ · Inf_i^{(√(1-γ))}[f]^{1+γ/4}`).
* Distributional identity used in the proof of Cor 3.15: `restrExpect_eq_ternExpect_D`.

## Implementation notes

Proposition 3.13 is sharp: the scalar inequality holds for all `γ ∈ [0,1]` and all `a, b`, with
second-order margin only `O(γ²)` as `γ → 0` (the second-order condition is
`(1+γ/2)²(1-γ) ≤ 1`).  A general centred-variable bound such as
`Invariance.MOO.scalarAffineHypercontractive2qReal_of_centered_finite`, which loses a factor `2`
in `η`, is therefore not enough.  The proof follows the paper's reduction to Rademachers:
condition on `|w₀| ∈ {0,1}`, apply the sharp two-point moment bound
`TernaryScalar.rademacher_two_point_moment_le`, then Minkowski in `L^{q/2}`.

Lemma 3.14 tensorizes Proposition 3.13 through `piKernelOp_lpContraction`
(`Gaussian.KindlerODonnell.Cube.PiTensor`), and
Corollary 3.15 identifies a `γ`-random restriction with the ternary point `w(R,z)` (`wRz`).
-/

open scoped BigOperators
open Finset Probability Probability

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

variable {n : ℕ}

/-- Values of `w₀`: `none ↦ 0`, `some b ↦ ±1` (`Boolean.Cube.sgn b`). -/
def ternVal : Option Bool → ℝ
  | none => 0
  | some b => Boolean.Cube.sgn b

/-- Law of `w₀`: `Pr[0] = γ`, `Pr[±1] = (1-γ)/2`. -/
def ternWt (γ : ℝ) : Option Bool → ℝ
  | none => γ
  | some _ => (1 - γ) / 2

/-- `w₀` as a `FiniteProbabilityMass` (for `γ ∈ [0, 1]`). -/
def ternMass (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) : FiniteProbabilityMass (Option Bool) where
  weight := ternWt γ
  nonneg o := by
    cases o with
    | none => exact hγ.1
    | some _ => simp only [ternWt]; linarith [hγ.2]
  total := by
    simp [ternWt]
    ring

/-- `𝔼_{w ∼ w₀^{⊗n}}[F w]`. -/
def ternExpect (n : ℕ) (γ : ℝ) (F : (Fin n → Option Bool) → ℝ) : ℝ :=
  ∑ w : Fin n → Option Bool, (∏ i, ternWt γ (w i)) * F w

/-- Multilinear evaluation `g(w) = ∑_S ĝ(S) ∏_{i ∈ S} w_i` at a ternary point. -/
def multilinEval (g : PM n → ℝ) (w : Fin n → Option Bool) : ℝ :=
  ∑ S : Finset (Fin n), Boolean.Cube.fhat g S * ∏ i ∈ S, ternVal (w i)

/-- Expectation under `w₀` as an explicit three-term sum. -/
lemma ternMass_avg (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (F : Option Bool → ℝ) :
    (ternMass γ hγ).avg F = γ * F none + (1 - γ) / 2 * (F (some false) + F (some true)) := by
  simp only [FiniteProbabilityMass.avg, ternMass, ternWt, Fintype.sum_option, Fintype.sum_bool]
  ring

/-- **Proposition 3.13** (with `c = ½`): `w₀` is `(2, 2 + γ/2, (1-γ)^{1/4})`-hypercontractive. -/
theorem ternary_hypercontractive (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    Invariance.MOO.ScalarAffineHypercontractive2qReal (ternMass γ hγ) (2 + γ / 2)
      ((1 - γ) ^ (1 / 4 : ℝ)) ternVal := by
  open Invariance.MOO in
  intro a b
  have h0 : 0 ≤ γ := hγ.1
  have h1 : γ ≤ 1 := hγ.2
  set P := ternMass γ hγ with hP
  set q : ℝ := 2 + γ / 2 with hqdef
  set η : ℝ := (1 - γ) ^ (1 / 4 : ℝ) with hηdef
  have hq : 2 ≤ q := by rw [hqdef]; linarith
  have hqpos : 0 < q := by linarith
  set K : ℝ := Real.sqrt (q - 1) * (η * b) with hKdef
  have hK2 : K ^ 2 = (q - 1) * (η * b) ^ 2 := by
    rw [hKdef, mul_pow, Real.sq_sqrt (by linarith)]
  -- Step 1: condition on `|w₀|` and use the sharp two-point Bonami inequality.
  have step1 : lpNormReal P q (fun ω => a + η * b * ternVal ω)
      ≤ lpNormReal P q (fun ω => Real.sqrt (a ^ (2 : ℕ) + (K * ternVal ω) ^ (2 : ℕ))) := by
    unfold lpNormReal
    refine Real.rpow_le_rpow (lpMomentReal_nonneg _ _ _) ?_ (inv_nonneg.2 hqpos.le)
    unfold lpMomentReal
    rw [hP, ternMass_avg, ternMass_avg]
    have hR := TernaryScalar.rademacher_two_point_moment_le hq a (η * b)
    have hS0 : 0 ≤ a ^ 2 + (q - 1) * (η * b) ^ 2 := by
      have : 0 ≤ q - 1 := by linarith
      positivity
    have hsq : |Real.sqrt (a ^ 2 + K ^ 2)| ^ q = (a ^ 2 + (q - 1) * (η * b) ^ 2) ^ (q / 2) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, hK2, ← Real.rpow_mul hS0]
      congr 1; ring
    have hsa : |Real.sqrt (a ^ 2)| = |a| := by rw [Real.sqrt_sq_eq_abs, abs_abs]
    simp only [ternVal, Boolean.Cube.sgn, Bool.false_eq_true, ite_false, ite_true, mul_zero, add_zero,
      mul_one, mul_neg, neg_sq, zero_pow two_ne_zero, hsa, hsq]
    have hw : 0 ≤ (1 - γ) / 2 := by linarith
    have : |a + η * b| ^ q + |a + -(η * b)| ^ q ≤
        (a ^ 2 + (q - 1) * (η * b) ^ 2) ^ (q / 2) + (a ^ 2 + (q - 1) * (η * b) ^ 2) ^ (q / 2) := by
      rw [← sub_eq_add_neg]; linarith
    nlinarith
  -- Step 2: Minkowski in `L^{q/2}`.
  have step2 := lpNormReal_sqrt_sq_add_sq_le P hq a (fun ω => K * ternVal ω)
  -- Step 3: `‖K w₀‖_q² ≤ (1-γ) b²`.
  have hX : lpNormReal P q ternVal = (1 - γ) ^ q⁻¹ := by
    unfold lpNormReal lpMomentReal
    rw [hP, ternMass_avg]
    simp only [ternVal, Boolean.Cube.sgn, Bool.false_eq_true, ite_false, ite_true, abs_zero, abs_one,
      abs_neg, Real.zero_rpow hqpos.ne', Real.one_rpow]
    congr 1
    ring
  have step3 : (lpNormReal P q (fun ω => K * ternVal ω)) ^ (2 : ℕ) ≤ (1 - γ) * b ^ 2 := by
    rw [lpNormReal_smul P hqpos, hX, mul_pow, sq_abs, hK2]
    have hpow : ((1 - γ) ^ q⁻¹) ^ (2 : ℕ) = (1 - γ) ^ (2 / (2 + γ / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      rw [hqdef]; push_cast; ring
    rw [hpow]
    have hpar := TernaryScalar.ternary_param_le hγ
    have hq1 : q - 1 = 1 + γ / 2 := by rw [hqdef]; ring
    rw [hq1]
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    calc (1 + γ / 2) * (η * b) ^ 2 * (1 - γ) ^ (2 / (2 + γ / 2))
        = b ^ 2 * ((1 + γ / 2) * η ^ 2 * (1 - γ) ^ (2 / (2 + γ / 2))) := by ring
      _ ≤ b ^ 2 * (1 - γ) := mul_le_mul_of_nonneg_left hpar hb2
      _ = (1 - γ) * b ^ 2 := by ring
  -- Step 4: the `L²` norm.
  have step4 : l2Norm P (fun ω => a + b * ternVal ω) = Real.sqrt (a ^ 2 + (1 - γ) * b ^ 2) := by
    unfold l2Norm FiniteProbabilityMass.secondMoment
    rw [hP, ternMass_avg]
    congr 1
    simp only [ternVal, Boolean.Cube.sgn, Bool.false_eq_true, ite_false, ite_true]
    ring
  calc lpNormReal P q (fun ω => a + η * b * ternVal ω)
      ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ Real.sqrt (a ^ 2 + (1 - γ) * b ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := step4.symm

/-! ### Tensorization of Proposition 3.13 (helpers for Lemma 3.14) -/

section LemmaThreeFourteen

open Invariance.MOO Probability Gaussian.KindlerODonnell.Cube.PiTensor Probability

/-- The one-coordinate operator `T f = 𝔼 f + η · ((f(+1) - f(-1))/2) · w₀` as a kernel:
on `span{1, w₀}` it is `T_η` (`T 1 = 1`, `T w₀ = η w₀`). -/
def ternKernel (γ η : ℝ) (o o' : Option Bool) : ℝ :=
  ternWt γ o' + η * ternVal o * (ternVal o' / 2)

lemma kernelOp_ternKernel (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) (f : Option Bool → ℝ)
    (o : Option Bool) :
    kernelOp (ternKernel γ η) f o =
      (ternMass γ hγ).avg f + η * ((f (some false) - f (some true)) / 2) * ternVal o := by
  rw [ternMass_avg]
  simp only [kernelOp, ternKernel, Fintype.sum_option, Fintype.sum_bool, ternWt, ternVal,
    Boolean.Cube.sgn, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The one-coordinate operator is a `(2, 2+γ/2)` contraction (Prop 3.13 plus Bessel). -/
lemma ternKernel_lpContraction (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    Invariance.Mossel.FiniteProbabilityMass.FiniteLpContraction (ternMass γ hγ) 2 (2 + γ / 2)
      (kernelOp (ternKernel γ ((1 - γ) ^ (1 / 4 : ℝ)))) := by
  intro f
  set a := (ternMass γ hγ).avg f with ha
  set b := (f (some false) - f (some true)) / 2 with hb
  have hfun : kernelOp (ternKernel γ ((1 - γ) ^ (1 / 4 : ℝ))) f =
      fun o => a + (1 - γ) ^ (1 / 4 : ℝ) * b * ternVal o := by
    funext o; rw [kernelOp_ternKernel γ hγ]
  rw [hfun, lpNormReal_two_eq_l2Norm]
  refine (ternary_hypercontractive γ hγ a b).trans ?_
  unfold l2Norm FiniteProbabilityMass.secondMoment
  refine Real.sqrt_le_sqrt ?_
  rw [ternMass_avg, ternMass_avg]
  rw [ha, ternMass_avg] at *
  simp only [ternVal, Boolean.Cube.sgn, Bool.false_eq_true, ite_false, ite_true]
  have h0 : 0 ≤ γ := hγ.1
  have h1 : 0 ≤ 1 - γ := by linarith [hγ.2]
  have key : (γ * f none ^ 2 + (1 - γ) / 2 * (f (some false) ^ 2 + f (some true) ^ 2)) -
      (γ * (γ * f none + (1 - γ) / 2 * (f (some false) + f (some true)) + b * 0) ^ 2 +
        (1 - γ) / 2 * ((γ * f none + (1 - γ) / 2 * (f (some false) + f (some true)) + b * 1) ^ 2 +
          (γ * f none + (1 - γ) / 2 * (f (some false) + f (some true)) + b * -1) ^ 2)) =
      γ * (1 - γ) * (f none - (f (some false) + f (some true)) / 2) ^ 2 := by
    rw [hb]; ring
  nlinarith [mul_nonneg (mul_nonneg h0 h1) (sq_nonneg (f none - (f (some false) + f (some true)) / 2))]

/-- Coordinate factor of the monomial `∏_{i ∈ S} w_i`. -/
def ternChar {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (o : Option Bool) : ℝ :=
  if i ∈ S then ternVal o else 1

lemma prod_ternChar {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Option Bool) :
    ∏ i, ternChar S i (w i) = ∏ i ∈ S, ternVal (w i) := by
  unfold ternChar
  exact Fintype.prod_ite_mem S _

/-- `T^{⊗n}` acts on the monomial `∏_{i∈S} w_i` by `η^{|S|}`. -/
lemma piKernelOp_monomial (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) {n : ℕ}
    (S : Finset (Fin n)) (w : Fin n → Option Bool) :
    piKernelOp (ternKernel γ η) n (fun v => ∏ i ∈ S, ternVal (v i)) w =
      η ^ S.card * ∏ i ∈ S, ternVal (w i) := by
  have hfun : (fun v : Fin n → Option Bool => ∏ i ∈ S, ternVal (v i)) =
      fun v => ∏ i, ternChar S i (v i) := by
    funext v; rw [prod_ternChar]
  rw [hfun, piKernelOp_prod]
  have hcoord : ∀ i, kernelOp (ternKernel γ η) (ternChar S i) (w i) =
      if i ∈ S then η * ternVal (w i) else 1 := by
    intro i
    rw [kernelOp_ternKernel γ hγ, ternMass_avg]
    by_cases hi : i ∈ S
    · simp only [ternChar, hi, ite_true, ternVal, Boolean.Cube.sgn, Bool.false_eq_true, ite_false]
      ring
    · simp only [ternChar, hi, ite_false]
      ring
  simp_rw [hcoord]
  rw [Fintype.prod_ite_mem, Finset.prod_mul_distrib, Finset.prod_const]

lemma avg_ternChar_mul (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (S T : Finset (Fin n))
    (i : Fin n) :
    (ternMass γ hγ).avg (fun o => ternChar S i o * ternChar T i o) =
      if i ∈ S then (if i ∈ T then 1 - γ else 0) else (if i ∈ T then 0 else 1) := by
  rw [ternMass_avg]
  unfold ternChar
  split_ifs <;> simp [ternVal] <;> ring

lemma avg_monomial_mul (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (S T : Finset (Fin n)) :
    (piMass (ternMass γ hγ) n).avg
        (fun w => (∏ i ∈ S, ternVal (w i)) * ∏ i ∈ T, ternVal (w i)) =
      if S = T then (1 - γ) ^ S.card else 0 := by
  have hfun : (fun w : Fin n → Option Bool => (∏ i ∈ S, ternVal (w i)) * ∏ i ∈ T, ternVal (w i)) =
      fun w => ∏ i, (fun o => ternChar S i o * ternChar T i o) (w i) := by
    funext w
    rw [← prod_ternChar, ← prod_ternChar, ← Finset.prod_mul_distrib]
  rw [hfun]
  refine (piMass_avg_prod (ternMass γ hγ) (fun i o => ternChar S i o * ternChar T i o)).trans ?_
  simp_rw [avg_ternChar_mul γ hγ]
  split_ifs with hST
  · subst hST
    have hpow : (1 - γ) ^ S.card = ∏ i, if i ∈ S then (1 - γ) else 1 := by
      rw [Fintype.prod_ite_mem, Finset.prod_const]
    rw [hpow]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  · obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hcon
      push Not at hcon
      apply hST
      ext i
      constructor
      · intro hS; exact (hcon i).1 hS
      · intro hT; by_contra hS; exact absurd hT ((hcon i).2 hS)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- Multilinear evaluation with arbitrary coefficients. -/
def polyEval {n : ℕ} (c : Finset (Fin n) → ℝ) (w : Fin n → Option Bool) : ℝ :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, ternVal (w i)

/-- Orthogonality: `𝔼[polyEval c (w)²] = ∑_S (1-γ)^{|S|} c_S²`. -/
lemma avg_polyEval_sq (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (c : Finset (Fin n) → ℝ) :
    (piMass (ternMass γ hγ) n).avg (fun w => polyEval c w ^ (2 : ℕ)) =
      ∑ S : Finset (Fin n), (1 - γ) ^ S.card * c S ^ 2 := by
  have hexp : (fun w => polyEval c w ^ (2 : ℕ)) = fun w => ∑ S : Finset (Fin n),
      ∑ T : Finset (Fin n), c S * c T *
        ((∏ i ∈ S, ternVal (w i)) * ∏ i ∈ T, ternVal (w i)) := by
    funext w
    rw [sq, polyEval, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [hexp]
  unfold FiniteProbabilityMass.avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  have hT : ∀ T : Finset (Fin n), ∑ w : Fin n → Option Bool, (piMass (ternMass γ hγ) n).weight w *
      (c S * c T * ((∏ i ∈ S, ternVal (w i)) * ∏ i ∈ T, ternVal (w i))) =
      c S * c T * (if S = T then (1 - γ) ^ S.card else 0) := by
    intro T
    rw [← avg_monomial_mul γ hγ S T]
    unfold FiniteProbabilityMass.avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  simp_rw [hT]
  rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS]) (by simp)]
  simp only [ite_true]
  ring

lemma ternExpect_eq_avg (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    (F : (Fin n → Option Bool) → ℝ) :
    ternExpect n γ F = (piMass (ternMass γ hγ) n).avg F := rfl

/-- `γ = 1`: `w₀ ≡ 0`, so `𝔼_w[F w] = F 0`. -/
lemma ternExpect_one {n : ℕ} (F : (Fin n → Option Bool) → ℝ) :
    ternExpect n 1 F = F (fun _ => none) := by
  unfold ternExpect
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp [ternWt]
  · intro w _ hw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ none := by
      by_contra hcon; push Not at hcon; exact hw (funext hcon)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hb]; simp [ternWt]), zero_mul]
  · simp


/-- Lemma 3.14 at `γ = 1`: both sides are `|ĝ(∅)|^{5/2}`. -/
lemma ternExpect_abs_rpow_le_one {n : ℕ} (g : PM n → ℝ) :
    ternExpect n 1 (fun w => |multilinEval g w| ^ (2 + 1 / 2 : ℝ)) =
      Stab (Real.sqrt (1 - 1)) g ^ (1 + 1 / 4 : ℝ) := by
  rw [ternExpect_one]
  have hm : multilinEval g (fun _ => none) = Boolean.Cube.fhat g ∅ := by
    unfold multilinEval
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      rw [Finset.prod_eq_zero hi (by simp [ternVal]), mul_zero]
    · simp
  have hs : Stab (Real.sqrt (1 - 1)) g = Boolean.Cube.fhat g ∅ ^ 2 := by
    simp only [sub_self, Real.sqrt_zero, Stab, Boolean.Cube.noiseStability]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), zero_mul]
    · simp
  rw [hm, hs, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- Lemma 3.14 for `γ < 1`, via `h = T_{η^{-1}} g` and tensorized Prop 3.13. -/
lemma ternExpect_abs_rpow_le_of_lt_one {n : ℕ} (g : PM n → ℝ) (γ : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hlt : γ < 1) :
    ternExpect n γ (fun w => |multilinEval g w| ^ (2 + γ / 2)) ≤
      Stab (Real.sqrt (1 - γ)) g ^ (1 + γ / 4) := by
  open Invariance.MOO PiTensor in
  have ht : 0 < 1 - γ := by linarith
  set η : ℝ := (1 - γ) ^ (1 / 4 : ℝ) with hηdef
  have hη : 0 < η := Real.rpow_pos_of_pos ht _
  have hη2 : η ^ 2 = Real.sqrt (1 - γ) := by
    rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow]
    norm_num
  set q : ℝ := 2 + γ / 2 with hqdef
  have hq : 2 ≤ q := by linarith [hγ.1]
  have hqpos : 0 < q := by linarith
  set P := piMass (ternMass γ hγ) n with hP
  set c : Finset (Fin n) → ℝ := fun S => Boolean.Cube.fhat g S / η ^ S.card with hc
  -- `g(w) = T^{⊗n} (polyEval c) (w)`.
  have hT : multilinEval g = piKernelOp (ternKernel γ η) n (polyEval c) := by
    funext w
    unfold polyEval
    rw [piKernelOp_sum]
    unfold multilinEval
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [piKernelOp_monomial γ hγ η S w, hc]
    field_simp
  -- `‖polyEval c‖₂² = Stab_{√(1-γ)}[g]`.
  have hL2 : lpNormReal P 2 (polyEval c) = Real.sqrt (Stab (Real.sqrt (1 - γ)) g) := by
    rw [lpNormReal_two_eq_l2Norm]
    unfold l2Norm FiniteProbabilityMass.secondMoment
    rw [hP, avg_polyEval_sq γ hγ c]
    congr 1
    unfold Stab Boolean.Cube.noiseStability
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hc]
    simp only
    rw [div_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hη2]
    have hs : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr ht
    have h1γ : (1 - γ) ^ S.card = (Real.sqrt (1 - γ) ^ S.card) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ht.le]
    rw [h1γ]
    field_simp
  have hcon := piKernelOp_lpContraction (ternMass γ hγ) (ternKernel γ η) (by norm_num) hq
    (ternKernel_lpContraction γ hγ) n (polyEval c)
  rw [← hT, hL2] at hcon
  have hmom : ternExpect n γ (fun w => |multilinEval g w| ^ q) = lpNormReal P q (multilinEval g) ^ q := by
    rw [Invariance.Mossel.FiniteProbabilityMass.lpNormReal_rpow_eq_moment P hqpos]
    rfl
  rw [hmom]
  have hS0 : 0 ≤ Stab (Real.sqrt (1 - γ)) g := by
    unfold Stab Boolean.Cube.noiseStability
    exact Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)
  calc lpNormReal P q (multilinEval g) ^ q
      ≤ Real.sqrt (Stab (Real.sqrt (1 - γ)) g) ^ q :=
        Real.rpow_le_rpow (lpNormReal_nonneg _ _ _) hcon hqpos.le
    _ = Stab (Real.sqrt (1 - γ)) g ^ (1 + γ / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS0]
        congr 1
        rw [hqdef]; ring

end LemmaThreeFourteen

/-- **Lemma 3.14.** For `g : {-1,1}^n → ℝ` and `γ ∈ [0, 1]`,
`𝔼|g(w)|^{2+γ/2} ≤ Stab_{√(1-γ)}[g]^{1+γ/4}`, `w ∼ w₀^{⊗n}`. -/
theorem ternExpect_abs_rpow_le (g : PM n → ℝ) (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ternExpect n γ (fun w => |multilinEval g w| ^ (2 + γ / 2)) ≤
      Stab (Real.sqrt (1 - γ)) g ^ (1 + γ / 4) := by
  rcases eq_or_lt_of_le hγ.2 with rfl | hlt
  · exact (ternExpect_abs_rpow_le_one g).le
  exact ternExpect_abs_rpow_le_of_lt_one g γ hγ hlt

/-! ### Restrictions as ternary points (helpers for Corollary 3.15) -/

section CorollaryThreeFifteen

/-- The ternary point of a restriction `(R, z)`: `0` on `R`, `z_j` off `R`. -/
def wRz (R : Finset (Fin n)) (z : PM n) : Fin n → Option Bool :=
  fun j => if j ∈ R then none else some (z j)

lemma prod_ternVal_wRz (R : Finset (Fin n)) (z : PM n) (T : Finset (Fin n)) :
    ∏ j ∈ T, ternVal (wRz R z j) = if Disjoint T R then Boolean.Cube.χ T z else 0 := by
  split_ifs with h
  · unfold Boolean.Cube.χ
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjR : j ∉ R := Finset.disjoint_left.mp h hj
    simp [wRz, hjR, ternVal]
  · obtain ⟨j, hjT, hjR⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.prod_eq_zero hjT (by simp [wRz, hjR, ternVal])

/-- `g(w(R,z)) = 𝔼[g_{R|z}]`: multilinear evaluation at a ternary point is a subcube average. -/
lemma multilinEval_wRz (g : PM n → ℝ) (R : Finset (Fin n)) (z : PM n) :
    multilinEval g (wRz R z) = Boolean.Cube.fhat (restr R z g) ∅ := by
  rw [fhat_restr, ite_eq_left (Finset.empty_subset _), multilinEval]
  simp_rw [prod_ternVal_wRz, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun S hS => ?_
  · ext S; simp [Finset.disjoint_iff_inter_eq_empty]
  · rw [Finset.sdiff_eq_self_of_disjoint
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.mem_filter.mp hS).2)]

/-- Every ternary point is a `w(R,z)`. -/
lemma exists_wRz (w : Fin n → Option Bool) : ∃ R z, w = wRz R z :=
  ⟨Finset.univ.filter (fun j => w j = none), fun j => (w j).getD false, by
    funext j
    cases h : w j <;> simp [wRz, h]⟩

/-- Fourier coefficient of a function given by a character expansion. -/
lemma fhat_sum_chi (s : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (e : Finset (Fin n) → Finset (Fin n)) (T : Finset (Fin n)) :
    Boolean.Cube.fhat (fun x => ∑ S ∈ s, c S * Boolean.Cube.χ (e S) x) T =
      ∑ S ∈ s, c S * (if e S = T then 1 else 0) := by
  have h : (fun x => (∑ S ∈ s, c S * Boolean.Cube.χ (e S) x) * Boolean.Cube.χ T x) =
      fun x => ∑ S ∈ s, c S * (Boolean.Cube.χ (e S) x * Boolean.Cube.χ T x) := by
    funext x; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [Boolean.Cube.fhat, Boolean.Cube.ip, h, avg_finset_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Boolean.Cube.chi_orthonormal, Boolean.Cube.ip]
  unfold Boolean.Cube.avg
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Reindexing `S ∋ i` by `T = S \ {i}`. -/
lemma sum_mem_eq_sum_insert (i : Fin n) (X : Finset (Fin n) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), X S =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T), X (insert i T) := by
  refine Finset.sum_nbij' (fun S => S.erase i) (fun T => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro T _; simp
  · intro S hS; exact Finset.insert_erase (Finset.mem_filter.mp hS).2
  · intro T hT; exact Finset.erase_insert (Finset.mem_filter.mp hT).2
  · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]

/-- `\widehat{D_i f}(T) = [i ∉ T] f̂(T ∪ {i})`. -/
lemma fhat_D (i : Fin n) (f : PM n → ℝ) (T : Finset (Fin n)) :
    Boolean.Cube.fhat (D i f) T = if i ∈ T then 0 else Boolean.Cube.fhat f (insert i T) := by
  have hD : D i f = fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
      Boolean.Cube.fhat f S * Boolean.Cube.χ (S.erase i) x := funext (D_eq_fourier i f)
  rw [hD, fhat_sum_chi, sum_mem_eq_sum_insert]
  split_ifs with hi
  · refine Finset.sum_eq_zero fun U hU => ?_
    have hU' : i ∉ U := (Finset.mem_filter.mp hU).2
    rw [Finset.erase_insert hU', ite_eq_right (fun h => hU' (by rw [h]; exact hi)), mul_zero]
  · rw [Finset.sum_eq_single T]
    · rw [Finset.erase_insert hi]
      simp
    · intro U hU hUT
      rw [Finset.erase_insert (Finset.mem_filter.mp hU).2, ite_eq_right hUT, mul_zero]
    · intro h; simp [hi] at h

/-- For `i ∈ R`: `\hat{f_{R|z}}(i) = D_i f(w(R,z))`. -/
lemma fhat_restr_singleton_eq (f : PM n → ℝ) (i : Fin n) (R : Finset (Fin n)) (z : PM n)
    (hi : i ∈ R) :
    Boolean.Cube.fhat (restr R z f) {i} = multilinEval (D i f) (wRz R z) := by
  rw [multilinEval_wRz, fhat_restr, fhat_restr,
    ite_eq_left (Finset.singleton_subset_iff.mpr hi), ite_eq_left (Finset.empty_subset _)]
  simp_rw [fhat_D]
  -- left: `S ∩ R = {i}`; right: `T ∩ R = ∅` (which forces `i ∉ T`).
  have hL : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ∩ R = {i}),
        Boolean.Cube.fhat f S * Boolean.Cube.χ (S \ R) z =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (if (S.erase i) ∩ R = ∅ then Boolean.Cube.fhat f (insert i (S.erase i)) * Boolean.Cube.χ (S.erase i) z
          else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hiS : i ∈ S
    · have hiff : S ∩ R = {i} ↔ (S.erase i) ∩ R = ∅ := by
        constructor
        · intro h; ext j
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hji, hjS⟩, hjR⟩
          have : j ∈ S ∩ R := Finset.mem_inter.mpr ⟨hjS, hjR⟩
          rw [h, Finset.mem_singleton] at this; exact hji this
        · intro h; ext j
          simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hjS, hjR⟩
            by_contra hji
            have : j ∈ (S.erase i) ∩ R := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hjS⟩, hjR⟩
            rw [h] at this; simp at this
          · rintro rfl; exact ⟨hiS, hi⟩
      simp only [hiS, ite_true, Finset.insert_erase hiS]
      by_cases hc : (S.erase i) ∩ R = ∅
      · have hsd : S \ R = S.erase i := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨hjS, hjR⟩; exact ⟨fun h => hjR (h ▸ hi), hjS⟩
          · rintro ⟨hji, hjS⟩
            refine ⟨hjS, fun hjR => ?_⟩
            have : j ∈ (S.erase i) ∩ R := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hjS⟩, hjR⟩
            rw [hc] at this; simp at this
        rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, hsd]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    · have : ¬ S ∩ R = {i} := by
        intro h
        have : i ∈ S ∩ R := by rw [h]; exact Finset.mem_singleton_self i
        exact hiS (Finset.mem_inter.mp this).1
      simp [hiS, this]
  rw [hL, sum_mem_eq_sum_insert, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hiT : i ∈ T
  · have hTR : ¬ T ∩ R = ∅ := by
      intro h
      have : i ∈ T ∩ R := Finset.mem_inter.mpr ⟨hiT, hi⟩
      rw [h] at this; simp at this
    simp [hiT, hTR]
  · rw [ite_eq_left hiT, Finset.erase_insert hiT, ite_eq_right hiT]
    by_cases hTR : T ∩ R = ∅
    · rw [ite_eq_left hTR, ite_eq_left hTR, Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_iff_inter_eq_empty.mpr hTR)]
    · rw [ite_eq_right hTR, ite_eq_right hTR]

lemma avg_const_PM (c : ℝ) : Boolean.Cube.avg (fun _ : PM n => c) = c := by
  unfold Boolean.Cube.avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (PM n) : ℝ) ≠ 0 := by positivity
  field_simp

lemma avg_const_mul_PM (c : ℝ) (h : PM n → ℝ) : Boolean.Cube.avg (fun z => c * h z) = c * Boolean.Cube.avg h := by
  unfold Boolean.Cube.avg
  rw [← Finset.mul_sum]
  ring

/-- Pushforward of a `γ`-random restriction under `(R, z) ↦ w(R,z)`, product functions. -/
lemma restr_pushforward_prod (γ : ℝ) (φ : Fin n → Option Bool → ℝ) :
    ∑ R : Finset (Fin n), subsetWeight γ R * Boolean.Cube.avg (fun z : PM n => ∏ j, φ j (wRz R z j)) =
      ternExpect n γ (fun w => ∏ j, φ j (w j)) := by
  have havg : ∀ R : Finset (Fin n), Boolean.Cube.avg (fun z : PM n => ∏ j, φ j (wRz R z j)) =
      (∏ j ∈ R, φ j none) *
        ∏ j ∈ Finset.univ \ R, ((φ j (some false) + φ j (some true)) / 2) := by
    intro R
    unfold Boolean.Cube.avg
    rw [card_PM_real]
    have hsum := Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
      φ j (if j ∈ R then none else some b))
    have hfun : (fun z : PM n => ∏ j, φ j (wRz R z j)) =
        fun z => ∏ j, φ j (if j ∈ R then none else some (z j)) := rfl
    rw [hfun]
    erw [← hsum]
    rw [← Finset.prod_mul_prod_compl R, Finset.compl_eq_univ_sdiff]
    have h1 : ∏ j ∈ R, ∑ b : Bool, φ j (if j ∈ R then none else some b) = ∏ j ∈ R, (2 * φ j none) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [hj, ite_true, Fintype.sum_bool]; ring
    have h2 : ∏ j ∈ Finset.univ \ R, ∑ b : Bool, φ j (if j ∈ R then none else some b) =
        ∏ j ∈ Finset.univ \ R, (2 * ((φ j (some false) + φ j (some true)) / 2)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
      simp [hjR]; ring
    rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const]
    have hcard : R.card + (Finset.univ \ R).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ R
      rw [Fintype.card_fin] at this
      omega
    have h2n : (2 : ℝ) ^ n = 2 ^ R.card * 2 ^ (Finset.univ \ R).card := by
      rw [← pow_add, hcard]
    rw [h2n]
    field_simp
  simp_rw [havg]
  rw [sum_subsetWeight_mul_prod]
  unfold ternExpect
  have hR : ∀ w : Fin n → Option Bool, (∏ i, ternWt γ (w i)) * ∏ j, φ j (w j) =
      ∏ j, (ternWt γ (w j) * φ j (w j)) := fun w => (Finset.prod_mul_distrib).symm
  simp_rw [hR]
  rw [← Fintype.prod_sum (fun j o => ternWt γ o * φ j o)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fintype.sum_option, Fintype.sum_bool, ternWt]
  ring

/-- Pushforward of a `γ`-random restriction under `(R, z) ↦ w(R,z)` is `w₀^{⊗n}`. -/
lemma restr_pushforward (γ : ℝ) (G : (Fin n → Option Bool) → ℝ) :
    ∑ R : Finset (Fin n), subsetWeight γ R * Boolean.Cube.avg (fun z : PM n => G (wRz R z)) =
      ternExpect n γ G := by
  have hG : ∀ w, G w = ∑ v, G v * ∏ j, (fun (j : Fin n) (o : Option Bool) =>
      if o = v j then (1 : ℝ) else 0) j (w j) := by
    intro w
    rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hvw
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ v j := by
        by_contra hcon; push Not at hcon; exact hvw (funext hcon).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
    · simp
  have hL : ∀ R : Finset (Fin n), Boolean.Cube.avg (fun z : PM n => G (wRz R z)) =
      ∑ v, G v * Boolean.Cube.avg (fun z : PM n => ∏ j, (fun (j : Fin n) (o : Option Bool) =>
        if o = v j then (1 : ℝ) else 0) j (wRz R z j)) := by
    intro R
    simp_rw [hG (wRz R _)]
    rw [avg_finset_sum]
    simp_rw [avg_const_mul_PM]
  simp_rw [hL, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hR : ∀ v : Fin n → Option Bool, ∑ R : Finset (Fin n), subsetWeight γ R *
      (G v * Boolean.Cube.avg (fun z : PM n => ∏ j, (fun (j : Fin n) (o : Option Bool) =>
        if o = v j then (1 : ℝ) else 0) j (wRz R z j))) =
      G v * ternExpect n γ (fun w => ∏ j, (fun (j : Fin n) (o : Option Bool) =>
        if o = v j then (1 : ℝ) else 0) j (w j)) := by
    intro v
    have hpf := restr_pushforward_prod γ
      (fun (j : Fin n) (o : Option Bool) => if o = v j then (1 : ℝ) else 0)
    rw [← hpf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun R _ => by ring
  simp_rw [hR]
  conv_rhs => rw [show G = fun w => G w from rfl]
  unfold ternExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hG w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Factoring out a coordinate on which `B` does not depend. -/
lemma sum_mul_indep (i : Fin n) (a : Option Bool → ℝ) (B : (Fin n → Option Bool) → ℝ)
    (hB : ∀ w o, B (Function.update w i o) = B w) :
    ∑ w, a (w i) * B w =
      (∑ o, a o) * ∑ w ∈ Finset.univ.filter (fun w : Fin n → Option Bool => w i = none), B w := by
  rw [← Finset.sum_fiberwise Finset.univ (fun w : Fin n → Option Bool => w i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2]), ← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun w => Function.update w i none) (fun w => Function.update w i o)
    ?_ ?_ ?_ ?_ ?_
  · intro w _; simp
  · intro w _; simp
  · intro w hw
    have hwi : w i = o := (Finset.mem_filter.mp hw).2
    simp only [Function.update_idem]
    rw [Function.update_eq_self_iff]; exact hwi.symm
  · intro w hw
    have hwi : w i = none := (Finset.mem_filter.mp hw).2
    simp only [Function.update_idem]
    rw [Function.update_eq_self_iff]; exact hwi.symm
  · intro w _; rw [hB]

/-- Masking out `w_i ≠ 0` costs exactly a factor `γ` for `H` independent of `w_i`. -/
lemma ternExpect_mask (γ : ℝ) (i : Fin n) (H : (Fin n → Option Bool) → ℝ)
    (hH : ∀ w o, H (Function.update w i o) = H w) :
    ternExpect n γ (fun w => if w i = none then H w else 0) = γ * ternExpect n γ H := by
  set B : (Fin n → Option Bool) → ℝ :=
    fun w => (∏ j ∈ Finset.univ.erase i, ternWt γ (w j)) * H w with hBdef
  have hB : ∀ w o, B (Function.update w i o) = B w := by
    intro w o
    simp only [hBdef, hH]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsplit : ∀ w : Fin n → Option Bool, ∏ j, ternWt γ (w j) =
      ternWt γ (w i) * ∏ j ∈ Finset.univ.erase i, ternWt γ (w j) :=
    fun w => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h1 : ternExpect n γ (fun w => if w i = none then H w else 0) =
      ∑ w, (fun o => ternWt γ o * if o = none then 1 else 0) (w i) * B w := by
    unfold ternExpect
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hsplit, hBdef]
    dsimp only
    split_ifs <;> ring
  have h2 : ternExpect n γ H = ∑ w, (fun o => ternWt γ o) (w i) * B w := by
    unfold ternExpect
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hsplit, hBdef]
    ring
  rw [h1, h2, sum_mul_indep i (fun o => ternWt γ o * if o = none then 1 else 0) B hB,
    sum_mul_indep i (fun o => ternWt γ o) B hB]
  simp only [Fintype.sum_option, Fintype.sum_bool, ternWt]
  simp

lemma multilinEval_D_update (f : PM n → ℝ) (i : Fin n) (w : Fin n → Option Bool)
    (o : Option Bool) :
    multilinEval (D i f) (Function.update w i o) = multilinEval (D i f) w := by
  unfold multilinEval
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_D]
  split_ifs with hiT
  · simp
  · congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (fun h => hiT (by rw [← h]; exact hj))]

/-- `Stab_ρ[D_i f] = Inf_i^{(ρ)}[f]`. -/
lemma Stab_D (ρ : ℝ) (i : Fin n) (f : PM n → ℝ) : Stab ρ (D i f) = InfNoisy ρ i f := by
  unfold Stab Boolean.Cube.noiseStability InfNoisy
  rw [sum_mem_eq_sum_insert, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [fhat_D]
  split_ifs with hiT
  · simp
  · rw [Finset.card_insert_of_notMem hiT, Nat.add_sub_cancel]

/-- `|g(w)| ≤ 1` at ternary points when `|g| ≤ 1` on the cube. -/
lemma abs_multilinEval_le_one (g : PM n → ℝ) (hg : ∀ x, |g x| ≤ 1) (w : Fin n → Option Bool) :
    |multilinEval g w| ≤ 1 := by
  obtain ⟨R, z, rfl⟩ := exists_wRz w
  rw [multilinEval_wRz, Boolean.Cube.fhat_empty]
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc (-1 : ℝ) = Boolean.Cube.avg (fun _ : PM n => (-1 : ℝ)) := (avg_const_PM _).symm
      _ ≤ _ := Boolean.Cube.avg_le_avg fun x => (abs_le.mp (hg _)).1
  · calc Boolean.Cube.avg (restr R z g) ≤ Boolean.Cube.avg (fun _ : PM n => (1 : ℝ)) :=
          Boolean.Cube.avg_le_avg fun x => (abs_le.mp (hg _)).2
      _ = 1 := avg_const_PM _

lemma abs_D_le_one (f : PM n → ℝ) (hf : IsBooleanValued f) (i : Fin n) (x : PM n) :
    |D i f x| ≤ 1 := by
  unfold D
  rcases hf (Function.update x i false) with h1 | h1 <;>
    rcases hf (Function.update x i true) with h2 | h2 <;> rw [h1, h2] <;> norm_num

lemma ternExpect_mono (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {F₁ F₂ : (Fin n → Option Bool) → ℝ}
    (h : ∀ w, F₁ w ≤ F₂ w) : ternExpect n γ F₁ ≤ ternExpect n γ F₂ := by
  unfold ternExpect
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) ?_
  exact Finset.prod_nonneg fun j _ => (ternMass γ hγ).nonneg (w j)

end CorollaryThreeFifteen

/-- Distributional identity from the proof of Corollary 3.15: for a `γ`-random restriction,
`𝔼[F(\hat{f_{R|z}}(i))] = (1-γ) F(0) + γ 𝔼_w[F(D_i f(w))]` for any `F` with `F 0 = 0`. -/
theorem restrExpect_eq_ternExpect_D (f : PM n → ℝ) (i : Fin n) (γ : ℝ)
    (F : ℝ → ℝ) (hF : F 0 = 0) :
    restrExpect γ (fun R z => F (Boolean.Cube.fhat (restr R z f) {i})) =
      γ * ternExpect n γ (fun w => F (multilinEval (D i f) w)) := by
  set G : (Fin n → Option Bool) → ℝ :=
    fun w => if w i = none then F (multilinEval (D i f) w) else 0 with hGdef
  have hterm : ∀ R z, F (Boolean.Cube.fhat (restr R z f) {i}) = G (wRz R z) := by
    intro R z
    by_cases hi : i ∈ R
    · simp only [hGdef, wRz, hi, ite_true]
      rw [fhat_restr_singleton_eq f i R z hi]
    · simp only [hGdef, wRz, hi, ite_false, reduceCtorEq]
      rw [fhat_restr, ite_eq_right (fun h => hi (Finset.singleton_subset_iff.mp h)), hF]
  unfold restrExpect
  simp_rw [hterm]
  rw [restr_pushforward]
  exact ternExpect_mask γ i (fun w => F (multilinEval (D i f) w))
    (fun w o => by rw [multilinEval_D_update])

/-- **Corollary 3.15.** For Boolean-valued `f`, `γ ∈ [0, 1]`, and a `γ`-random restriction `(R, z)`:
`𝔼[\hat{f_{R|z}}(i)⁴] ≤ γ · Inf_i^{(√(1-γ))}[f]^{1+γ/4}`. -/
theorem restrExpect_fhat_pow_four_le (f : PM n → ℝ) (hf : IsBooleanValued f) (i : Fin n)
    (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    restrExpect γ (fun R z => Boolean.Cube.fhat (restr R z f) {i} ^ 4) ≤
      γ * InfNoisy (Real.sqrt (1 - γ)) i f ^ (1 + γ / 4) := by
  rw [restrExpect_eq_ternExpect_D f i γ (fun t => t ^ 4) (by norm_num)]
  refine mul_le_mul_of_nonneg_left ?_ hγ.1
  rw [← Stab_D]
  refine le_trans (ternExpect_mono γ hγ fun w => ?_) (ternExpect_abs_rpow_le (D i f) γ hγ)
  have hb := abs_multilinEval_le_one (D i f) (abs_D_le_one f hf i) w
  set t := multilinEval (D i f) w
  have h4 : t ^ 4 = |t| ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  show t ^ 4 ≤ |t| ^ (2 + γ / 2)
  rw [h4]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) hb (by linarith [hγ.1])
    (by linarith [hγ.2])

end Cube
end Gaussian.KindlerODonnell
