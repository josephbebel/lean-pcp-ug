import Invariance.Mossel.Ensemble.CrossMassPrefixComparison
import Invariance.Mossel.TensorPrefix.Permutation
import Invariance.Mossel.Multilinear.Permutation
import Invariance.Mossel.Multilinear.Tail
import Hardness.BhangaleKhot.AM.Noise

/-!
# Austrin–Mossel soundness: Fourier coefficients of functions on `Fin L → [q]`

The coefficient models of `Invariance.Mossel` (`prefixCoefficientModel`) live on right-associated
tensor words, while the Unique Games side of the Austrin–Mossel reduction (§6 of Bhangale–Khot,
*UG-hardness to NP-hardness by Losing Half*) works with `x : Fin L → [q]`.  For a
coordinate-constant complete ensemble `E₀` on a one-coordinate mass `P₀` we identify the prefix
coefficient model of `F` with the explicit model on `Fin`-indexed strings

  `finCoeff P₀ b G σ = ∑_y (∏ₗ P₀(yₗ)) G(y) ∏ₗ b_{σₗ}(yₗ)`

and prove the facts the soundness proof needs: linearity, convexity of low-degree influences,
coordinate permutation, the Bonami–Beckner eigenrelation (for uniform `P₀`), and Parseval.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open Probability Probability
open Invariance.Mossel

/-! ## The `Fin`-form coefficient model -/

section FinModel

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- Fourier coefficient of `G : (Fin N → Ω) → ℝ` in the product basis `∏ₗ b_{σₗ}`. -/
def finCoeff (P0 : FiniteProbabilityMass Ω) (b : Fin (m + 1) → Ω → ℝ) {N : ℕ}
    (G : (Fin N → Ω) → ℝ) (σ : MultiIndex N m) : ℝ :=
  ∑ y : Fin N → Ω, (∏ l, P0.weight (y l)) * G y * ∏ l, b (σ l) (y l)

/-- The coefficient model with coefficients `finCoeff`. -/
def finModel (P0 : FiniteProbabilityMass Ω) (b : Fin (m + 1) → Ω → ℝ) {N : ℕ}
    (G : (Fin N → Ω) → ℝ) : MultilinearCoefficientModel N m :=
  ⟨finCoeff P0 b G⟩

@[simp] theorem finModel_coeff (P0 : FiniteProbabilityMass Ω) (b : Fin (m + 1) → Ω → ℝ) {N : ℕ}
    (G : (Fin N → Ω) → ℝ) (σ : MultiIndex N m) :
    (finModel P0 b G).coeff σ = finCoeff P0 b G σ := rfl

/-- The prefix coefficient model of a coordinate-constant complete ensemble is the `Fin`-form
model, transported along `nonemptyTensorPowerFinEquiv`. -/
theorem prefixCoefficientModel_const_eq_finModel {P0 : FiniteProbabilityMass Ω}
    (E0 : CompleteFiniteOrthonormalEnsemble P0 m) (n : ℕ)
    (F : FiniteProbabilityMass.NonemptyTensorPowerType Ω n → ℝ) :
    CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel (fun _ : ℕ => E0) n F
      = finModel P0 E0.ensemble.basis
          (F ∘ (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n).symm) := by
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv Ω n
  let e' := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  unfold CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel finModel
  congr 1
  funext σ
  unfold CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff finCoeff
  unfold FiniteProbabilityMass.avg
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [FiniteProbabilityMass.tensorPrefixMass_weight_eq_finprod,
    FiniteOrthonormalEnsemble.tensorPrefixBasis_eq_finprod]
  simp only [Function.comp_apply, Equiv.apply_symm_apply,
    CompleteFiniteOrthonormalEnsemble.sequenceEnsemble, e, Equiv.symm_apply_apply]
  try ring

variable (P0 : FiniteProbabilityMass Ω) (b : Fin (m + 1) → Ω → ℝ) {N : ℕ}

/-- Linearity of `finCoeff`. -/
theorem finCoeff_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (G : ι → (Fin N → Ω) → ℝ)
    (σ : MultiIndex N m) :
    finCoeff P0 b (fun y => ∑ e ∈ s, c e * G e y) σ = ∑ e ∈ s, c e * finCoeff P0 b (G e) σ := by
  unfold finCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => by ring

theorem finCoeff_const_mul (c : ℝ) (G : (Fin N → Ω) → ℝ) (σ : MultiIndex N m) :
    finCoeff P0 b (fun y => c * G y) σ = c * finCoeff P0 b G σ := by
  unfold finCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- Precomposition with a coordinate permutation `x ↦ x ∘ π` permutes the coefficients. -/
theorem finCoeff_comp_perm (π : Equiv.Perm (Fin N)) (G : (Fin N → Ω) → ℝ) (σ : MultiIndex N m) :
    finCoeff P0 b (fun y => G (fun i => y (π i))) σ = finCoeff P0 b G (fun i => σ (π i)) := by
  unfold finCoeff
  let eπ : (Fin N → Ω) ≃ (Fin N → Ω) :=
    { toFun := fun y i => y (π i), invFun := fun y i => y (π.symm i),
      left_inv := fun y => by funext i; simp, right_inv := fun y => by funext i; simp }
  rw [← eπ.symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (fun i => eπ.symm y (π i)) = y := by funext i; simp [eπ]
  have h2 : ∏ l, P0.weight (eπ.symm y l) = ∏ l, P0.weight (y l) := by
    simp only [eπ, Equiv.coe_fn_symm_mk]
    exact Equiv.prod_comp π.symm (fun l => P0.weight (y l))
  have h3 : ∏ l, b (σ l) (eπ.symm y l) = ∏ i, b (σ (π i)) (y i) := by
    simp only [eπ, Equiv.coe_fn_symm_mk]
    rw [← Equiv.prod_comp π]
    simp
  dsimp only
  rw [h1, h2, h3]

/-- The model of `G ∘ π` is the coordinate-permuted model of `G`. -/
theorem finModel_comp_perm (π : Equiv.Perm (Fin N)) (G : (Fin N → Ω) → ℝ) :
    finModel P0 b (fun y => G (fun i => y (π i))) = (finModel P0 b G).permuteCoords π.symm := by
  unfold finModel Invariance.Mossel.MultilinearCoefficientModel.permuteCoords
  congr 1
  funext σ
  rw [finCoeff_comp_perm]
  rfl

theorem lowDegreeInfluence_finModel_comp_perm (π : Equiv.Perm (Fin N)) (G : (Fin N → Ω) → ℝ)
    (d : ℕ) (l : Fin N) :
    (finModel P0 b (fun y => G (fun i => y (π i)))).lowDegreeInfluence d l
      = (finModel P0 b G).lowDegreeInfluence d (π.symm l) := by
  rw [finModel_comp_perm, MultilinearCoefficientModel.lowDegreeInfluence_permuteCoords]

end FinModel

/-! ## Coefficient-level estimates -/

section CoeffLevel

variable {N m : ℕ}

open Invariance.Mossel.MultilinearCoefficientModel Probability ForMathlib

/-- **Convexity of low-degree influences.**  If the coefficients of `Q` are a convex combination
`∑ c_e (R e).coeff` of those of the `R e`, then each low-degree influence of `Q` is at most the
same convex combination of the low-degree influences of the `R e`. -/
theorem lowDegreeInfluence_le_convex {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc0 : ∀ e ∈ s, 0 ≤ c e) (hc1 : ∑ e ∈ s, c e = 1)
    (Q : MultilinearCoefficientModel N m) (R : ι → MultilinearCoefficientModel N m)
    (hQ : ∀ σ, Q.coeff σ = ∑ e ∈ s, c e * (R e).coeff σ) (d : ℕ) (l : Fin N) :
    Q.lowDegreeInfluence d l ≤ ∑ e ∈ s, c e * (R e).lowDegreeInfluence d l := by
  classical
  have hsq : ∀ σ, Q.coeffSq σ ≤ ∑ e ∈ s, c e * (R e).coeffSq σ := by
    intro σ
    unfold coeffSq
    rw [hQ σ]
    have := (Even.convexOn_pow (n := 2) even_two).map_sum_le hc0 hc1
      (p := fun e => (R e).coeff σ) (fun _ _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  unfold lowDegreeInfluence
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hdeg : ∀ e, (R e).degree σ = Q.degree σ := fun _ => rfl
  split_ifs with h
  · calc Q.coeffSq σ ≤ ∑ e ∈ s, c e * (R e).coeffSq σ := hsq σ
      _ = _ := Finset.sum_congr rfl fun e _ => by rw [if_pos (by rw [hdeg]; exact h)]
  · rw [Finset.sum_eq_zero fun e _ => by rw [if_neg (by rw [hdeg]; exact h), mul_zero]]

/-- Coefficient comparison under scaling and noise: if `Q'.coeff σ = s θ^{|σ|} Q.coeff σ` with
`0 ≤ θ ≤ 1`, then the degree-`≤ d` influences of `Q'` are at most `s²` times those of `Q`, its
degree-`≤ d` variance is at most `s² Var(Q)`, and its degree-`> d` variance is at most
`s² θ^{2d} Var(Q)`. -/
theorem scaledNoise_bounds (Q Q' : MultilinearCoefficientModel N m) {s θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : ∀ σ, Q'.coeff σ = s * θ ^ Q.degree σ * Q.coeff σ) (d : ℕ) :
    (∀ l, Q'.lowDegreeInfluence d l ≤ s ^ 2 * Q.lowDegreeInfluence d l) ∧
    Q'.lowDegreeVariance d ≤ s ^ 2 * Q.variance ∧
    Q'.highDegreeVariance d ≤ s ^ 2 * θ ^ (2 * d) * Q.variance := by
  have hsq : ∀ σ, Q'.coeffSq σ = s ^ 2 * (θ ^ Q.degree σ) ^ 2 * Q.coeffSq σ := by
    intro σ; unfold coeffSq; rw [h σ]; ring
  have hpow1 : ∀ σ, (θ ^ Q.degree σ) ^ 2 ≤ 1 := fun σ => by
    have := pow_le_one₀ hθ0 hθ1 (n := Q.degree σ)
    have := pow_nonneg hθ0 (Q.degree σ)
    nlinarith
  have hle : ∀ σ, Q'.coeffSq σ ≤ s ^ 2 * Q.coeffSq σ := fun σ => by
    rw [hsq σ]
    have := Q.coeffSq_nonneg σ
    have := sq_nonneg s
    have := hpow1 σ
    have : s ^ 2 * (θ ^ Q.degree σ) ^ 2 * Q.coeffSq σ ≤ s ^ 2 * 1 * Q.coeffSq σ := by
      apply mul_le_mul_of_nonneg_right _ (Q.coeffSq_nonneg σ)
      exact mul_le_mul_of_nonneg_left (hpow1 σ) (sq_nonneg s)
    linarith
  have hdeg : ∀ σ, Q'.degree σ = Q.degree σ := fun _ => rfl
  refine ⟨fun l => ?_, ?_, ?_⟩
  · unfold lowDegreeInfluence
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [hdeg]
    split_ifs
    · exact hle σ
    · simp
  · unfold lowDegreeVariance variance
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [hdeg]
    have := Q.coeffSq_nonneg σ
    split_ifs <;> first | exact hle σ | exact mul_nonneg (sq_nonneg s) this | simp
  · unfold highDegreeVariance variance
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [hdeg]
    split_ifs with h1 h2
    · -- degree > d forces σ ≠ 0
      exfalso
      rw [h2] at h1
      simp [degree, support, zeroMultiIndex] at h1
    · rw [hsq σ]
      have hp : (θ ^ Q.degree σ) ^ 2 ≤ θ ^ (2 * d) := by
        rw [← pow_mul, mul_comm]
        exact pow_le_pow_of_le_one hθ0 hθ1 (by omega)
      have := Q.coeffSq_nonneg σ
      have := sq_nonneg s
      have := mul_le_mul_of_nonneg_left hp (sq_nonneg s)
      nlinarith
    · simp
    · have := Q.coeffSq_nonneg σ
      have := pow_nonneg hθ0 (2 * d)
      positivity

theorem lowDegreeVariance_le_variance' (Q : MultilinearCoefficientModel N m) (d : ℕ) :
    Q.lowDegreeVariance d ≤ Q.variance := by
  rw [Q.variance_eq_lowDegreeVariance_add_highDegreeVariance d]
  linarith [Q.highDegreeVariance_nonneg d]

theorem variance_le_sum_coeffSq (Q : MultilinearCoefficientModel N m) :
    Q.variance ≤ ∑ σ, Q.coeffSq σ := by
  unfold variance
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs
  · exact Q.coeffSq_nonneg σ
  · exact le_rfl

end CoeffLevel

/-! ## Uniform one-coordinate mass on `[q]`: Parseval and the Bonami eigenrelation -/

section Uniform

variable {q : ℕ} [NeZero q] {m : ℕ}

/-- **Parseval** for the `Fin`-form model (on `Fin (n+1)` coordinates). -/
theorem sum_finCoeff_sq {P0 : FiniteProbabilityMass (Fin q)}
    (E0 : CompleteFiniteOrthonormalEnsemble P0 m) (n : ℕ) (G : (Fin (n + 1) → Fin q) → ℝ) :
    ∑ σ, (finModel P0 E0.ensemble.basis G).coeffSq σ
      = ∑ y : Fin (n + 1) → Fin q, (∏ l, P0.weight (y l)) * G y ^ 2 := by
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin q) n
  let e' := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) n
  have hmodel := prefixCoefficientModel_const_eq_finModel E0 n (G ∘ e)
  have hG : (G ∘ e) ∘ e.symm = G := by funext y; simp
  rw [hG] at hmodel
  rw [← hmodel]
  have hP := CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff_energy_eq_secondMoment
    (fun _ : ℕ => E0) n (G ∘ e)
  unfold ForMathlib.finiteVectorEnergy at hP
  unfold MultilinearCoefficientModel.coeffSq
  unfold CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
  simp only
  rw [e'.symm.sum_comp (fun a =>
    CompleteFiniteOrthonormalEnsemble.tensorPrefixCoeff (fun _ : ℕ => E0) n (G ∘ e) a ^ 2), hP]
  unfold FiniteProbabilityMass.secondMoment FiniteProbabilityMass.avg
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [FiniteProbabilityMass.tensorPrefixMass_weight_eq_finprod]
  simp [e]

/-- `Var(model G) ≤ 1` for `[0,1]`-valued `G` under a probability product weight. -/
theorem variance_finModel_le_one {P0 : FiniteProbabilityMass (Fin q)}
    (E0 : CompleteFiniteOrthonormalEnsemble P0 m) (n : ℕ) (G : (Fin (n + 1) → Fin q) → ℝ)
    (hG : ∀ y, 0 ≤ G y ∧ G y ≤ 1) :
    (finModel P0 E0.ensemble.basis G).variance ≤ 1 := by
  refine (variance_le_sum_coeffSq _).trans ?_
  rw [sum_finCoeff_sq]
  have hw : ∀ y : Fin (n + 1) → Fin q, 0 ≤ ∏ l, P0.weight (y l) :=
    fun y => Finset.prod_nonneg fun l _ => P0.nonneg _
  calc ∑ y : Fin (n + 1) → Fin q, (∏ l, P0.weight (y l)) * G y ^ 2
      ≤ ∑ y : Fin (n + 1) → Fin q, (∏ l, P0.weight (y l)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h1 : G y ^ 2 ≤ 1 := by nlinarith [hG y]
        nlinarith [hw y]
    _ = 1 := by
        rw [← Fintype.prod_sum (fun _ a => P0.weight a)]
        simp [P0.total]

/-- One-coordinate Bonami eigenrelation under the uniform mass. -/
theorem sum_weight_noiseKer_basis {P0 : FiniteProbabilityMass (Fin q)}
    (hP0 : ∀ a, P0.weight a = 1 / q) (E0 : FiniteOrthonormalEnsemble P0 m) (γ : ℝ)
    (a : Fin (m + 1)) (x : Fin q) :
    ∑ c, P0.weight c * noiseKer γ c x * E0.basis a c
      = P0.weight x * (if a = 0 then 1 else (1 - γ)) * E0.basis a x := by
  have hq : (q : ℝ) ≠ 0 := q_pos.ne'
  have havg := E0.avg_basis a
  unfold FiniteProbabilityMass.avg at havg
  simp_rw [hP0] at havg ⊢
  have hsum : ∑ c : Fin q, E0.basis a c = q * (if a = 0 then 1 else 0) := by
    rw [← havg, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_; field_simp
  unfold noiseKer
  have hexp : ∀ c, 1 / (q : ℝ) * ((1 - γ) * (if c = x then 1 else 0) + γ / q) * E0.basis a c
      = (1 - γ) / q * ((if c = x then 1 else 0) * E0.basis a c)
        + γ / q / q * E0.basis a c := by
    intro c; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases ha : a = 0
  · subst ha
    rw [E0.basis_zero]
    simp only [↓reduceIte]
    field_simp
    ring
  · simp only [ha, ↓reduceIte, mul_zero]
    field_simp
    ring

/-- **Bonami eigenrelation.**  Under the uniform one-coordinate mass, `T_γ` multiplies the
coefficient at `σ` by `(1-γ)^{|σ|}`. -/
theorem finCoeff_noiseOp {P0 : FiniteProbabilityMass (Fin q)} (hP0 : ∀ a, P0.weight a = 1 / q)
    (E0 : FiniteOrthonormalEnsemble P0 m) (γ : ℝ) {N : ℕ} (G : (Fin N → Fin q) → ℝ)
    (σ : MultiIndex N m) :
    finCoeff P0 E0.basis (noiseOp γ G) σ
      = (1 - γ) ^ (finModel P0 E0.basis G).degree σ * finCoeff P0 E0.basis G σ := by
  classical
  unfold finCoeff noiseOp
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hfac : ∀ x : Fin N → Fin q,
      ∑ y : Fin N → Fin q, (∏ l, P0.weight (y l)) * ((∏ l, noiseKer γ (y l) (x l)) * G x)
          * ∏ l, E0.basis (σ l) (y l)
        = G x * ∏ l, (P0.weight (x l) * (if σ l = 0 then 1 else (1 - γ))
            * E0.basis (σ l) (x l)) := by
    intro x
    have : ∀ y : Fin N → Fin q,
        (∏ l, P0.weight (y l)) * ((∏ l, noiseKer γ (y l) (x l)) * G x)
            * ∏ l, E0.basis (σ l) (y l)
          = G x * ∏ l, (P0.weight (y l) * noiseKer γ (y l) (x l) * E0.basis (σ l) (y l)) := by
      intro y
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    simp_rw [this, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun l c => P0.weight c * noiseKer γ c (x l) * E0.basis (σ l) c)]
    exact Finset.prod_congr rfl fun l _ => sum_weight_noiseKer_basis hP0 E0 γ (σ l) (x l)
  simp_rw [hfac]
  have hlam : ∀ x : Fin N → Fin q,
      G x * ∏ l, (P0.weight (x l) * (if σ l = 0 then 1 else (1 - γ)) * E0.basis (σ l) (x l))
        = (1 - γ) ^ (finModel P0 E0.basis G).degree σ
            * ((∏ l, P0.weight (x l)) * G x * ∏ l, E0.basis (σ l) (x l)) := by
    intro x
    have hdeg : ∏ l, (if σ l = 0 then (1 : ℝ) else (1 - γ))
        = (1 - γ) ^ (finModel P0 E0.basis G).degree σ := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      rfl
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hdeg]
    ring
  simp_rw [hlam]

/-- The mean is the zero coefficient. -/
theorem finCoeff_zero {P0 : FiniteProbabilityMass (Fin q)} (E0 : FiniteOrthonormalEnsemble P0 m)
    {N : ℕ} (G : (Fin N → Fin q) → ℝ) :
    finCoeff P0 E0.basis G (zeroMultiIndex N m) = ∑ y, (∏ l, P0.weight (y l)) * G y := by
  unfold finCoeff zeroMultiIndex
  simp [E0.basis_zero]

end Uniform

end Hardness.BhangaleKhot.AMSoundness
