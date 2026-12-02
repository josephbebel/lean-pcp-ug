import Invariance.Mossel.Ensemble.GramSchmidt
import Hardness.BhangaleKhot.AM.UniformARIT
import Hardness.BhangaleKhot.AM.Fourier

/-!
# Austrin–Mossel soundness: the invariance step

This file proves the invariance step of the Austrin–Mossel soundness proof (Lemma 6.2 of
Bhangale–Khot, *UG-hardness to NP-hardness by Losing Half*) for the noisy law
`ν = (1-ε)𝒟 + ε·uniform` itself.  It applies Mossel's bound on products of low-influence
functions over pairwise-independent spaces, in the form with constants uniform in the tensor
length (`aritStability_roleFunctions_uniform_constants`), to the un-noised law `μ` of
`Hardness.BhangaleKhot.AM.Noise`, and transfers the result to `ν` through the exact smoothing
identity.  The result `am_invariance` reads:

for `[0,1]`-valued `G₁, …, G_k` on `[q]^L` (`L ≥ 2`) whose low-degree influences (of degree
`smoothedTruncationPowerDegree c K τ`) are all at most `τ < 1/2`,

  `|E_{z ~ ν^L} ∏ⱼ Gⱼ(z_{·j}) − ∏ⱼ E_{unif} Gⱼ| ≤ (k+1)^k C τ^{cγ/K}`

with `γ = amGamma k q ε` and `c, C, K > 0` depending only on `(k, q, P, 𝒟, ε)`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.AMSoundness

open Probability Probability Hardness.BhangaleKhot.PairwiseIndependent Probability
open Invariance.Mossel

variable {q : ℕ} [NeZero q] {k : ℕ} {P : (Fin k → Fin q) → Bool}

/-! ## The law `μ` as a finite probability mass -/

/-- The un-noised law `μ = muWeight D ε (amGamma k q ε)` as a `FiniteProbabilityMass`. -/
def amMass (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    FiniteProbabilityMass (Fin k → Fin q) where
  weight := muWeight D ε (amGamma k q ε)
  nonneg t := by
    have := muWeight_ge D hε0 hε1 t
    have : 0 < ε / (2 * (q : ℝ) ^ k) := by have := q_pos (q := q); positivity
    linarith
  total := sum_muWeight D ε (by linarith [amGamma_le_half (k := k) (q := q) hε0.le hε1])

theorem amGamma_ne_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : amGamma k q ε ≠ 1 := by
  have := amGamma_le_half (k := k) (q := q) hε0.le hε1; intro h; linarith

/-- The coordinate (role) marginals of `μ`. -/
abbrev amMarg (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin k) :
    FiniteProbabilityMass (Fin q) :=
  Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal (amMass D hε0 hε1) i

theorem amMarg_weight (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin k)
    (a : Fin q) : (amMarg D hε0 hε1 i).weight a = 1 / q := by
  have h := mu_marg D ε (amGamma_ne_one (k := k) (q := q) hε0 hε1) i a
  rw [← h]
  show (∑ x : Fin k → Fin q, if x i = a then muWeight D ε (amGamma k q ε) x else 0) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem amMass_pair_weight (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {i j : Fin k} (hij : i ≠ j) (a b : Fin q) :
    (Invariance.Mossel.FiniteProbabilityMass.coordinatePairMass (amMass D hε0 hε1) i j).weight (a, b) = 1 / (q : ℝ) ^ 2 := by
  have h := mu_pair D ε (amGamma_ne_one (k := k) (q := q) hε0 hε1) hij a b
  rw [← h]
  show (∑ x : Fin k → Fin q,
    if (x i, x j) = (a, b) then muWeight D ε (amGamma k q ε) x else 0) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

theorem amMass_pairwise (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (i j : Fin k) (hij : i ≠ j) :
    Invariance.Mossel.FiniteProbabilityMass.pairwiseIndependent (Invariance.Mossel.FiniteProbabilityMass.coordinatePairMass (amMass D hε0 hε1) i j) := by
  intro a b
  have hq : (q : ℝ) ≠ 0 := q_pos.ne'
  show _ = (∑ y : Fin q, _) * (∑ x : Fin q, _)
  simp_rw [amMass_pair_weight D hε0 hε1 hij]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem amMarg_pos (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin k)
    (a : Fin q) : 0 < (amMarg D hε0 hε1 i).weight a := by
  rw [amMarg_weight]; have := q_pos (q := q); positivity

/-- The complete orthonormal ensemble of each role marginal (Gram–Schmidt). -/
def amEns (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin k) :
    CompleteFiniteOrthonormalEnsemble (amMarg D hε0 hε1 i) (Fintype.card (Fin q) - 1) :=
  Invariance.Mossel.FiniteBasis.completeFiniteOrthonormalEnsemble _ (amMarg_pos D hε0 hε1 i)

/-- The basis-index decoding `Fin (M+1) ≃ Option (Fin k × Fin m)` sending `0` to `none`. -/
def amDecode (k m : ℕ) : Fin (k * m + 1) ≃ Option (Fin k × Fin m) :=
  let e : Fin (k * m + 1) ≃ Option (Fin k × Fin m) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  e.trans (Equiv.swap (e 0) none)

theorem amDecode_zero (k m : ℕ) : amDecode k m 0 = none := by
  simp [amDecode]

/-! ## Tensor-word / `Fin`-function translation -/

theorem tensorPrefixMass_avg_eq {X : Type*} [Fintype X] (Pseq : ℕ → FiniteProbabilityMass X)
    (n : ℕ) (F : FiniteProbabilityMass.NonemptyTensorPowerType X n → ℝ) :
    (FiniteProbabilityMass.tensorPrefixMass Pseq n).avg F
      = ∑ y : Fin (n + 1) → X, (∏ l : Fin (n + 1), (Pseq l).weight (y l))
          * F ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv X n).symm y) := by
  unfold FiniteProbabilityMass.avg
  rw [← (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv X n).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FiniteProbabilityMass.tensorPrefixMass_weight_eq_finprod]
  simp

/-! ## The invariance step -/

theorem exp_bound_of_one_sub {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (d : ℕ) :
    (1 - γ) ^ (2 * d) ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
  have hb : 1 - γ ≤ Real.exp (-γ) := Real.one_sub_le_exp_neg γ
  have h0' : 0 ≤ 1 - γ := by linarith
  calc (1 - γ) ^ (2 * d) = ((1 - γ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ (Real.exp (-γ) ^ d) ^ 2 := by
        gcongr
    _ = (Real.exp (-γ * d)) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- **Invariance step of Lemma 6.2 for the noisy law.**  For `0 < ε ≤ 1` there are
`c, C, K > 0` such that for every `τ ∈ (0, 1/2)` and every `[0,1]`-valued `G₁, …, G_k` on
`[q]^(n+2)` whose degree-`smoothedTruncationPowerDegree c K τ` influences are all at most `τ`,
`|E_{z ~ ν} ∏ⱼ Gⱼ(z_{·j}) − ∏ⱼ E_{unif} Gⱼ| ≤ (k+1)^k C τ^{c γ / K}`, `γ = amGamma k q ε`. -/
theorem am_invariance (D : PairwiseDist k q P) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
      ∀ (n : ℕ) (G : Fin k → (Fin (n + 1 + 1) → Fin q) → ℝ),
        (∀ j y, 0 ≤ G j y ∧ G j y ≤ 1) →
        (∀ j l, (finModel (amMarg D hε0 hε1 j) (amEns D hε0 hε1 j).ensemble.basis (G j)
            ).lowDegreeInfluence (smoothedTruncationPowerDegree c K τ) l ≤ τ) →
        |∑ z : Fin (n + 1 + 1) → Fin k → Fin q,
            (∏ l, noisyWeight D ε (z l)) * ∏ j, G j (fun l => z l j)
          - ∏ j, ∑ y : Fin (n + 1 + 1) → Fin q, (1 / (q : ℝ)) ^ (n + 1 + 1) * G j y|
          ≤ ((k : ℝ) + 1) ^ k * C * τ ^ (c * amGamma k q ε / K) := by
  classical
  set γ := amGamma k q ε with hγdef
  have hγ0 : 0 < γ := amGamma_pos hε0
  have hγh : γ ≤ 1 / 2 := amGamma_le_half hε0.le hε1
  have hγ1 : γ ≠ 1 := amGamma_ne_one hε0 hε1
  set μ := amMass D hε0 hε1 with hμ
  set α : ℝ := ε / (2 * (q : ℝ) ^ k) with hα
  have hqpos := q_pos (q := q)
  have hαpos : 0 < α := by positivity
  have hatomS : ∀ _t : ℕ, Invariance.MOO.nonzeroAtomMassAtLeast μ α :=
    fun _ ω _ => muWeight_ge D hε0 hε1 ω
  have hatomT : ∀ _t : ℕ, Invariance.MOO.nonzeroAtomMassAtLeast
      (Invariance.Mossel.FiniteProbabilityMass.piProductMass (fun i : Fin k => Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal μ i)) α := by
    intro _ ω _
    show α ≤ ∏ i : Fin k, (Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal μ i).weight (ω i)
    simp_rw [show ∀ i, (Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal μ i).weight (ω i) = 1 / q from
      fun i => amMarg_weight D hε0 hε1 i (ω i)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hα, div_pow, one_pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hqpos k]
  obtain ⟨K0, hK0⟩ := aritStability_roleFunctions_uniform_constants
    (I := Fin k) (Omega := Fin q) (m := Fintype.card (Fin q) - 1)
    (M := k * (Fintype.card (Fin q) - 1)) (k := k)
    (fun _ => μ) (fun _ i => amEns D hε0 hε1 i)
    (fun _ i j hij => amMass_pairwise D hε0 hε1 i j hij)
    (Equiv.refl (Fin k)) (amDecode k (Fintype.card (Fin q) - 1))
    (amDecode_zero k _) hatomS hatomT hαpos
  set K := max K0 1 with hK
  obtain ⟨c, C, hc, hC, H⟩ := hK0 K (le_max_left _ _)
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨c, C, K, hc, hC, hKpos, ?_⟩
  intro τ hτ0 hτ1 n G hG hinf
  set d := smoothedTruncationPowerDegree c K τ with hd
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin q) (n + 1)
  let s : ℝ := 1 / ((k : ℝ) + 1)
  have hs0 : 0 < s := by positivity
  let f : Fin k → FiniteProbabilityMass.NonemptyTensorPowerType (Fin q) (n + 1) → ℝ :=
    fun i x => s * noiseOp γ (G i) (e x)
  have hfIcc : ∀ i y, 0 ≤ f i y ∧ f i y ≤ 1 := by
    intro i y
    have h := noiseOp_mem_Icc hγ0.le (by linarith) (hG i) (e y)
    have hs1 : s ≤ 1 := by
      show 1 / ((k : ℝ) + 1) ≤ 1
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact ⟨mul_nonneg hs0.le h.1, by nlinarith [h.1, h.2]⟩
  -- the model of each `f i`
  have hmodel : ∀ i,
      CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun _ : ℕ => amEns D hε0 hε1 ((Equiv.refl (Fin k)) i)) (n + 1)
          (f ((Equiv.refl (Fin k)) i))
        = finModel (amMarg D hε0 hε1 i) (amEns D hε0 hε1 i).ensemble.basis
            (fun y => s * noiseOp γ (G i) y) := by
    intro i
    rw [prefixCoefficientModel_const_eq_finModel]
    congr 1
    funext y
    simp [f, e]
  have hcoeff : ∀ i σ,
      (finModel (amMarg D hε0 hε1 i) (amEns D hε0 hε1 i).ensemble.basis
          (fun y => s * noiseOp γ (G i) y)).coeff σ
        = s * (1 - γ) ^ (finModel (amMarg D hε0 hε1 i) (amEns D hε0 hε1 i).ensemble.basis
            (G i)).degree σ
          * (finModel (amMarg D hε0 hε1 i) (amEns D hε0 hε1 i).ensemble.basis (G i)).coeff σ := by
    intro i σ
    simp only [finModel_coeff]
    rw [finCoeff_const_mul, finCoeff_noiseOp (fun a => amMarg_weight D hε0 hε1 i a)]
    ring
  have hbounds := fun i => scaledNoise_bounds _ _ (by linarith : (0 : ℝ) ≤ 1 - γ)
    (by linarith) (hcoeff i) d
  have hvar : ∀ i, (finModel (amMarg D hε0 hε1 i) (amEns D hε0 hε1 i).ensemble.basis
      (G i)).variance ≤ 1 := fun i =>
    variance_finModel_le_one (amEns D hε0 hε1 i) (n + 1) (G i) (hG i)
  have hks : (k : ℝ) * s ^ 2 ≤ 1 := by
    show (k : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have Hn := H n f hfIcc γ τ hγ0 (by linarith) hτ0 hτ1
  dsimp only at Hn
  have hinf' : ∀ t : Fin (n + 1 + 1),
      (∑ j : Fin k,
        (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun _ : ℕ => amEns D hε0 hε1 ((Equiv.refl (Fin k)) j)) (n + 1)
          (f ((Equiv.refl (Fin k)) j))).lowDegreeInfluence d t) ≤ τ := by
    intro t
    simp_rw [hmodel]
    calc ∑ j : Fin k, (finModel (amMarg D hε0 hε1 j) (amEns D hε0 hε1 j).ensemble.basis
          (fun y => s * noiseOp γ (G j) y)).lowDegreeInfluence d t
        ≤ ∑ _j : Fin k, s ^ 2 * τ := Finset.sum_le_sum fun j _ =>
          ((hbounds j).1 t).trans (mul_le_mul_of_nonneg_left (hinf j t) (sq_nonneg s))
      _ = (k * s ^ 2) * τ := by simp; ring
      _ ≤ 1 * τ := mul_le_mul_of_nonneg_right hks hτ0.le
      _ = τ := one_mul τ
  have hlow' :
      (∑ j : Fin k,
        (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun _ : ℕ => amEns D hε0 hε1 ((Equiv.refl (Fin k)) j)) (n + 1)
          (f ((Equiv.refl (Fin k)) j))).lowDegreeVariance d) ≤ 1 := by
    simp_rw [hmodel]
    calc ∑ j : Fin k, (finModel (amMarg D hε0 hε1 j) (amEns D hε0 hε1 j).ensemble.basis
          (fun y => s * noiseOp γ (G j) y)).lowDegreeVariance d
        ≤ ∑ _j : Fin k, s ^ 2 * 1 := Finset.sum_le_sum fun j _ =>
          (hbounds j).2.1.trans (mul_le_mul_of_nonneg_left (hvar j) (sq_nonneg s))
      _ = k * s ^ 2 := by simp
      _ ≤ 1 := hks
  have hhigh' :
      (∑ j : Fin k,
        (CompleteFiniteOrthonormalEnsemble.prefixCoefficientModel
          (fun _ : ℕ => amEns D hε0 hε1 ((Equiv.refl (Fin k)) j)) (n + 1)
          (f ((Equiv.refl (Fin k)) j))).highDegreeVariance d)
        ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
    simp_rw [hmodel]
    have hθ : 0 ≤ (1 - γ) ^ (2 * d) := pow_nonneg (by linarith) _
    calc ∑ j : Fin k, (finModel (amMarg D hε0 hε1 j) (amEns D hε0 hε1 j).ensemble.basis
          (fun y => s * noiseOp γ (G j) y)).highDegreeVariance d
        ≤ ∑ _j : Fin k, s ^ 2 * (1 - γ) ^ (2 * d) * 1 := Finset.sum_le_sum fun j _ =>
          (hbounds j).2.2.trans (mul_le_mul_of_nonneg_left (hvar j)
            (mul_nonneg (sq_nonneg s) hθ))
      _ = (k * s ^ 2) * (1 - γ) ^ (2 * d) := by simp; ring
      _ ≤ 1 * (1 - γ) ^ (2 * d) := mul_le_mul_of_nonneg_right hks hθ
      _ ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) := by
          rw [one_mul]; exact exp_bound_of_one_sub hγ0.le (by linarith) d
  have Hb := Hn hinf' hlow' hhigh'
  -- translate both sides
  have hLHS : (FiniteProbabilityMass.tensorPrefixMass (fun _ : ℕ => μ) (n + 1)).avg
        (fun x => ∏ i : Fin k, f i (Invariance.Mossel.FiniteProbabilityMass.tensorRoleProjection i (n + 1) x))
      = s ^ k * ∑ z : Fin (n + 1 + 1) → Fin k → Fin q,
          (∏ l, noisyWeight D ε (z l)) * ∏ j, G j (fun l => z l j) := by
    rw [tensorPrefixMass_avg_eq, smoothing_identity D ε hγ1 G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hproj : ∀ i, e (Invariance.Mossel.FiniteProbabilityMass.tensorRoleProjection i (n + 1)
        ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin k → Fin q) (n + 1)).symm z))
          = fun l => z l i := by
      intro i; funext l
      rw [FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_tensorRoleProjection]
      simp
    simp only [f, hproj, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [show (∏ l, μ.weight (z l)) = ∏ l, muWeight D ε γ (z l) from rfl]
    ring
  have hRHS : ∀ i : Fin k,
      (FiniteProbabilityMass.tensorPrefixMass
          (fun _ : ℕ => Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal μ i) (n + 1)).avg (f i)
        = s * ∑ y : Fin (n + 1 + 1) → Fin q, (1 / (q : ℝ)) ^ (n + 1 + 1) * G i y := by
    intro i
    rw [tensorPrefixMass_avg_eq]
    have hw : ∀ y : Fin (n + 1 + 1) → Fin q,
        ∏ l, (Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal μ i).weight (y l) = (1 / (q : ℝ)) ^ (n + 1 + 1) := by
      intro y
      simp_rw [show ∀ a, (Invariance.Mossel.FiniteProbabilityMass.coordinateMarginal μ i).weight a = 1 / q from
        fun a => amMarg_weight D hε0 hε1 i a]
      simp
    simp_rw [hw]
    simp only [f, Equiv.apply_symm_apply, e]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_noiseOp]
    ring
  rw [hLHS] at Hb
  simp_rw [hRHS] at Hb
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_sub, abs_mul, abs_of_pos (pow_pos hs0 k)] at Hb
  have hsk : s ^ k * ((k : ℝ) + 1) ^ k = 1 := by
    have h1 : s * ((k : ℝ) + 1) = 1 := by
      show 1 / ((k : ℝ) + 1) * ((k : ℝ) + 1) = 1
      field_simp
    rw [← mul_pow, h1, one_pow]
  calc _ = ((k : ℝ) + 1) ^ k * (s ^ k * |_|) := by rw [← mul_assoc, mul_comm _ (s ^ k), hsk,
        one_mul]
    _ ≤ ((k : ℝ) + 1) ^ k * (C * τ ^ (c * γ / K)) :=
        mul_le_mul_of_nonneg_left Hb (by positivity)
    _ = _ := by ring

end Hardness.BhangaleKhot.AMSoundness
