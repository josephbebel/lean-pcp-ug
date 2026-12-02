import Invariance.FKMW.Noise.Corollary
import Invariance.FKMW.Noise.ChiABEval
import Invariance.FKMW.Noise.GaussianPairProduct
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
open _root_.Finset Invariance.FKMW Slice.Fourier

/-!
# Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer is false for arbitrary degree

Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (CCC 2016),
claims, for every `p ∈ (0,1)`, constants `Zp, Cp` such that every `f` on the
slice `([n] choose pn)` with `Var f ≤ 1` and influences at most `τ ≤ ε^{Zp/δ}`, `n ≥ ε^{-Zp/δ}`,
satisfies `|E_π ψ(U_{1-δ} f) - E_ν ψ(U_{1-δ} f)| ≤ Cp C ε` for `π ∈ {𝒢_p, μ_p}` and `C`-Lipschitz
`ψ`. `CorInvarianceNoiseTex` states this verbatim (with `U_ρ = heatOp ρ`, see
`Invariance.FKMW.Noise.Syntactic`),
and `CorInvarianceNoiseTexGaussian` states its `𝒢_p` half alone. Both are false.

**Counterexample** (`noise_counterexample`): `p = 1/10`, `n = 10r`, `δ = 1/10`, `ψ = |·|`, and
`f = c · χ` with `χ = ∏_{i<r} (x_{aᵢ} - x_{bᵢ})` restricted to the slice, for disjoint `A`, `B` of size
`r`, and `c² = (min τ 1 / 4) · C(10r, r) / 2^r`.

* On the slice `χ² ∈ {0,1}` with `E_ν χ² = 2^r / C(10r, r)`, so `E_ν f² = min τ 1 / 4`: the variance
  is at most `1` and every influence is at most `4 E_ν f² ≤ τ`.
* `χ` is harmonic of pure degree `r`, so `U_{9/10} f = (9/10)^r f` and its harmonic extension is
  `(9/10)^r c χ`; the slice side `E_ν |U_{9/10} f| ≤ 1/2`.
* Under `𝒢_p` the pairs `x_{aᵢ} - x_{bᵢ} = √(p(1-p)) (z_{aᵢ} - z_{bᵢ})` are independent with
  `E|z_a - z_b| = 2/√π`, so `(E_{𝒢_p} |U_{9/10} f|)² = (min τ 1 / 4) · C(10r, r) · q^r` with
  `q = 0.81 · 0.09 · 2/π`. With `C(10r, r) ≥ (9e)^r / (e√r)` this is at least
  `(min τ 1 / (4e)) · a^r / √r` for `a = 9 e q > 1.13`, which is unbounded.

The proof's tail step assumes the `π`-norm of `(U_{1-δ} f)^{>d}` is controlled by its slice norm; at
degree `Θ(n)` and `p ≠ 1/2` the ratio `degreeDiagConst` is `exp(Θ(n))`. Correct versions are
`cor_invariance_noise_truncated` (every `p`, with the `π` side evaluated at the degree truncation),
`cor_invariance_noise_half` (`p = 1/2`) and `cor_invariance_noise_lowDegree` (low degree); see
`ERRATA.md` E129.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory
open Slice.YoungBasis

noncomputable section

section

section
open Probability Slice

/-! ### The printed statements -/

/-- Corollary 5.12 of Filmus–Kindler–Mossel–Wimmer as printed: arbitrary degree, both endpoints
`π ∈ {𝒢_p, μ_p}`. False (`not_corInvarianceNoiseTex`). -/
def CorInvarianceNoiseTex : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 →
  ∃ Zp Cp : ℝ, ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
    ∀ (f : Slice n r → ℝ), avg (fun S => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
    ∀ (τ : ℝ), (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
    ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C), LipschitzWith ⟨C, hC⟩ ψ →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      τ ≤ ε ^ (Zp / δ) → ε ^ (-(Zp / δ)) ≤ (n : ℝ) →
      ∀ ep : Endpoint,
        |endpointMean (n := n) (r := r) ep p (heatOp (1 - δ) f) ψ -
            avg (fun S => ψ (heatOp (1 - δ) f S))| ≤ Cp * C * ε

/-- The `𝒢_p` half of `CorInvarianceNoiseTex`. False (`not_corInvarianceNoiseTexGaussian`). -/
def CorInvarianceNoiseTexGaussian : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 →
  ∃ Zp Cp : ℝ, ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
    ∀ (f : Slice n r → ℝ), avg (fun S => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
    ∀ (τ : ℝ), (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
    ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C), LipschitzWith ⟨C, hC⟩ ψ →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      τ ≤ ε ^ (Zp / δ) → ε ^ (-(Zp / δ)) ≤ (n : ℝ) →
        |endpointMean (n := n) (r := r) Endpoint.gaussian p (heatOp (1 - δ) f) ψ -
            avg (fun S => ψ (heatOp (1 - δ) f S))| ≤ Cp * C * ε

/-- The printed statement implies its `𝒢_p` half. -/
lemma corInvarianceNoiseTexGaussian_of_tex (h : CorInvarianceNoiseTex) :
    CorInvarianceNoiseTexGaussian := by
  intro p hp0 hp1
  obtain ⟨Zp, Cp, hZ⟩ := h p hp0 hp1
  exact ⟨Zp, Cp, fun hrn hn hp f hV τ hi ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hN =>
    hZ hrn hn hp f hV τ hi ψ C hC hψ ε δ hε hε2 hδ hδ2 hτ hN Endpoint.gaussian⟩

/-! ### Influences are at most four times the second moment -/

/-- Every slice influence is at most `4 E f²`. -/
lemma sliceInfluence_le_four_mul_avg_sq {n r : ℕ} (f : Slice n r → ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) f i ≤ 4 * avg (fun S => f S ^ 2) := by
  classical
  have hpair : ∀ j : Fin n,
      pairwiseSliceInfluence (n := n) (r := r) f i j ≤ 4 * avg (fun S => f S ^ 2) := by
    intro j
    rw [pairwiseSliceInfluence_eq_avg_sub_permOnSlice_swap_sq]
    have hperm : avg (fun S : Slice n r => f ((Equiv.swap i j) • S) ^ 2) =
        avg (fun S => f S ^ 2) :=
      avg_perm_invariant (MulAction.toPermHom (Equiv.Perm (Fin n)) (Slice n r) (Equiv.swap i j))
        (fun S => f S ^ 2)
    unfold avg at hperm ⊢
    have hle : ∑ S : Slice n r, (f S - f ((Equiv.swap i j) • S)) ^ 2 ≤
        ∑ S : Slice n r, (2 * f S ^ 2 + 2 * f ((Equiv.swap i j) • S) ^ 2) :=
      Finset.sum_le_sum fun S _ => by nlinarith [sq_nonneg (f S + f ((Equiv.swap i j) • S))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    have hc : (0 : ℝ) ≤ Fintype.card (Slice n r) := Nat.cast_nonneg _
    calc (∑ S : Slice n r, (f S - f ((Equiv.swap i j) • S)) ^ 2) / Fintype.card (Slice n r)
        ≤ (2 * ∑ S : Slice n r, f S ^ 2 + 2 * ∑ S : Slice n r, f ((Equiv.swap i j) • S) ^ 2) /
            Fintype.card (Slice n r) := div_le_div_of_nonneg_right hle hc
      _ = 2 * ((∑ S : Slice n r, f S ^ 2) / Fintype.card (Slice n r)) +
            2 * ((∑ S : Slice n r, f ((Equiv.swap i j) • S) ^ 2) / Fintype.card (Slice n r)) := by
          ring
      _ = 4 * ((∑ S : Slice n r, f S ^ 2) / Fintype.card (Slice n r)) := by rw [hperm]; ring
  unfold sliceInfluence
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc 1 / (n : ℝ) * ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j
      ≤ 1 / (n : ℝ) * ∑ _j : Fin n, 4 * avg (fun S => f S ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpair j) (by positivity)
    _ = 4 * avg (fun S => f S ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ### The product polynomial `χ = ∏ (x_{aᵢ} - x_{bᵢ})` -/

section ChiAB

open Invariance.FKMW.YoungBasis

variable {n r : ℕ}

/-- On the slice `χ² ∈ {0,1}`, so `|χ| = χ²`. -/
lemma abs_restrictSlice_chiAB (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice n r) :
    |restrictSlice (n := n) (r := r) (chiAB A B) S| =
      (restrictSlice (n := n) (r := r) (chiAB A B) S) ^ 2 := by
  classical
  have h := restrictSlice_chiAB_sq_eq_indicator (r := r) A B hcard hdisj S
  set x := restrictSlice (n := n) (r := r) (chiAB A B) S
  split_ifs at h
  · have h2 : |x| ^ 2 = 1 := by rw [sq_abs]; exact h
    have h0 : 0 ≤ |x| := abs_nonneg x
    rw [h]
    nlinarith
  · have : x = 0 := pow_eq_zero_iff two_ne_zero |>.1 h
    simp [this]

/-- On the slice `χ² ≤ 1`, so `E_ν χ² ≤ 1`. -/
lemma avg_restrictSlice_chiAB_sq_le_one (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) :
    avg (fun S : Slice n r => (restrictSlice (n := n) (r := r) (chiAB A B) S) ^ 2) ≤ 1 := by
  classical
  have hpt : ∀ S : Slice n r, (restrictSlice (n := n) (r := r) (chiAB A B) S) ^ 2 ≤ 1 := by
    intro S
    rw [restrictSlice_chiAB_sq_eq_indicator (r := r) A B hcard hdisj S]
    split_ifs <;> norm_num
  unfold avg
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ S : Slice n r, (restrictSlice (n := n) (r := r) (chiAB A B) S) ^ 2
      ≤ ∑ _S : Slice n r, (1 : ℝ) := Finset.sum_le_sum fun S _ => hpt S
    _ = Fintype.card (Slice n r) := by simp

/-- The harmonic extension of `c χ` is `c · χ.eval`. -/
lemma harmonicExtension_smul_restrictSlice_chiAB (A B : Finset (Fin n)) (hrn : r ≤ n)
    (hdeg : A.card ≤ min r (n - r)) (c : ℝ) :
    harmonicExtension (n := n) (r := r) (c • restrictSlice (n := n) (r := r) (chiAB A B)) =
      fun x => c * (chiAB A B).eval x := by
  rw [harmonicExtension_smul hrn, harmonicExtension_restrictSlice_eq_eval hrn _ (chiAB_harmonic A B)
    (MultilinearPoly.hasDegreeAtMost_mono hdeg (chiAB_hasDegreeAtMost A B))]
  rfl

/-- `χ` has pure degree `|A|`, so `U_ρ (c χ) = ρ^{|A|} c χ`. -/
lemma heatOp_smul_restrictSlice_chiAB (A B : Finset (Fin n)) (hr : 0 < r) (hrn : r < n)
    (hdeg : A.card ≤ min r (n - r)) (ρ c : ℝ) :
    heatOp ρ (c • restrictSlice (n := n) (r := r) (chiAB A B)) =
      (ρ ^ A.card * c) • restrictSlice (n := n) (r := r) (chiAB A B) := by
  set f := c • restrictSlice (n := n) (r := r) (chiAB A B) with hf
  have hHE : harmonicExtension (n := n) (r := r) f = (c • chiAB A B).eval := by
    rw [hf, harmonicExtension_smul_restrictSlice_chiAB A B hrn.le hdeg c]
    funext x
    simp [Boolean.eval_smul]
  have h1 := toMultilinearPoly_harmonicExtension_heatOp hr hrn ρ f
  rw [hHE, toMultilinearPoly_eval_eq] at h1
  have hscale : MultilinearPoly.scaleByCard ρ (c • chiAB A B) = (ρ ^ A.card * c) • chiAB A B := by
    ext S
    simp only [MultilinearPoly.scaleByCard_coeff, Boolean.coeff_smul]
    by_cases hS : S.card = A.card
    · rw [hS]; ring
    · have h0 : (chiAB A B).coeff S = 0 := chiAB_hasPureDegree A B S hS
      rw [h0]; ring
  rw [hscale] at h1
  calc heatOp ρ f
      = restrictSlice (n := n) (r := r)
          (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) (heatOp ρ f))) :=
        (restrictSlice_toMultilinearPoly_harmonicExtension _).symm
    _ = restrictSlice (n := n) (r := r) ((ρ ^ A.card * c) • chiAB A B) := by rw [h1]
    _ = _ := map_smul _ _ _

/-- `E_{𝒢_p} |χ| = (√(p(1-p)) · 2/√π)^{|A|}`. -/
lemma gaussianMeanP_abs_chiAB_eval (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (p : ℝ) :
    gaussianMeanP n p (fun x => |(chiAB A B).eval x|) =
      (Real.sqrt (p * (1 - p)) * (2 / Real.sqrt π)) ^ A.card := by
  have hfun : (fun x => |(chiAB A B).eval x|) = fun x : Fin n → ℝ =>
      ∏ i : Fin A.card, |x (A.orderEmbOfFin rfl i) - x (B.orderEmbOfFin hcard.symm i)| := by
    funext x
    rw [chiAB_eval_eq_prod A B hcard hdisj x, Finset.abs_prod]
  rw [hfun]
  refine gaussianMeanP_prod_abs_sub_pairs p (fun i => A.orderEmbOfFin rfl i)
    (fun i => B.orderEmbOfFin hcard.symm i) (A.orderEmbOfFin rfl).injective
    (B.orderEmbOfFin hcard.symm).injective ?_
  intro i j h
  have ha : A.orderEmbOfFin rfl i ∈ A := Finset.orderEmbOfFin_mem A rfl i
  have hb : B.orderEmbOfFin hcard.symm j ∈ B := Finset.orderEmbOfFin_mem B hcard.symm j
  rw [h] at ha
  exact Finset.disjoint_left.mp hdisj ha hb

end ChiAB

/-! ### Growth of `C(10r, r)` -/

/-- `r! ≤ e √r (r/e)^r` for `r ≥ 1` (the Stirling sequence decreases from `e/√2`). -/
lemma factorial_le_exp_one_mul_sqrt_mul_pow (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt r * (r / Real.exp 1) ^ r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hpos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    positivity
  rw [div_le_iff₀ hpos] at h
  have hs : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  calc (((m + 1).factorial : ℕ) : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := h
    _ = _ := by rw [hs]; field_simp

/-- `C(10r, r) ≥ (9e)^r / (e √r)` for `r ≥ 1`. -/
lemma choose_ten_mul_ge (r : ℕ) (hr : 1 ≤ r) :
    (9 * Real.exp 1) ^ r / (Real.exp 1 * Real.sqrt r) ≤ ((10 * r).choose r : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) r (10 * r)
  have hcast : (((10 * r + 1 - r : ℕ) : ℝ)) = 9 * r + 1 := by
    rw [show 10 * r + 1 - r = 9 * r + 1 by omega]
    push_cast; ring
  rw [hcast] at h
  refine le_trans ?_ h
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hX : 0 < (r / Real.exp 1 : ℝ) ^ r := by positivity
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hrR
  have hf := factorial_le_exp_one_mul_sqrt_mul_pow r hr
  have h9 : (9 * (r : ℝ)) ^ r = (9 * Real.exp 1) ^ r * (r / Real.exp 1) ^ r := by
    rw [← mul_pow]; congr 1; field_simp
  calc (9 * Real.exp 1) ^ r / (Real.exp 1 * Real.sqrt r)
      = (9 * (r : ℝ)) ^ r / (Real.exp 1 * Real.sqrt r * (r / Real.exp 1) ^ r) := by
        rw [h9, mul_div_mul_right _ _ hX.ne']
    _ ≤ (9 * (r : ℝ) + 1) ^ r / (Real.exp 1 * Real.sqrt r * (r / Real.exp 1) ^ r) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) r)
          (by positivity)
    _ ≤ (9 * (r : ℝ) + 1) ^ r / (r.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos r) hf

/-- The per-`r` Gaussian growth factor `q = 0.81 · 0.09 · 2/π` at `p = 1/10`, `ρ = 9/10`. -/
def noiseCounterRatio : ℝ := 81 / 100 * (9 / 100) * (2 / π)

/-- `9 e q > 1`. -/
lemma one_lt_nine_exp_one_mul_noiseCounterRatio : 1 < 9 * Real.exp 1 * noiseCounterRatio := by
  have he := Real.exp_one_gt_d9
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  unfold noiseCounterRatio
  rw [show 9 * Real.exp 1 * (81 / 100 * (9 / 100) * (2 / π)) =
      (9 * Real.exp 1 * (81 / 100 * (9 / 100) * 2)) / π by ring, one_lt_div hpi0]
  nlinarith

/-- `C(10r, r) q^r ≥ a^r / (e √r)` with `a = 9 e q`. -/
lemma choose_mul_ratio_pow_ge (r : ℕ) (hr : 1 ≤ r) :
    (9 * Real.exp 1 * noiseCounterRatio) ^ r / (Real.exp 1 * Real.sqrt r) ≤
      ((10 * r).choose r : ℝ) * noiseCounterRatio ^ r := by
  have hq : 0 < noiseCounterRatio := by unfold noiseCounterRatio; positivity
  have h := mul_le_mul_of_nonneg_right (choose_ten_mul_ge r hr) (pow_nonneg hq.le r)
  calc (9 * Real.exp 1 * noiseCounterRatio) ^ r / (Real.exp 1 * Real.sqrt r)
      = (9 * Real.exp 1) ^ r / (Real.exp 1 * Real.sqrt r) * noiseCounterRatio ^ r := by
        rw [mul_pow]; ring
    _ ≤ _ := h

/-- `K a^r / √r` is eventually above any `T`, for `K > 0`, `a > 1`. -/
lemma exists_le_mul_pow_div_sqrt (K a T : ℝ) (hK : 0 < K) (ha : 1 < a) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ r : ℕ, R ≤ r → T ≤ K * a ^ r / Real.sqrt r := by
  set L := T / (K * (a - 1)) with hL
  refine ⟨⌈L ^ 2⌉₊ + 1, by omega, fun r hr => ?_⟩
  have hrR : (L ^ 2 : ℝ) < r := by
    have := Nat.le_ceil (L ^ 2)
    have : ((⌈L ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
    push_cast at this
    linarith
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (sq_nonneg L) hrR
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hLs : L ≤ Real.sqrt r := by
    calc L ≤ |L| := le_abs_self L
      _ = Real.sqrt (L ^ 2) := (Real.sqrt_sq_eq_abs L).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hrR.le
  have hpow : 1 + (r : ℝ) * (a - 1) ≤ a ^ r := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ a - 1 by linarith) r
    simpa using this
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  have hka : 0 < K * (a - 1) := mul_pos hK (by linarith)
  have ha1' : a - 1 ≠ 0 := by linarith
  have hT : T = L * (K * (a - 1)) := by rw [hL]; field_simp
  rw [le_div_iff₀ hsr, hT]
  calc L * (K * (a - 1)) * Real.sqrt r ≤ Real.sqrt r * (K * (a - 1)) * Real.sqrt r := by
        gcongr
    _ = K * (a - 1) * (Real.sqrt r * Real.sqrt r) := by ring
    _ = K * (r * (a - 1)) := by rw [hsq]; ring
    _ ≤ K * a ^ r := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        linarith

/-! ### The counterexample -/

/-- **Counterexample to Corollary 5.12 at arbitrary degree.** At `p = 1/10`, `δ = 1/10`,
`ψ = |·|`: for every `τ > 0` and `M` there is `R` such that for every `r ≥ R` some `f` on
`Slice (10r) r` has variance at most `1`, all influences at most `τ`, and
`E_{𝒢_p} |U_{9/10} f| - E_ν |U_{9/10} f| ≥ M`. -/
theorem noise_counterexample (τ : ℝ) (hτ : 0 < τ) (M : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ r : ℕ, R ≤ r → ∃ f : Slice (10 * r) r → ℝ,
      avg (fun S => f S ^ 2) - (avg f) ^ 2 ≤ 1 ∧
      (∀ i : Fin (10 * r), sliceInfluence (n := 10 * r) (r := r) f i ≤ τ) ∧
      M ≤ gaussianMeanP (10 * r) (1 / 10) (fun x =>
          |harmonicExtension (n := 10 * r) (r := r) (heatOp (9 / 10) f) x|) -
        avg (fun S => |heatOp (9 / 10) f S|) := by
  classical
  set τ' := min τ 1 with hτ'
  have hτ'0 : 0 < τ' := lt_min hτ one_pos
  have hτ'1 : τ' ≤ 1 := min_le_right _ _
  have hτ'τ : τ' ≤ τ := min_le_left _ _
  set a := 9 * Real.exp 1 * noiseCounterRatio with ha
  have ha1 : 1 < a := one_lt_nine_exp_one_mul_noiseCounterRatio
  set M' := max M 0 + 1 / 2 with hM'
  have hM'0 : 0 < M' := by have := le_max_right M 0; linarith
  obtain ⟨R, hR1, hR⟩ := exists_le_mul_pow_div_sqrt (τ' / (4 * Real.exp 1)) a (M' ^ 2)
    (by positivity) ha1
  refine ⟨R, hR1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans hR1 hr
  have hr0 : 0 < r := hr1
  have hrn : r < 10 * r := by omega
  obtain ⟨A, B, hA, hB, hdisj⟩ :=
    YoungBasis.exists_disjoint_finsets_card_eq_of_two_mul_le (n := 10 * r) (s := r) (by omega)
  have hcard : A.card = B.card := by rw [hA, hB]
  have hdeg : A.card ≤ min r (10 * r - r) := by rw [hA]; exact le_min le_rfl (by omega)
  set χ : Slice (10 * r) r → ℝ := restrictSlice (n := 10 * r) (r := r) (YoungBasis.chiAB A B)
    with hχ
  set Cn : ℝ := ((10 * r).choose r : ℝ) with hCn
  have hCn0 : 0 < Cn := by
    rw [hCn]; exact_mod_cast Nat.choose_pos (by omega)
  set u := avg (fun S => χ S ^ 2) with hu
  have hu_eq : u = 2 ^ r / Cn := by
    rw [hu, hχ, YoungBasis.avg_restrictSlice_chiAB_sq A B hcard hdisj (by rw [hA]), hA]
    simp [hCn]
  have hu1 : u ≤ 1 := avg_restrictSlice_chiAB_sq_le_one A B hcard hdisj
  have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
  set c := Real.sqrt (τ' / 4 * Cn / 2 ^ r) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = τ' / 4 * Cn / 2 ^ r := Real.sq_sqrt (by positivity)
  have hcu : c ^ 2 * u = τ' / 4 := by
    rw [hc2, hu_eq]; field_simp
  -- averages of constant multiples
  have avg_cmul : ∀ (k : ℝ) (g : Slice (10 * r) r → ℝ), avg (fun S => k * g S) = k * avg g := by
    intro k g
    unfold avg
    rw [← Finset.mul_sum, mul_div_assoc]
  set f : Slice (10 * r) r → ℝ := c • χ with hf
  have hf2 : avg (fun S => f S ^ 2) = τ' / 4 := by
    have : (fun S => f S ^ 2) = fun S => c ^ 2 * χ S ^ 2 := by
      funext S; simp [hf, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [this, avg_cmul, ← hu, hcu]
  refine ⟨f, ?_, ?_, ?_⟩
  · -- variance
    have := sq_nonneg (avg f)
    rw [hf2]; linarith
  · -- influences
    intro i
    calc sliceInfluence (n := 10 * r) (r := r) f i ≤ 4 * avg (fun S => f S ^ 2) :=
          sliceInfluence_le_four_mul_avg_sq f i
      _ = τ' := by rw [hf2]; ring
      _ ≤ τ := hτ'τ
  · -- the gap
    set t := (9 / 10 : ℝ) ^ r * c with ht
    have ht0 : 0 ≤ t := by positivity
    have htc : t ≤ c := by
      have : (9 / 10 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc t = (9 / 10 : ℝ) ^ r * c := rfl
        _ ≤ 1 * c := mul_le_mul_of_nonneg_right this hc0
        _ = c := one_mul c
    have hheat : heatOp (9 / 10) f = t • χ := by
      rw [hf, hχ, heatOp_smul_restrictSlice_chiAB A B hr0 hrn hdeg, hA]
    -- slice side
    have hslice : avg (fun S => |heatOp (9 / 10) f S|) = t * u := by
      have : (fun S => |heatOp (9 / 10) f S|) = fun S => t * χ S ^ 2 := by
        funext S
        rw [hheat, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0, hχ,
          abs_restrictSlice_chiAB A B hcard hdisj S]
      rw [this, avg_cmul]
    have hslice_le : t * u ≤ 1 / 2 := by
      have h1 : (t * u) ^ 2 ≤ c ^ 2 * u := by
        have : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht0 htc 2
        have hu2 : u ^ 2 ≤ u := by nlinarith
        calc (t * u) ^ 2 = t ^ 2 * u ^ 2 := by ring
          _ ≤ c ^ 2 * u := mul_le_mul this hu2 (sq_nonneg _) (sq_nonneg _)
      rw [hcu] at h1
      have : 0 ≤ t * u := mul_nonneg ht0 hu0
      nlinarith
    -- Gaussian side
    set W := Real.sqrt (1 / 10 * (1 - 1 / 10)) * (2 / Real.sqrt π) with hW
    have hW0 : 0 ≤ W := by positivity
    have hgauss : gaussianMeanP (10 * r) (1 / 10) (fun x =>
        |harmonicExtension (n := 10 * r) (r := r) (heatOp (9 / 10) f) x|) = t * W ^ r := by
      rw [hheat, hχ, harmonicExtension_smul_restrictSlice_chiAB A B hrn.le hdeg t]
      have : (fun x : Fin (10 * r) → ℝ => |t * (YoungBasis.chiAB A B).eval x|) =
          fun x => t * |(YoungBasis.chiAB A B).eval x| := by
        funext x; rw [abs_mul, abs_of_nonneg ht0]
      rw [this]
      unfold gaussianMeanP
      simp only [Gaussian.gaussianMean, _root_.gaussianMean]
      rw [integral_const_mul]
      have h2 := gaussianMeanP_abs_chiAB_eval A B hcard hdisj (1 / 10)
      unfold gaussianMeanP at h2
      simp only [Gaussian.gaussianMean, _root_.gaussianMean] at h2
      rw [h2, hA]
    have hW2 : W ^ 2 = 9 / 100 * (4 / π) := by
      rw [hW, mul_pow, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
    have hG2 : (t * W ^ r) ^ 2 = τ' / 4 * (Cn * noiseCounterRatio ^ r) := by
      have e1 : (t * W ^ r) ^ 2 = c ^ 2 * ((81 / 100) * W ^ 2) ^ r := by
        rw [ht, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_pow (81 / 100 : ℝ)]
        rw [show (81 / 100 : ℝ) ^ r = ((9 / 10 : ℝ) ^ 2) ^ r by norm_num, ← pow_mul, ← pow_mul]
        ring
      rw [e1, hc2, hW2]
      have e2 : ((81 / 100 : ℝ) * (9 / 100 * (4 / π))) ^ r = 2 ^ r * noiseCounterRatio ^ r := by
        rw [← mul_pow]; congr 1; unfold noiseCounterRatio; ring
      rw [e2]
      have : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp
    have hbound : M' ^ 2 ≤ (t * W ^ r) ^ 2 := by
      rw [hG2]
      have h1 := hR r hr
      have h2 := choose_mul_ratio_pow_ge r hr1
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 (by exact_mod_cast hr0)
      calc M' ^ 2 ≤ τ' / (4 * Real.exp 1) * a ^ r / Real.sqrt r := h1
        _ = τ' / 4 * (a ^ r / (Real.exp 1 * Real.sqrt r)) := by field_simp
        _ ≤ τ' / 4 * (Cn * noiseCounterRatio ^ r) :=
            mul_le_mul_of_nonneg_left (by rw [hCn]; exact h2) (by positivity)
    have hG : M' ≤ t * W ^ r :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hbound
    rw [hgauss, hslice]
    have := le_max_left M 0
    linarith

/-! ### The printed statements are false -/

lemma lipschitzWith_one_abs_real : LipschitzWith ⟨1, zero_le_one⟩ (fun x : ℝ => |x|) := by
  have h : LipschitzWith 1 (fun x : ℝ => |x|) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  exact h

/-- The `𝒢_p` half of the printed Corollary 5.12 is false (at `p = 1/10`). -/
theorem not_corInvarianceNoiseTexGaussian : ¬ CorInvarianceNoiseTexGaussian := by
  intro h
  obtain ⟨Zp, Cp, hZ⟩ := h (1 / 10) (by norm_num) (by norm_num)
  set ε : ℝ := 1 / 4 with hε
  set δ : ℝ := 1 / 10 with hδ
  set τ : ℝ := ε ^ (Zp / δ) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨R, hR1, hR⟩ := noise_counterexample τ hτ0 (Cp / 4 + 1)
  set N : ℝ := ε ^ (-(Zp / δ)) with hN
  set r : ℕ := max R ⌈N⌉₊ with hr
  have hrR : R ≤ r := le_max_left _ _
  have hr1 : 1 ≤ r := le_trans hR1 hrR
  obtain ⟨f, hV, hinf, hgap⟩ := hR r hrR
  have hrn : r ≤ 10 * r := by omega
  have hn0 : 0 < 10 * r := by omega
  have hp : (1 / 10 : ℝ) = (r : ℝ) / ((10 * r : ℕ) : ℝ) := by
    have : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    push_cast; field_simp
  have hNn : N ≤ ((10 * r : ℕ) : ℝ) := by
    have h1 : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
    have h2 : (⌈N⌉₊ : ℝ) ≤ r := by exact_mod_cast le_max_right R ⌈N⌉₊
    have h3 : (r : ℝ) ≤ ((10 * r : ℕ) : ℝ) := by exact_mod_cast hrn
    linarith
  have hmain := hZ (n := 10 * r) (r := r) hrn hn0 hp f hV τ hinf (fun x => |x|) 1 zero_le_one
    lipschitzWith_one_abs_real ε δ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hNn
  have hρ : (1 : ℝ) - δ = 9 / 10 := by rw [hδ]; norm_num
  rw [hρ] at hmain
  simp only [endpointMean] at hmain
  have := (abs_le.1 hmain).2
  rw [hε] at this
  linarith

/-- The printed Corollary 5.12 (arbitrary degree, both endpoints) is false. -/
theorem not_corInvarianceNoiseTex : ¬ CorInvarianceNoiseTex := fun h =>
  not_corInvarianceNoiseTexGaussian (corInvarianceNoiseTexGaussian_of_tex h)

end

end

end

end Invariance.FKMW
