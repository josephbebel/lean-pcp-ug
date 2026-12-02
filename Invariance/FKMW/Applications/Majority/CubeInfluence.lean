import Invariance.FKMW.Applications.Majority.Stablest
import Invariance.FKMW.Theorem.CubeInfluenceRemark

/-!
# Majority is Stablest with cube influences (Theorem 6.3, second sentence)

Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice*, Theorem 6.3:

> The condition `Inf^s_i[f] ≤ τ` for all `i ∈ [n]` can be replaced by the condition
> `Inf^c_i[f]_{μ_p} ≤ τ` for all `i ∈ [n]`.

Here `f` is identified with its harmonic multilinear extension `f̃` (the first line of the paper's
proof), so `Inf^c_i[f]_{μ_p}` is `cubeInfluenceBool n p (harmonicExtensionBool f) i`.

## Formal statement

`majority_is_stablest_cubeInfluence` is `majority_is_stablest` with the influence hypothesis
replaced, and nothing else changed: the same corrections (`α = max(τ, 1/n)`, `α ≤ 1/4`, see
`majority_is_stablest`), the same constants-first quantifier order (`C'` from `ρ`, `C` from
`p, ρ`, both before `n`, `f`, `τ`).

## Proof

The cube-influence form of Theorem 5.8 (its last sentence) cannot be applied to `f` itself: its
comparison `Inf^s_i[g] ≤ 8p(1-p) Inf^c_i[g̃] + 80 d/n`
(`sliceInfluence_le_cubeInfluenceBool_harmonicExtensionBool`) costs the degree `d` of `g`, and
`f` has arbitrary degree.  The Majority proof, however, only uses influences of the degree-`≤ D`
dampings `g = ∑_{s ≤ D} c_s f^{=s}` (`|c_s| ≤ 1`) to which the invariance principle is applied
(`stab_le_of_eps_trunc`, `D ≤ M log(1/ε)/ε`).  For those:

* the `μ_p` Fourier coefficient of `g̃` at `A` is `c_{|A|}` times that of `f̃`
  (`cubeFourierCoeff_harmonicExtension_dampOp`: the cube level-`ℓ` part of `f̃` is the harmonic
  extension of `f^{=ℓ}`), so `Inf^c_i[g̃] ≤ Inf^c_i[f̃] ≤ τ`
  (`cubeInfluenceBool_harmonicExtensionBool_dampOp_le`);
* hence `Inf^s_i[g] ≤ 2τ + 80 M log(1/ε)/(ε n)` (`sliceInfluence_dampOp_le_cube`), which is below
  the slice threshold `ε^{Z₀/ε}` of `stab_le_of_eps_trunc` once `τ, 1/n ≤ ε^{Z/ε}` for a larger `Z`
  (`cubeRate_arith`).

The final choice of `ε` is `le_add_majorityRate_of_eps`, shared with `majority_is_stablest`.
-/

namespace Invariance.FKMW

section

namespace Applications

namespace Majority
open Boolean Slice Probability Gaussian

open Slice.Fourier
open Invariance.FKMW

noncomputable section

variable {n r : ℕ}

/-- Damping by `|c_s| ≤ 1` does not increase the cube influences of the harmonic extension. -/
lemma cubeInfluenceBool_harmonicExtensionBool_dampOp_le (hr : 0 < r) (hrn : r < n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ → ℝ) (hc : ∀ s, |c s| ≤ 1) (f : Slice n r → ℝ)
    (i : Fin n) :
    MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (dampOp c f)) i ≤
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  unfold MultilinearPoly.cubeInfluenceBool
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
  split_ifs
  · have e := cubeFourierCoeff_harmonicExtension_dampOp hr hrn p hp0 hp1 c f A
    change (MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension (dampOp c f) (fun i => if x i then 1 else 0)) A) ^ 2 ≤
      (MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) A) ^ 2
    rw [e, mul_pow]
    have h1 : c A.card ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hc A.card, abs_nonneg (c A.card)]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  · exact le_rfl

/-- **Slice influence of a low-degree damping from cube influences of `f̃`.**  If `|c_s| ≤ 1` and
`c_s = 0` for `s > d`, then `Inf^s_i[∑ c_s f^{=s}] ≤ 8p(1-p) Inf^c_i[f̃] + 80 d/n`, provided
`n ≥ 8d²/(p(1-p))` and `f ∈ [0,1]`. -/
lemma sliceInfluence_dampOp_le_cube (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ → ℝ) (hc : ∀ s, |c s| ≤ 1) (d : ℕ)
    (hcd : ∀ s, d < s → c s = 0) (hn8 : 8 * (d : ℝ) ^ 2 / (p * (1 - p)) ≤ n)
    (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S ∧ f S ≤ 1) (i : Fin n) :
    sliceInfluence (dampOp c f) i ≤
      8 * (p * (1 - p)) * MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i +
        80 * (d : ℝ) / n := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hn : (0 : ℝ) < n := by exact_mod_cast hr.trans hrn
  set d' : ℕ := min d (maxDeg n r) with hd'
  have hd'd : (d' : ℝ) ≤ d := by exact_mod_cast Nat.min_le_left _ _
  have hd'max : d' ≤ harmonicExtensionDegree (dampOp c f) := Nat.min_le_right _ _
  have hdeg : ∀ s : ℕ, d' < s → degreeProj s (dampOp c f) = 0 := by
    intro s hs
    rcases lt_or_ge d s with h | h
    · exact degreeProj_dampOp_eq_zero hr hrn c d hcd f s h
    · have hms : maxDeg n r < s := by rw [hd'] at hs; omega
      exact SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s hms _
  have hn8' : 8 * (d' : ℝ) ^ 2 / (p * (1 - p)) ≤ n := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hpq.le) hn8
    have : (0 : ℝ) ≤ d' := Nat.cast_nonneg _
    nlinarith
  have hVar : avg (fun S => dampOp c f S ^ 2) - (avg (dampOp c f)) ^ 2 ≤ 1 := by
    have h1 := l2NormSq_dampOp_le_mul hr hrn c 1 (fun s _ => hc s) f
    have h2 := l2NormSq_le_one_of_mem_Icc f hf
    rw [l2NormSq_eq_avg_sq] at h1
    nlinarith [sq_nonneg (avg (dampOp c f))]
  have h := sliceInfluence_le_cubeInfluenceBool_harmonicExtensionBool hrn.le (dampOp c f) d'
    hd'max hdeg p hp hp0 hp1 hn8' hVar i
  have hcube := cubeInfluenceBool_harmonicExtensionBool_dampOp_le hr hrn p hp0 hp1 c hc f i
  have h80 : 80 * (d' : ℝ) / n ≤ 80 * (d : ℝ) / n :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 8 * (p * (1 - p)))
  linarith

/-- Arithmetic of the threshold change: with `W = 16M²/q + 160M + 3`, `u ≥ 1`, the cube regime
`τ ≤ e^{-(Z₀+W)u}`, `n ≥ e^{(Z₀+W)u}` gives the slice regime `2τ + 80Mu/n ≤ e^{-Z₀u}` and the
degree condition `n ≥ 8(Mu)²/q`. -/
lemma cubeRate_arith (Z₀ M u q τ nr : ℝ) (hZ₀ : 0 ≤ Z₀) (hM : 0 ≤ M) (hu : 1 ≤ u) (hq : 0 < q)
    (hτ : τ ≤ Real.exp (-((Z₀ + (16 * M ^ 2 / q + 160 * M + 3)) * u)))
    (hn : Real.exp ((Z₀ + (16 * M ^ 2 / q + 160 * M + 3)) * u) ≤ nr) :
    2 * τ + 80 * (M * u) / nr ≤ Real.exp (-(Z₀ * u)) ∧ 8 * (M * u) ^ 2 / q ≤ nr := by
  set W : ℝ := 16 * M ^ 2 / q + 160 * M + 3 with hW
  have hW0 : 0 ≤ 16 * M ^ 2 / q := by positivity
  have hW3 : 3 ≤ W := by rw [hW]; nlinarith
  set a : ℝ := Real.exp (Z₀ * u) with ha
  set E : ℝ := Real.exp (W * u) with hE
  have ha1 : 1 ≤ a := Real.one_le_exp (by nlinarith)
  have hWu : 0 ≤ W * u := by nlinarith
  have hE1 : 1 + W * u ≤ E := by linarith [Real.add_one_le_exp (W * u)]
  have hE2 : 1 + W * u + (W * u) ^ 2 / 2 ≤ E := Real.quadratic_le_exp_of_nonneg hWu
  have hE0 : 0 < E := Real.exp_pos _
  have hsplit : Real.exp ((Z₀ + W) * u) = a * E := by
    rw [ha, hE, ← Real.exp_add]; ring_nf
  have hsplit' : Real.exp (-((Z₀ + W) * u)) = (a * E)⁻¹ := by
    rw [Real.exp_neg, hsplit]
  have hneg : Real.exp (-(Z₀ * u)) = a⁻¹ := Real.exp_neg _
  rw [hsplit'] at hτ
  rw [hsplit] at hn
  rw [hneg]
  have haE : 0 < a * E := by positivity
  have hnpos : 0 < nr := lt_of_lt_of_le haE hn
  have hEn : E ≤ nr := le_trans (le_mul_of_one_le_left hE0.le ha1) hn
  constructor
  · -- `2τ ≤ 1/(2a)` since `E ≥ 4`; `80Mu/n ≤ 1/(2a)` since `E ≥ Wu ≥ 160Mu`
    have h4 : 4 ≤ E := by nlinarith
    have h1 : 2 * τ ≤ (2 * a)⁻¹ := by
      calc 2 * τ ≤ 2 * (a * E)⁻¹ := by linarith
        _ ≤ (2 * a)⁻¹ := by
          rw [show 2 * (a * E)⁻¹ = 2 / (a * E) by ring, inv_eq_one_div,
            div_le_div_iff₀ haE (by positivity)]
          nlinarith
    have h160 : 160 * (M * u) ≤ E := by
      have : 160 * M * u ≤ W * u := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [hW]; linarith
      nlinarith
    have h2 : 80 * (M * u) / nr ≤ (2 * a)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hnpos (by positivity)]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ M * u) (sub_nonneg.mpr ha1)]
    calc 2 * τ + 80 * (M * u) / nr ≤ (2 * a)⁻¹ + (2 * a)⁻¹ := add_le_add h1 h2
      _ = a⁻¹ := by field_simp; ring
  · -- `8(Mu)²/q ≤ (Wu)²/2 ≤ E ≤ n`
    have hWq : 16 * M ^ 2 / q ≤ W ^ 2 := by nlinarith
    have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
    have : 8 * (M * u) ^ 2 / q = (16 * M ^ 2 / q) * u ^ 2 / 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hWq hu0
    have e : (W * u) ^ 2 = W ^ 2 * u ^ 2 := by ring
    nlinarith

/-- **Theorem 6.3, cube-influence form, as at the end of the paper's proof**: as
`stab_le_of_eps`, with `Inf^c_i[f̃]_{μ_p} ≤ τ` in place of `Inf^s_i[f] ≤ τ`.  There are
`Z, K ≥ 0` such that for `0 < ε ≤ 1/2`, `τ ≤ ε^{Z/ε}` and `n ≥ ε^{-Z/ε}`,
`stab^s_ρ[f] ≤ Γ_ρ(E f) + Kε`. -/
theorem stab_le_of_eps_cube (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∃ Z K : ℝ, 0 ≤ Z ∧ 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ τ) →
      τ ≤ Real.exp (-(Z * (Real.log (1 / ε) / ε))) →
      Real.exp (Z * (Real.log (1 / ε) / ε)) ≤ n →
      sliceNoiseStability (n := n) (m := r) ρ f ≤ borelGamma ρ (avg f) + K * ε := by
  obtain ⟨Z₀, K, M, hZ₀, hK, hM, hcore⟩ := stab_le_of_eps_trunc p hp0 hp1 ρ hρ0 hρ1
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hpq4 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  refine ⟨Z₀ + (16 * M ^ 2 / (p * (1 - p)) + 160 * M + 3), K, by positivity, hK, ?_⟩
  intro ε hε0 hε12 n r hrn hn hp f hf τ hτ hτZ hnZ
  obtain ⟨hr, hrn'⟩ := r_pos_lt_of_p hrn hn p hp0 hp1 hp
  set u : ℝ := Real.log (1 / ε) / ε with hu
  have hu1 : 1 ≤ u := (one_le_logInv_div ε hε0 hε12).1
  obtain ⟨hslice, hn8⟩ := cubeRate_arith Z₀ M u (p * (1 - p)) τ n hZ₀ hM hu1 hpq hτZ hnZ
  refine hcore ε hε0 hε12 hrn hn hp f hf (2 * τ + 80 * (M * u) / n) ?_ hslice ?_
  · intro d hd c hc hcd i
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hn8d : 8 * (d : ℝ) ^ 2 / (p * (1 - p)) ≤ n := by
      refine le_trans (div_le_div_of_nonneg_right ?_ hpq.le) hn8
      nlinarith
    have h := sliceInfluence_dampOp_le_cube hr hrn' p hp hp0 hp1 c hc d hcd hn8d f hf i
    have hci := hτ i
    have hc0 := cubeInfluenceBool_nonneg_of_mem_Ioo n p hp0 hp1 (harmonicExtensionBool f) i
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h80 : 80 * (d : ℝ) / n ≤ 80 * (M * u) / n :=
      div_le_div_of_nonneg_right (by linarith) hn'.le
    have : 8 * (p * (1 - p)) *
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ 2 * τ := by
      nlinarith
    linarith
  · exact le_trans (Real.exp_le_exp.mpr (by
      have : 0 ≤ (16 * M ^ 2 / (p * (1 - p)) + 160 * M + 3) * u := by positivity
      nlinarith)) hnZ

/-- **Theorem 6.3, cube-influence form, strong** (no `O(1/n)` term): as
`majority_is_stablest_strong` with `Inf^c_i[f̃]_{μ_p} ≤ τ` in place of `Inf^s_i[f] ≤ τ`; `C`
depends only on `p` and `ρ`. -/
theorem majority_is_stablest_cubeInfluence_strong (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ τ) →
        max τ (1 / (n : ℝ)) ≤ 1 / 4 →
        sliceNoiseStability (n := n) (m := r) ρ f ≤
          borelGamma ρ (avg f) + C * majorityRate (max τ (1 / (n : ℝ))) := by
  obtain ⟨Z, K, -, -, hcore⟩ := stab_le_of_eps_cube p hp0 hp1 ρ hρ0 hρ1
  refine ⟨majorityConst Z K, majorityConst_nonneg Z K, ?_⟩
  intro n r hrn hn hp f hf τ hτ hα
  obtain ⟨hr, hrn'⟩ := r_pos_lt_of_p hrn hn p hp0 hp1 hp
  exact le_add_majorityRate_of_eps Z K hn τ _ _ hα
    (stab_le_borelGamma_add_quarter hr hrn' ρ hρ0 hρ1 f hf)
    (fun ε hε0 hε12 hτZ hnZ => hcore ε hε0 hε12 hrn hn hp f hf τ hτ hτZ hnZ)

/-- **Theorem 6.3, second sentence**: the condition
`Inf^s_i[f] ≤ τ` can be replaced by `Inf^c_i[f]_{μ_p} ≤ τ`, the `μ_p` cube influence of the
harmonic multilinear extension of `f`.  Same shape and corrections as `majority_is_stablest`
(`α = max(τ, 1/n) ≤ 1/4`; `C'` depends on `ρ` only, `C` on `p, ρ`, both before `n, f, τ`); the
proof takes `C' = 0`. -/
theorem majority_is_stablest_cubeInfluence (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ p : ℝ, 0 < p → p < 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ (f : Slice n r → ℝ), (∀ S, 0 ≤ f S ∧ f S ≤ 1) →
      ∀ τ : ℝ, (∀ i, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ τ) →
        max τ (1 / (n : ℝ)) ≤ 1 / 4 →
        sliceNoiseStability (n := n) (m := r) ρ f ≤
          borelGamma ρ (avg f) + C * majorityRate (max τ (1 / (n : ℝ))) + C' / n := by
  refine ⟨0, le_rfl, fun p hp0 hp1 => ?_⟩
  obtain ⟨C, hC, h⟩ := majority_is_stablest_cubeInfluence_strong ρ hρ0 hρ1 p hp0 hp1
  refine ⟨C, hC, fun hrn hn hp f hf τ hτ hα => ?_⟩
  simpa using h hrn hn hp f hf τ hτ hα

end

end Majority

end Applications

end

end Invariance.FKMW
