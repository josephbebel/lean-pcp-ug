import Invariance.FKMW.Applications.HarmonicProjection.AllP
import Invariance.FKMW.Applications.HarmonicProjection.Corollary
import Invariance.FKMW.Applications.KindlerSafra.Compl

/-!
# Corollary 4.4 (harmonic projection) for every `p ∈ (0,1)`

`harmonic_projection_corollary` (Corollary 4.4 of Filmus–Kindler–Mossel–Wimmer) is stated, like
the paper (`d ≤ pn ≤ n/2`), for `p ≤ 1/2`.  Under
`x ↦ 1 - x`, `r ↦ n - r`, `p ↦ 1 - p` every quantity in the five items is invariant:

* cube side: `E_π`, `‖·‖_π`, `Var_π` (`endpointExpect_comp_oneSub`, `endpointNormSq_comp_oneSub`);
  the `μ_p` Fourier coefficients change by the sign `(-1)^{|A|}`
  (`cubeFourierCoeff_boolCompl`), so the level norms and `stab^c_ρ` are invariant;
* slice side: `f̃` of `F(1 - x)` on `([n] choose n-r)` is the complement of `f̃`
  (`harmonicProjectionSlice_oneSub`), and averages, norms and degree projections commute with
  complementation (`avg_complFun_eq`, `Johnson.degreeProj_complFun`);
* `hpErr` only sees `p(1-p)`.

`harmonic_projection_corollary_all_p` is `harmonic_projection_corollary` with `p ≤ 1/2` replaced by
`p < 1` and `d ≤ min(r, n-r)`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Boolean Slice Probability

open scoped BigOperators
open Invariance.FKMW

noncomputable section

variable {n : ℕ}

/-! ### Cube side -/

/-- Bit flip turns `μ_p` Fourier coefficients into `μ_{1-p}` ones, up to the sign `(-1)^{|A|}`. -/
lemma cubeFourierCoeff_boolCompl (p : ℝ) (g : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    MultilinearPoly.cubeFourierCoeff n (1 - p) (fun b => g (boolCompl b)) A =
      (-1) ^ A.card * MultilinearPoly.cubeFourierCoeff n p g A := by
  classical
  have hs : Real.sqrt ((1 - p) * (1 - (1 - p))) = Real.sqrt (p * (1 - p)) := by
    congr 1; ring
  have hchar : ∀ x : Fin n → Bool, MultilinearPoly.cubeCharacter n (1 - p) A x =
      (-1) ^ A.card * MultilinearPoly.cubeCharacter n p A (boolCompl x) := by
    intro x
    unfold MultilinearPoly.cubeCharacter
    rw [hs, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h : x i <;> simp [boolCompl, h] <;> ring
  have hw : ∀ x : Fin n → Bool, MultilinearPoly.cubeWeight n (1 - p) x =
      MultilinearPoly.cubeWeight n p (boolCompl x) := by
    intro x
    unfold MultilinearPoly.cubeWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h : x i <;> simp [boolCompl, h]
  unfold MultilinearPoly.cubeFourierCoeff MultilinearPoly.cubeInner
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (boolComplEquiv n) _ _ fun x => ?_
  simp only [boolComplEquiv, Equiv.coe_fn_mk]
  rw [hchar, hw]
  ring

/-- `E_{π_{1-p}}[G(1 - ·)] = E_{π_p}[G]` for both endpoints. -/
lemma endpointExpect_comp_oneSub (ep : Endpoint) (p : ℝ) (G : (Fin n → ℝ) → ℝ) :
    endpointExpect n ep (1 - p) (fun x => G (fun i => 1 - x i)) = endpointExpect n ep p G := by
  cases ep with
  | cube =>
    simp only [endpointExpect]
    rw [cubeMeanP_boolCompl n p (fun b => G (fun i => if b i then 1 else 0))]
    unfold cubeMeanP
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : (fun i => 1 - (if b i then (1 : ℝ) else 0)) =
        fun i => if boolCompl b i then 1 else 0 := by
      funext i
      cases h : b i <;> simp [boolCompl, h]
    simp only [hb]
  | gaussian =>
    simp only [endpointExpect, gaussianMeanP]
    have hs : Real.sqrt ((1 - p) * (1 - (1 - p))) = Real.sqrt (p * (1 - p)) := by
      congr 1; ring
    rw [hs]
    rw [← gaussianMean_comp_neg n (fun z => G (fun i => p + Real.sqrt (p * (1 - p)) * z i))]
    congr 1
    funext z
    congr 1
    funext i
    ring

lemma endpointVar_comp_oneSub (ep : Endpoint) (p : ℝ) (G : (Fin n → ℝ) → ℝ) :
    endpointVar n ep (1 - p) (fun x => G (fun i => 1 - x i)) = endpointVar n ep p G := by
  unfold endpointVar
  rw [endpointNormSq_comp_oneSub, endpointExpect_comp_oneSub]

/-- The cube values of `G(1 - ·)` are those of `G` at the flipped point. -/
lemma cubeValues_comp_oneSub (G : (Fin n → ℝ) → ℝ) :
    (fun b : Fin n → Bool => (fun x => G (fun i => 1 - x i)) (fun i => if b i then 1 else 0)) =
      fun b => (fun b' : Fin n → Bool => G (fun i => if b' i then 1 else 0)) (boolCompl b) := by
  funext b
  have hb : (fun i => 1 - (if b i then (1 : ℝ) else 0)) =
      fun i => if boolCompl b i then 1 else 0 := by
    funext i
    cases h : b i <;> simp [boolCompl, h]
  simp only [hb]

lemma endpointNormSq_charLevelPart_comp_oneSub (ep : Endpoint) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (ℓ : ℕ) (G : (Fin n → ℝ) → ℝ) :
    endpointNormSq n ep (1 - p) (charLevelPart n (1 - p) ℓ (fun x => G (fun i => 1 - x i))) =
      endpointNormSq n ep p (charLevelPart n p ℓ G) := by
  rw [endpointNormSq_charLevelPart ep (1 - p) (by linarith) (by linarith),
    endpointNormSq_charLevelPart ep p hp0 hp1, cubeValues_comp_oneSub]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [cubeFourierCoeff_boolCompl p (fun b' => G (fun i => if b' i then 1 else 0)) A, mul_pow,
    ← pow_mul, mul_comm A.card 2, pow_mul]
  norm_num

lemma endpointStab_comp_oneSub (ep : Endpoint) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (G : (Fin n → ℝ) → ℝ) :
    endpointStab n ep (1 - p) ρ (fun x => G (fun i => 1 - x i)) = endpointStab n ep p ρ G := by
  unfold endpointStab
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [endpointNormSq_charLevelPart_comp_oneSub ep p hp0 hp1]

/-! ### Slice side -/

lemma harmonicProjectionSlice_oneSub {r : ℕ} (hrn : r ≤ n) (F : MultilinearPoly n) :
    harmonicProjectionSlice (n - r) (MultilinearPoly.oneSub F) =
      Slice.complFun (n := n) (m := r) hrn (harmonicProjectionSlice r F) := by
  rw [harmonicProjectionSlice_eq, harmonicProjectionSlice_eq, sliceRestrict_oneSub hrn]

lemma sliceVar_complFun {r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ) :
    sliceVar (Slice.complFun (n := n) (m := r) hrn f) = sliceVar f := by
  unfold sliceVar
  rw [avg_complFun_eq hrn f]
  exact congrArg (fun z : ℝ => z - (avg f) ^ 2) (avg_complFun_eq hrn (fun S => f S ^ 2))

lemma sliceNormSq_degreeProj_complFun {r : ℕ} (hrn : r ≤ n) (s : ℕ) (f : Slice n r → ℝ) :
    sliceNormSq (degreeProj s (Slice.complFun (n := n) (m := r) hrn f)) =
      sliceNormSq (degreeProj s f) := by
  rw [Johnson.degreeProj_complFun (n := n) (k := r) hrn s f, sliceNormSq_complFun]

lemma sliceStabC_complFun {r : ℕ} (hrn : r ≤ n) (ρ : ℝ) (f : Slice n r → ℝ) :
    sliceStabC ρ (Slice.complFun (n := n) (m := r) hrn f) = sliceStabC ρ f := by
  unfold sliceStabC
  rw [Johnson.maxDeg_compl hrn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sliceNormSq_degreeProj_complFun]

lemma hpErr_one_sub (n : ℕ) (p : ℝ) (d : ℕ) : hpErr n (1 - p) d = hpErr n p d := by
  unfold hpErr
  congr 3
  ring

/-! ### The corollary for every `p` -/

/-- **Corollary 4.4 for every `p ∈ (0,1)`**, all five items with one constant (that of
`harmonic_projection_corollary`), for `d ≤ min(r, n-r)`. -/
theorem harmonic_projection_corollary_all_p :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → d ≤ n - r →
      ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p < 1 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint,
        |endpointExpect n ep p F.eval - avg (harmonicProjectionSlice r F)| ≤ C * hpErr n p d ∧
        |Real.sqrt (sliceNormSq (harmonicProjectionSlice r F)) -
          Real.sqrt (endpointNormSq n ep p F.eval)| ≤ C * hpErr n p d ∧
        |sliceVar (harmonicProjectionSlice r F) - endpointVar n ep p F.eval| ≤ C * hpErr n p d ∧
        (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
          |sliceStabC ρ (harmonicProjectionSlice r F) - endpointStab n ep p ρ F.eval| ≤
            C * hpErr n p d) ∧
        (∀ ℓ : ℕ, ℓ ≤ d →
          |Real.sqrt (sliceNormSq (degreeProj ℓ (harmonicProjectionSlice r F))) -
            Real.sqrt (endpointNormSq n ep p (charLevelPart n p ℓ F.eval))| ≤ C * hpErr n p d) := by
  obtain ⟨C, hC, h⟩ := harmonic_projection_corollary
  refine ⟨C, hC, ?_⟩
  intro n r d hdr hdr' p hp hp0 hp1 hnl F coords hcoords hdep hF1 ep
  rcases le_or_gt p (1 / 2) with hhalf | hhalf
  · exact h hdr p hp hp0 hhalf hnl F coords hcoords hdep hF1 ep
  -- `p > 1/2`: pass to `1 - p = (n-r)/n` and `F(1 - x)`
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hp; linarith
    · exact h0
  have hrn : r ≤ n := by
    by_contra hc
    have : (n : ℝ) < r := by exact_mod_cast not_le.mp hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : 1 < p := by rw [hp, lt_div_iff₀ hn']; linarith
    linarith
  have hp' : 1 - p = ((n - r : ℕ) : ℝ) / n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hp, Nat.cast_sub hrn]; field_simp
  have hq : (1 - p) * (1 - (1 - p)) = p * (1 - p) := by ring
  set F' := MultilinearPoly.oneSub F with hF'
  have hdep' : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F'.eval x = F'.eval y := by
    intro x y hxy
    rw [hF', MultilinearPoly.eval_oneSub, MultilinearPoly.eval_oneSub]
    exact hdep _ _ fun i hi => by rw [hxy i hi]
  have e2 : F'.eval = fun x => F.eval (fun i => 1 - x i) := by
    funext x; rw [hF', MultilinearPoly.eval_oneSub]
  have hF1' : endpointNormSq n Endpoint.cube (1 - p) F'.eval ≤ 1 := by
    rw [e2, endpointNormSq_comp_oneSub]; exact hF1
  have key := h hdr' (1 - p) hp' (by linarith) (by linarith) (by rw [hq]; exact hnl) F' coords
    hcoords hdep' hF1' ep
  rw [hpErr_one_sub, harmonicProjectionSlice_oneSub hrn, e2] at key
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [endpointExpect_comp_oneSub, avg_complFun_eq] at k1
  · rwa [endpointNormSq_comp_oneSub, sliceNormSq_complFun] at k2
  · rwa [endpointVar_comp_oneSub, sliceVar_complFun] at k3
  · intro ρ hρ0 hρ1
    have := k4 ρ hρ0 hρ1
    rwa [endpointStab_comp_oneSub ep p hp0 hp1, sliceStabC_complFun] at this
  · intro ℓ hℓ
    have := k5 ℓ hℓ
    rwa [endpointNormSq_charLevelPart_comp_oneSub ep p hp0 hp1,
      sliceNormSq_degreeProj_complFun] at this

end

end Applications

end

end Invariance.FKMW
