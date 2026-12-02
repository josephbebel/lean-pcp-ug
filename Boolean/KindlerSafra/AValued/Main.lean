import Boolean.KindlerSafra.AValued.Dichotomy

/-!
# Kindler–Safra on the p-biased cube for `A`-valued functions (Filmus, Theorem 3.6)

For a finite nonempty `A ⊂ ℝ`, an `A`-valued `f` with `tail_t(f) ≤ ε` is within squared `L²(μ_p)`
distance `O(ε)` of an `A`-valued `O(1)`-junta `h`, and `Pr[f ≠ h] = O(ε)`; all constants depend only
on `A, a, b, t` (uniform for `p ∈ [a, b]`). This is the `A`-valued form of Theorem 3.6 of Yuval
Filmus's note *A simple proof of the Kindler–Safra theorem* (2022):
`ks_main_uniform_A` and `kindler_safra_cube_uniform_A`.

## Proof outline

* **Lemma 3.2** (`influence_stage_A`): a set `J`, `|J| = O(1)`, outside of which every
  restriction `f_z` has all influences `O(ε)`; also `tail_t(f_z) = O(ε)`.
* **Lemmas 3.3 + 3.4, merged** (`variance_le_of_lowInfluence_A`): an `A`-valued `u` with
  `tail_t(u) ≤ M_t ε` and all influences `≤ C_i ε` has `Var u ≤ K_v ε`. Filmus' note proves the
  variance dichotomy `Var = O(ε) ∨ Var = Ω(1)` (Lemma 3.3, via a product cube) and then rules out
  the large case by invariance (Lemma 3.4). We skip the dichotomy: if `Var u > K_v ε`, run the
  Lemma 3.4 argument, in the corrected form of `Boolean.KindlerSafra.Main` (applied to the
  low-degree truncation), *at the scale `Var u`* (`false_of_large_variance_A` with
  `c₀ := Var u`). The normalised truncation `(u^{≤t} - m)/σ` has influences
  `≤ 2 C_i ε / Var u < 2 C_i / K_v` and Chebyshev error `≤ 2 M_t ε / (γ₀² Var u)`; both are small
  once `K_v` is large, while some `v ∈ A` carries mass `≥ 1/|A|` (`exists_atom_mass`),
  contradicting the small-ball estimate `smallBall_finset`. No product cube is needed.
* **Lemma 3.5** (`expect_sq_sub_juntaAvg`): `E(f - g₀)² = ∑_z wt(z) Var(f_z)`.
* **Theorem 3.6**: round `g₀` to a nearest element of `A` (`roundTo`), at most quadrupling the
  distance; `Pr[f ≠ h] ≤ sepConst A · E(f - h)²` since distinct elements of `A` are separated.
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### Lemma 3.4 at an arbitrary variance scale -/

/-- The core of Lemma 3.4 (in the corrected form of `Boolean.KindlerSafra.Main`) for a function
`u` with an atom of mass `≥ q`: if a normalised low-degree low-influence function never puts mass
`> q/4` on a `γ₀`-ball, then `u` with small tail and small influences cannot have variance
`≥ c₀`. (`false_of_large_variance` is the case `q = 1/2` for Boolean `u`.) -/
theorem false_of_large_variance_A (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ)
    {γ₀ τ c₀ q : ℝ} (hγ₀ : 0 < γ₀) (hc₀ : 0 < c₀) (hq : 0 < q)
    (SB : ∀ g : Finset (Fin n) → ℝ, (∀ S : Finset (Fin n), t < S.card → fhat p g S = 0) →
      Boolean.Friedgut.expect p g = 0 → Boolean.Friedgut.expect p (fun x => g x ^ 2) = 1 → (∀ i, inf p i g ≤ τ) →
      ∀ w : ℝ, Boolean.Friedgut.expect p (fun x => if |g x - w| ≤ γ₀ then 1 else 0) ≤ q / 4)
    {u : Finset (Fin n) → ℝ} {v : ℝ} (hv : q ≤ Boolean.Friedgut.expect p (fun x => if u x = v then 1 else 0))
    (hvar : c₀ ≤ variance p u)
    (htail : tailWeight p t u ≤ c₀ / 2)
    (htail2 : tailWeight p t u / (γ₀ * Real.sqrt (c₀ / 2)) ^ 2 ≤ q / 8)
    (hinf : ∀ i, inf p i u ≤ τ * (c₀ / 2)) : False := by
  set h := lowPart p t u with hh
  have hVh : variance p h = variance p u - tailWeight p t u := variance_lowPart hp0 hp1 t u
  have hVpos : c₀ / 2 ≤ variance p h := by linarith
  have hVpos' : 0 < variance p h := by linarith
  set σ := Real.sqrt (variance p h) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr hVpos'
  have hσsq : σ ^ 2 = variance p h := Real.sq_sqrt hVpos'.le
  have hσge : Real.sqrt (c₀ / 2) ≤ σ := Real.sqrt_le_sqrt hVpos
  set m := Boolean.Friedgut.expect p h with hm
  set γ' := γ₀ * Real.sqrt (c₀ / 2) with hγ'
  have hγ'pos : 0 < γ' := mul_pos hγ₀ (Real.sqrt_pos.mpr (by linarith))
  set g : Finset (Fin n) → ℝ := fun x => σ⁻¹ * (h x - m) with hg
  have hdeg : ∀ S : Finset (Fin n), t < S.card → fhat p g S = 0 := by
    intro S hS
    have hSne : S ≠ ∅ := by
      rintro rfl; simp at hS
    rw [hg, fhat_scale_sub hp0 hp1 _ _ _ hSne, lowPart_degree hp0 hp1 t u S hS, mul_zero]
  have hmean : Boolean.Friedgut.expect p g = 0 := expect_scale_sub_mean _ _
  have hl2 : Boolean.Friedgut.expect p (fun x => g x ^ 2) = 1 := by
    rw [hg, expect_sq_scale_sub_mean, inv_pow, hσsq, inv_mul_cancel₀ hVpos'.ne']
  have hinfg : ∀ i, inf p i g ≤ τ := by
    intro i
    have hτ : 0 ≤ τ := by
      have h0 := hinf i
      have h1 := inf_nonneg hp0 hp1 i u
      by_contra hneg
      push Not at hneg
      nlinarith
    rw [hg, inf_scale_sub, inv_pow, hσsq, inv_mul_le_iff₀ hVpos']
    have h1 := (inf_lowPart_le hp0 hp1 t i u).trans (hinf i)
    have h2 : τ * (c₀ / 2) ≤ τ * variance p h := mul_le_mul_of_nonneg_left hVpos hτ
    linarith
  have hcheb := chebyshev_mass hp0 hp1 u h v γ' hγ'pos
  have hhigh : Boolean.Friedgut.expect p (fun x => (u x - h x) ^ 2) = tailWeight p t u :=
    expect_sq_highPart hp0 hp1 t u
  rw [hhigh] at hcheb
  set w := σ⁻¹ * (v - m) with hw
  have hmono : Boolean.Friedgut.expect p (fun x => if |h x - v| ≤ γ' then (1 : ℝ) else 0) ≤
      Boolean.Friedgut.expect p (fun x => if |g x - w| ≤ γ₀ then 1 else 0) := by
    refine expect_mono_of_le hp0 hp1 fun x => ?_
    by_cases hx : |h x - v| ≤ γ'
    · have hgx : g x - w = σ⁻¹ * (h x - v) := by rw [hg, hw]; ring
      have : |g x - w| ≤ γ₀ := by
        rw [hgx, abs_mul, abs_of_pos (inv_pos.mpr hσpos), inv_mul_le_iff₀ hσpos]
        have := mul_le_mul_of_nonneg_left hσge hγ₀.le
        linarith
      simp [hx, this]
    · simp only [hx, ite_false]; split_ifs <;> norm_num
  have hSB := SB g hdeg hmean hl2 hinfg w
  linarith

/-- Arithmetic for the constants of `variance_le_of_lowInfluence_A`. -/
theorem smallBall_constants_A {C c γ₀ τ τ₀ q : ℝ} (hC : 0 < C) (hc : 0 < c) (hq : 0 < q)
    (t : ℕ) (ht : 1 ≤ t)
    (hγ₀ : γ₀ = (q / (8 * C)) ^ t) (hτ₀ : τ₀ = (q / (8 * C)) ^ c⁻¹) (hτ : 0 ≤ τ)
    (hττ₀ : τ ≤ τ₀) : C * (τ ^ c + γ₀ ^ (1 / (t : ℝ))) ≤ q / 4 := by
  have hx : 0 ≤ q / (8 * C) := by positivity
  have h1 : γ₀ ^ (1 / (t : ℝ)) = q / (8 * C) := by
    rw [hγ₀, one_div (t : ℝ)]
    exact Real.pow_rpow_inv_natCast hx (by omega)
  have h2 : τ ^ c ≤ q / (8 * C) := by
    calc τ ^ c ≤ τ₀ ^ c := Real.rpow_le_rpow hτ hττ₀ hc.le
      _ = q / (8 * C) := by rw [hτ₀, Real.rpow_inv_rpow hx hc.ne']
  rw [h1]
  have h3 : C * (q / (8 * C)) = q / 8 := by field_simp
  nlinarith

/-- **Lemmas 3.3 + 3.4 for `A`-valued functions, uniform form.** For constants `M_t, C_i > 0`
there is `K_v > 0` such that, uniformly in `p ∈ [a,b]`, an `A`-valued `u` with
`tail_t(u) ≤ M_t ε` and all influences `≤ C_i ε` has `Var u ≤ K_v ε`. -/
theorem variance_le_of_lowInfluence_A {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (t : ℕ) (ht : 1 ≤ t) {A : Finset ℝ} (hA : A.Nonempty) {Mt Ci : ℝ} (hMt : 0 < Mt)
    (hCi : 0 < Ci) :
    ∃ Kv : ℝ, 0 < Kv ∧ ∀ p : ℝ, a ≤ p → p ≤ b → ∀ (n : ℕ) (u : Finset (Fin n) → ℝ),
      (∀ x, u x ∈ A) → ∀ ε : ℝ, 0 ≤ ε → tailWeight p t u ≤ Mt * ε →
        (∀ i, inf p i u ≤ Ci * ε) → variance p u ≤ Kv * ε := by
  obtain ⟨Csb, c, hCsb, hc, SB⟩ := smallBall_finset t ht a b ha hab hb
  set q : ℝ := 1 / (A.card : ℝ) with hqdef
  have hq : 0 < q := by
    have : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  set γ₀ : ℝ := (q / (8 * Csb)) ^ t with hγ₀
  set τ₀ : ℝ := (q / (8 * Csb)) ^ c⁻¹ with hτ₀
  have hγ₀pos : 0 < γ₀ := by positivity
  have hτ₀pos : 0 < τ₀ := by positivity
  refine ⟨2 * Mt + 2 * Ci / τ₀ + 16 * Mt / (q * γ₀ ^ 2), by positivity, ?_⟩
  intro p hap hpb n u hu ε hε0 htail hinf
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  by_contra hvar
  push Not at hvar
  set V := variance p u with hV
  have hK1 : 2 * Mt * ε ≤ (2 * Mt + 2 * Ci / τ₀ + 16 * Mt / (q * γ₀ ^ 2)) * ε := by
    have : 0 ≤ 2 * Ci / τ₀ + 16 * Mt / (q * γ₀ ^ 2) := by positivity
    nlinarith
  have hK2 : 2 * Ci / τ₀ * ε ≤ (2 * Mt + 2 * Ci / τ₀ + 16 * Mt / (q * γ₀ ^ 2)) * ε := by
    have : 0 ≤ 2 * Mt + 16 * Mt / (q * γ₀ ^ 2) := by positivity
    nlinarith
  have hK3 : 16 * Mt / (q * γ₀ ^ 2) * ε ≤
      (2 * Mt + 2 * Ci / τ₀ + 16 * Mt / (q * γ₀ ^ 2)) * ε := by
    have : 0 ≤ 2 * Mt + 2 * Ci / τ₀ := by positivity
    nlinarith
  have hVpos : 0 < V := by
    have : 0 ≤ (2 * Mt + 2 * Ci / τ₀ + 16 * Mt / (q * γ₀ ^ 2)) * ε := by positivity
    linarith
  obtain ⟨v, -, hv⟩ := exists_atom_mass (p := p) hu
  set τ : ℝ := 2 * Ci * ε / V with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hττ₀ : τ ≤ τ₀ := by
    rw [hτ, div_le_iff₀ hVpos]
    have : 2 * Ci / τ₀ * ε = (2 * Ci * ε) / τ₀ := by ring
    rw [this, div_le_iff₀ hτ₀pos] at hK2
    have := mul_lt_mul_of_pos_right hvar hτ₀pos
    linarith
  refine false_of_large_variance_A hp0 hp1 t hγ₀pos hVpos hq (τ := τ) ?_ hv le_rfl ?_ ?_ ?_
  · intro g hdeg hmean hl2 hinfg w
    exact (SB p hap hpb n g hdeg hmean hl2 τ hinfg w γ₀ hγ₀pos).trans
      (smallBall_constants_A hCsb hc hq t ht hγ₀ hτ₀ hτ0 hττ₀)
  · linarith
  · have hsq : (γ₀ * Real.sqrt (V / 2)) ^ 2 = γ₀ ^ 2 * (V / 2) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    rw [hsq, div_le_iff₀ (by positivity)]
    have : 16 * Mt / (q * γ₀ ^ 2) * ε = (16 * Mt * ε) / (q * γ₀ ^ 2) := by ring
    have hqγ : 0 < q * γ₀ ^ 2 := by positivity
    rw [this, div_le_iff₀ hqγ] at hK3
    have := mul_lt_mul_of_pos_right hvar hqγ
    linarith
  · intro i
    have : τ * (V / 2) = Ci * ε := by rw [hτ]; field_simp
    rw [this]; exact hinf i

/-! ### Theorem 3.6 -/

/-- `1[f ≠ h] ≤ sepConst A · (f - h)²` for `A`-valued `f, h`. -/
theorem ne_indicator_le {A : Finset ℝ} {f h : Finset (Fin n) → ℝ} (hf : ∀ x, f x ∈ A)
    (hh : ∀ x, h x ∈ A) (x : Finset (Fin n)) :
    (if f x = h x then 0 else 1) ≤ sepConst A * (f x - h x) ^ 2 := by
  split_ifs with e
  · exact mul_nonneg (sepConst_pos A).le (sq_nonneg _)
  · exact one_le_sepConst_mul_of_ne (hf x) (hh x) e

/-- **Theorem 3.6 (Kindler–Safra) for `A`-valued functions**, p-biased cube, uniform on compact
`p`-ranges. For a finite nonempty `A ⊂ ℝ`, `0 < a`, `b < 1`, `t ≥ 1` there are `ε₀ > 0`, `c > 0`
and `K` depending only on `A, a, b, t` such that every `A`-valued `f` with
`∑_{|S|>t} f̂(S)² ≤ ε < ε₀` has an `A`-valued `K`-junta `h` with `E(f - h)² ≤ c ε` and
`Pr[f ≠ h] ≤ c ε`. (The proof needs no smallness of `ε`: `ε₀ = 1` works.) -/
theorem ks_main_uniform_A (A : Finset ℝ) (hA : A.Nonempty) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), (∀ x, f x ∈ A) →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ, (∀ x, h x ∈ A) ∧ DependsOnAtMost K h ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε := by
  by_cases hab : a ≤ b
  swap
  · exact ⟨1, one_pos, 1, one_pos, 0, fun p hap hpb => absurd (hap.trans hpb) hab⟩
  have hP := pqab_pos ha hb hab
  have hM := mab_pos ha hb
  have hMt : 0 < ((mab a b) ^ dichNA A a b t)⁻¹ := by positivity
  have hCi : 0 < dichCA A a b t := by unfold dichCA; positivity
  obtain ⟨Kv, hKv, V⟩ := variance_le_of_lowInfluence_A ha hab hb t ht hA hMt hCi
  have hS := sepConst_pos A
  refine ⟨1, one_pos, 4 * Kv * (1 + sepConst A), by positivity, dichNA A a b t,
    fun p hap hpb n f hf ε hε _ => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hε0 : 0 ≤ ε := (tailWeight_nonneg t f).trans hε
  obtain ⟨J, hJ, hJz⟩ := influence_stage_A ha hb t A p hap hpb n f hf ε hε
  have hvar : ∀ z ∈ J.powerset, variance p (restrictTo J z f) ≤ Kv * ε := by
    intro z hz
    rw [mem_powerset] at hz
    obtain ⟨hinf, htail⟩ := hJz z hz
    refine V p hap hpb n (restrictTo J z f) (fun _ => hf _) ε hε0 htail fun i => ?_
    by_cases hi : i ∈ J
    · rw [inf_restrictTo_of_mem hi]; positivity
    · exact hinf i hi
  set h := roundTo A (juntaAvg p J f) with hh
  have hhA : ∀ x, h x ∈ A := roundTo_mem hA _
  have hL2 : Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ 4 * Kv * ε :=
    calc Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2)
        ≤ Boolean.Friedgut.expect p (fun x => 4 * (f x - juntaAvg p J f x) ^ 2) :=
          expect_mono_of_le hp0 hp1 (sq_sub_roundTo_le hf _)
      _ = 4 * ∑ z ∈ J.powerset, wt p J z * variance p (restrictTo J z f) := by
          rw [expect_const_mul', expect_sq_sub_juntaAvg]
      _ ≤ 4 * ∑ z ∈ J.powerset, wt p J z * (Kv * ε) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hz => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left (hvar z hz) (wt_nonneg hp0 hp1 J z)
      _ = 4 * Kv * ε := by rw [← Finset.sum_mul, sum_wt, one_mul]; ring
  have hKε : 0 ≤ 4 * Kv * ε := by positivity
  refine ⟨h, hhA, ⟨J, hJ, dependsOn_roundTo A (dependsOn_juntaAvg J f)⟩, ?_, ?_⟩
  · calc _ ≤ 4 * Kv * ε := hL2
      _ ≤ 4 * Kv * ε * (1 + sepConst A) := le_mul_of_one_le_right hKε (by linarith)
      _ = _ := by ring
  · calc Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1)
        ≤ Boolean.Friedgut.expect p (fun x => sepConst A * (f x - h x) ^ 2) :=
          expect_mono_of_le hp0 hp1 (ne_indicator_le hf hhA)
      _ = sepConst A * Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) := expect_const_mul' _ _
      _ ≤ sepConst A * (4 * Kv * ε) := mul_le_mul_of_nonneg_left hL2 hS.le
      _ ≤ (1 + sepConst A) * (4 * Kv * ε) := by nlinarith
      _ = _ := by ring

end

end
end Boolean.KindlerSafra

namespace Boolean.KindlerSafra
open Boolean.Friedgut

/-- **Theorem 3.6 (Kindler–Safra) for `A`-valued functions**, p-biased cube, uniform on compact
`p`-ranges: `E(f - h)² ≤ c ε` for an `A`-valued `K`-junta `h`, constants depending only on
`A, a, b, t`. See `ks_main_uniform_A` for the additional bound `Pr[f ≠ h] ≤ c ε`. -/
theorem kindler_safra_cube_uniform_A (A : Finset ℝ) (hA : A.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), (∀ x, f x ∈ A) →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ, (∀ x, h x ∈ A) ∧ DependsOnAtMost K h ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε := by
  obtain ⟨ε₀, hε₀, c, hc, K, H⟩ := Boolean.KindlerSafra.ks_main_uniform_A A hA ha hb t ht
  refine ⟨ε₀, hε₀, c, hc, K, fun p hap hpb n f hf ε hε hεlt => ?_⟩
  obtain ⟨h, hh, hK, hL2, -⟩ := H p hap hpb n f hf ε hε hεlt
  exact ⟨h, hh, hK, hL2⟩

/-- Consistency check: the Boolean `kindler_safra_cube_uniform` is the case `A = {0, 1}` of
`kindler_safra_cube_uniform_A`. -/
theorem kindler_safra_cube_uniform_of_aValued {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : ℕ)
    (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ g : Finset (Fin n) → ℝ, IsBoolean g ∧ DependsOnAtMost K g ∧
              Boolean.Friedgut.expect p (fun x => (f x - g x) ^ 2) ≤ c * ε := by
  obtain ⟨ε₀, hε₀, c, hc, K, H⟩ :=
    kindler_safra_cube_uniform_A ({0, 1} : Finset ℝ) ⟨0, by simp⟩ ha hb t ht
  refine ⟨ε₀, hε₀, c, hc, K, fun p hap hpb n f hf ε hε hεlt => ?_⟩
  obtain ⟨g, hg, hK, hL2⟩ := H p hap hpb n f
    (fun x => by rcases hf x with e | e <;> simp [e]) ε hε hεlt
  refine ⟨g, fun x => ?_, hK, hL2⟩
  have := hg x
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this

end Boolean.KindlerSafra
