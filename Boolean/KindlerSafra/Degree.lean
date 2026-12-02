import Boolean.Friedgut.Stability

/-!
# Kindler–Safra with a low-degree junta (Filmus, end of Theorem 3.6)

The junta `h` produced by `ks_main_uniform` can be taken to have Fourier degree `≤ t`
(`kindler_safra_degree_uniform`). Write `pqab(a,b) = min(a(1-a), b(1-b))` (`pqab`), a lower
bound for `p(1-p)` when `p ∈ [a,b]`. Any Boolean `K`-junta with a nonzero Fourier coefficient
above level `t` has tail weight `≥ (p(1-p))^K ≥ pqab(a,b)^K` (`tailWeight_ge_of_dependsOn`),
while the tail of `h` is at most `2 tail(f) + 2 ‖f - h‖² ≤ (2 + 2c) ε`
(`tailWeight_le_of_close`). Shrinking `ε₀` below `pqab(a,b)^K / (2 + 2c)` rules out the high
coefficient.
## References

* Yuval Filmus, *A simple proof of the Kindler–Safra theorem* (note, 2022).
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-- For Boolean `f, h`: `1[f ≠ h] ≤ (f - h)²` (in fact equality). -/
theorem ne_indicator_le_sq_of_isBoolean {f h : Finset (Fin n) → ℝ} (hf : IsBoolean f)
    (hh : IsBoolean h) (x : Finset (Fin n)) :
    (if f x = h x then 0 else 1) ≤ (f x - h x) ^ 2 := by
  rcases hf x with e1 | e1 <;> rcases hh x with e2 | e2 <;> simp [e1, e2]

/-- A Boolean `K`-junta close to a function with small tail has no Fourier weight above `t`,
once `(2 + 2c) ε < pqab(a,b)^K`. -/
theorem fhat_eq_zero_of_close_junta {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hap : a ≤ p) (hpb : p ≤ b) (hp0 : 0 < p)
    (hp1 : p < 1) {t K : ℕ} {f h : Finset (Fin n) → ℝ} (hh : IsBoolean h)
    (hK : DependsOnAtMost K h) {c ε : ℝ} (htail : tailWeight p t f ≤ ε)
    (hdist : Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε)
    (hsmall : (2 + 2 * c) * ε < pqab a b ^ K) :
    ∀ S : Finset (Fin n), t < S.card → fhat p h S = 0 := by
  intro S hS
  by_contra h0
  obtain ⟨J, hJK, hJ⟩ := hK
  have hge := tailWeight_ge_of_dependsOn hp0 hp1 hh hJ ⟨S, hS, h0⟩
  have hle := tailWeight_le_of_close hp0 hp1 t f h
  have hpq0 : 0 ≤ pqab a b := (pqab_pos ha hb (hap.trans hpb)).le
  have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
  have e1 : pqab a b ^ K ≤ (p * (1 - p)) ^ K := pow_le_pow_left₀ hpq0 (pqab_le hap hpb) K
  have e2 : (p * (1 - p)) ^ K ≤ (p * (1 - p)) ^ J.card :=
    pow_le_pow_of_le_one (by nlinarith) hpq1 hJK
  linarith

/-- **Theorem 3.6 (Boolean form) with a low-degree junta.** The Kindler–Safra junta can be taken
to have Fourier degree `≤ t`; additionally `Pr[f ≠ h] ≤ c ε`. -/
theorem ks_degree_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ, IsBoolean h ∧ DependsOnAtMost K h ∧
              (∀ S : Finset (Fin n), t < S.card → fhat p h S = 0) ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε := by
  by_cases hab : a ≤ b
  swap
  · exact ⟨1, one_pos, 1, one_pos, 0, fun p hap hpb => absurd (hap.trans hpb) hab⟩
  obtain ⟨ε₁, hε₁, c, hc, K, H⟩ := ks_main_uniform ha hb t ht
  have hP := pqab_pos ha hb hab
  refine ⟨min ε₁ (pqab a b ^ K / (2 + 2 * c)), lt_min hε₁ (by positivity), c, hc, K,
    fun p hap hpb n f hf ε hε hεlt => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  obtain ⟨h, hh, hK, hdist⟩ := H p hap hpb n f hf ε hε (hεlt.trans_le (min_le_left _ _))
  have hsmall : (2 + 2 * c) * ε < pqab a b ^ K := by
    have := hεlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨h, hh, hK, fhat_eq_zero_of_close_junta ha hb hap hpb hp0 hp1 hh hK hε hdist hsmall,
    hdist, ?_⟩
  exact (expect_mono_of_le hp0 hp1 (ne_indicator_le_sq_of_isBoolean hf hh)).trans hdist

end

end
end Boolean.KindlerSafra

namespace Boolean.KindlerSafra
open Boolean.Friedgut

/-- **Theorem 3.6 (Kindler–Safra, Boolean form), degree version**, p-biased cube, uniform on
compact `p`-ranges (Filmus' note, last paragraphs of §3). For `0 < a`, `b < 1`, `t ≥ 1` there
are `ε₀ > 0`, `c > 0`, `K` depending only on `a, b, t` such that every `{0,1}`-valued `f` with
`∑_{|S|>t} f̂(S)² ≤ ε < ε₀` is within squared `L²(μ_p)` distance `c ε` of a `{0,1}`-valued
`K`-junta `h` of Fourier degree `≤ t`, and `Pr_{μ_p}[f ≠ h] ≤ c ε`.

`c` and `K` are those of `ks_main_uniform`; `ε₀` is shrunk to
`min ε₀^{KS} (pqab(a,b)^K / (2 + 2c))`. -/
theorem kindler_safra_degree_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ, IsBoolean h ∧ DependsOnAtMost K h ∧
              (∀ S : Finset (Fin n), t < S.card → fhat p h S = 0) ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε :=
  Boolean.KindlerSafra.ks_degree_uniform ha hb t ht

end Boolean.KindlerSafra
