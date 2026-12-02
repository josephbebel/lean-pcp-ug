import UniqueGames.EldanMoshkovitz.BarycenterVariance

/-!
# The combining step of §6.3

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§6.3 finishes with the display

```
b_k(f;θ̃)[e'_I] − b_k(f)[e'_I]
  = T_res[e'_I] − T'_res[e'_I] + (1 − (1−θ₁²)^{α(I)}) · E[H_{α(I)}(Γ₁) J_I(Γ₃) h(Γ₁/√(|Γ₃|²/n))]
```

together with `‖T_res‖₂², ‖T'_res‖₂² ≤ C_k(θ₁⁴ + 1/n²)`, Parseval for the last factor, and
Bernoulli `(1 − (1−t)^α)² ≤ α²t²` (`sq_one_sub_pow_le` in
`UniqueGames.EldanMoshkovitz.BarycenterVariance`), to conclude

```
‖P_{θ̃^⊥}(b_k(f;θ̃) − b_k(f))‖²_HS ≤ C θ₁⁴ + 4‖T'_res‖₂² + 4‖T_res‖₂² ≤ C_k(θ₁⁴ + 1/n²).
```

The combining is a statement about three families of reals and does not mention Hermite tensors;
`sum_sq_defect_le_of_decomposition` proves it in that form.  `Qk_le_of_entrywise_decomposition`
then averages over the sphere: given the decomposition, the two residual bounds and the bound on
the last factor as hypotheses, it concludes `Q_k(f) ≤ 4(6C + 3k²S)/n²`.

**A correction to the printed argument.**  The paper writes `≤ Cθ₁⁴ + 4‖T'_res‖² + 4‖T_res‖²`,
i.e. it uses `(u − v + w)² ≤ 4u² + 4v² + …`.  The sharp constant for a three-term expansion is
`3`, and `3` is what is proved here; `4` is also true.  The paper also writes the heat factor as
`(1 − (1−θ₁²)^{α(I)/2})` in the text and `(1 − (1−θ₁²)^{α(I)})` in the display; the main version
here takes the display's natural-number exponent, for which Bernoulli's inequality is stated, and
`sum_sq_sqrtHeatFactor_le` gives the same bound for the text's version.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset

noncomputable section

/-! ## The three-term expansion -/

/-- `(u − v + w)² ≤ 3(u² + v² + w²)`.  (The paper uses the weaker constant `4`.) -/
lemma sq_sub_add_le_three (u v w : ℝ) : (u - v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (u - v), sq_nonneg (u + w), sq_nonneg (v + w), sq_nonneg (u + v),
    sq_nonneg (u - w), sq_nonneg (v - w)]

/-- The summed form of `sq_sub_add_le_three`. -/
lemma sum_sq_sub_add_le_three {ι : Type*} (s : Finset ι) (u v w : ι → ℝ) :
    ∑ i ∈ s, (u i - v i + w i) ^ 2
      ≤ 3 * ((∑ i ∈ s, (u i) ^ 2) + (∑ i ∈ s, (v i) ^ 2) + ∑ i ∈ s, (w i) ^ 2) := by
  have h : ∑ i ∈ s, (u i - v i + w i) ^ 2
      ≤ ∑ i ∈ s, 3 * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) :=
    Finset.sum_le_sum fun i _ => sq_sub_add_le_three (u i) (v i) (w i)
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-! ## The heat-semigroup factor, summed -/

/-- `∑_I (1 − (1−t)^{α(I)})² c_I² ≤ k² t² ∑_I c_I²` when every `α(I) ≤ k` and `t ∈ [0,1]`.

This is the paper's "by Parseval, `∑_I (1−(1−θ₁²)^{α(I)})² E[…]² ≤ k²θ₁⁴ E[h(…)²]`", with
`t = θ₁²` giving `t² = θ₁⁴`. -/
theorem sum_sq_heatFactor_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (α : ι → ℕ) (k : ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hα : ∀ i ∈ s, α i ≤ k) :
    ∑ i ∈ s, ((1 - (1 - t) ^ (α i)) * c i) ^ 2
      ≤ (k : ℝ) ^ 2 * t ^ 2 * ∑ i ∈ s, (c i) ^ 2 := by
  have hterm : ∀ i ∈ s, ((1 - (1 - t) ^ (α i)) * c i) ^ 2
      ≤ (k : ℝ) ^ 2 * t ^ 2 * (c i) ^ 2 := by
    intro i hi
    have hb : (1 - (1 - t) ^ (α i)) ^ 2 ≤ ((α i : ℝ)) ^ 2 * t ^ 2 :=
      sq_one_sub_pow_le (α i) ht0 ht1
    have hαk : ((α i : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : ((α i : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hα i hi
      nlinarith [Nat.cast_nonneg (α := ℝ) (α i)]
    have h1 : (1 - (1 - t) ^ (α i)) ^ 2 ≤ (k : ℝ) ^ 2 * t ^ 2 :=
      hb.trans (by nlinarith [sq_nonneg t])
    calc ((1 - (1 - t) ^ (α i)) * c i) ^ 2
        = (1 - (1 - t) ^ (α i)) ^ 2 * (c i) ^ 2 := by ring
      _ ≤ (k : ℝ) ^ 2 * t ^ 2 * (c i) ^ 2 := by
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.mul_sum]

/-! ## The square-root heat factor of the text -/

/-- The heat bound for the factor of the text of §6.3, `1 − (√(1−a²))^α`: if `a² ≤ 1` and every
`α(I) ≤ k`, then `∑_I ((1 − (√(1−a²))^{α(I)}) c_I)² ≤ k² a⁴ ∑_I c_I²`.  Since
`1 − √(1−a²) ≤ a²`, this is the Bernoulli argument of `sum_sq_heatFactor_le`. -/
theorem sum_sq_sqrtHeatFactor_le {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (α : ι → ℕ) (k : ℕ) {a : ℝ} (ha : a ^ 2 ≤ 1)
    (hα : ∀ i ∈ s, α i ≤ k) :
    ∑ i ∈ s, ((1 - (Real.sqrt (1 - a ^ 2)) ^ (α i)) * c i) ^ 2
      ≤ (k : ℝ) ^ 2 * a ^ 4 * ∑ i ∈ s, (c i) ^ 2 := by
  let t : ℝ := 1 - Real.sqrt (1 - a ^ 2)
  have hrad : 0 ≤ 1 - a ^ 2 := by
    linarith
  have hs0 : 0 ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - a ^ 2) ≤ 1 := by
    nlinarith [Real.sq_sqrt hrad]
  have ht0 : 0 ≤ t := by
    dsimp [t]
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]
    linarith
  have hta : t ≤ a ^ 2 := by
    have hsq : (Real.sqrt (1 - a ^ 2)) ^ 2 = 1 - a ^ 2 :=
      Real.sq_sqrt hrad
    have hprod : 0 ≤ Real.sqrt (1 - a ^ 2) * (1 - Real.sqrt (1 - a ^ 2)) :=
      mul_nonneg hs0 (by linarith)
    dsimp [t]
    nlinarith
  have hgeneric := sum_sq_heatFactor_le s c α k (t := t) ht0 ht1 hα
  have hrewrite :
      ∑ i ∈ s, ((1 - (Real.sqrt (1 - a ^ 2)) ^ (α i)) * c i) ^ 2 =
        ∑ i ∈ s, ((1 - (1 - t) ^ (α i)) * c i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    congr 1
    dsimp [t]
    ring
  rw [hrewrite]
  refine hgeneric.trans ?_
  have hsq : t ^ 2 ≤ a ^ 4 := by
    have hprod : 0 ≤ (a ^ 2 - t) * (a ^ 2 + t) := by
      exact mul_nonneg (sub_nonneg.mpr hta) (by positivity)
    nlinarith
  have hsum : 0 ≤ ∑ i ∈ s, (c i) ^ 2 := by positivity
  have hleft : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsq hleft
  have hmul' := mul_le_mul_of_nonneg_right hmul hsum
  nlinarith

/-! ## The combination -/

/-- **§6.3's combining step.**  If each entry of the defect splits as
`a_I − b_I = r_I − r'_I + (1 − (1−t)^{α(I)}) c_I` with `α(I) ≤ k` and `t ∈ [0,1]`, and if the two
residual families have squared `ℓ²` mass at most `B`, `B'` and the last family at most `S`, then

`∑_I (a_I − b_I)² ≤ 3B + 3B' + 3k²t²S`.

With `t = θ₁²`, `B, B' ≤ C_k(θ₁⁴ + 1/n²)` and `S ≤ 2` (the paper's (23)), the right-hand side is
`C_k(θ₁⁴ + 1/n²)` — exactly the hypothesis of `UniqueGames.EldanMoshkovitz.Qk_le_of_pointwise`. -/
theorem sum_sq_defect_le_of_decomposition {ι : Type*} (s : Finset ι)
    (a b r r' c : ι → ℝ) (α : ι → ℕ) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hα : ∀ i ∈ s, α i ≤ k)
    (hdec : ∀ i ∈ s, a i - b i = r i - r' i + (1 - (1 - t) ^ (α i)) * c i)
    {B B' S : ℝ}
    (hB : ∑ i ∈ s, (r i) ^ 2 ≤ B) (hB' : ∑ i ∈ s, (r' i) ^ 2 ≤ B')
    (hS : ∑ i ∈ s, (c i) ^ 2 ≤ S) :
    ∑ i ∈ s, (a i - b i) ^ 2 ≤ 3 * B + 3 * B' + 3 * ((k : ℝ) ^ 2 * t ^ 2 * S) := by
  have hrw : ∑ i ∈ s, (a i - b i) ^ 2
      = ∑ i ∈ s, (r i - r' i + (1 - (1 - t) ^ (α i)) * c i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [hdec i hi]
  rw [hrw]
  refine (sum_sq_sub_add_le_three s r r' (fun i => (1 - (1 - t) ^ (α i)) * c i)).trans ?_
  have hheat : ∑ i ∈ s, ((1 - (1 - t) ^ (α i)) * c i) ^ 2
      ≤ (k : ℝ) ^ 2 * t ^ 2 * ∑ i ∈ s, (c i) ^ 2 :=
    sum_sq_heatFactor_le s c α k ht0 ht1 hα
  have hSfin : (k : ℝ) ^ 2 * t ^ 2 * ∑ i ∈ s, (c i) ^ 2 ≤ (k : ℝ) ^ 2 * t ^ 2 * S := by
    refine mul_le_mul_of_nonneg_left hS ?_
    positivity
  linarith [hheat.trans hSfin]

/-- The case `t = θ₁²` of `sum_sq_defect_le_of_decomposition`, with residual bounds
`C(θ₁⁴ + 1/N²)`: then `∑_I (a_I − b_I)² ≤ (6C + 3k²S)(θ₁⁴ + 1/N²)`.  With `N = n` this is the
pointwise hypothesis of `UniqueGames.EldanMoshkovitz.Qk_le_of_pointwise`. -/
theorem sum_sq_defect_le_of_decomposition_sq {ι : Type*} (s : Finset ι)
    (a b r r' c : ι → ℝ) (α : ι → ℕ) (k : ℕ) {θ₁ : ℝ} (hθ : θ₁ ^ 2 ≤ 1)
    (hα : ∀ i ∈ s, α i ≤ k)
    (hdec : ∀ i ∈ s, a i - b i = r i - r' i + (1 - (1 - θ₁ ^ 2) ^ (α i)) * c i)
    {C S : ℝ} (N : ℕ)
    (hB : ∑ i ∈ s, (r i) ^ 2 ≤ C * (θ₁ ^ 4 + 1 / (N : ℝ) ^ 2))
    (hB' : ∑ i ∈ s, (r' i) ^ 2 ≤ C * (θ₁ ^ 4 + 1 / (N : ℝ) ^ 2))
    (hS : ∑ i ∈ s, (c i) ^ 2 ≤ S) (hS0 : 0 ≤ S) :
    ∑ i ∈ s, (a i - b i) ^ 2
      ≤ (6 * C + 3 * (k : ℝ) ^ 2 * S) * (θ₁ ^ 4 + 1 / (N : ℝ) ^ 2) := by
  have hmain := sum_sq_defect_le_of_decomposition s a b r r' c α k
    (sq_nonneg θ₁) hθ hα hdec hB hB' hS
  have hsq : (θ₁ ^ 2) ^ 2 = θ₁ ^ 4 := by ring
  rw [hsq] at hmain
  refine hmain.trans ?_
  have hinv : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 3 * (k : ℝ) ^ 2) hS0) hinv]

/-! ## The §6.3 bound from an entrywise decomposition

Given the stated decomposition, residual bounds, coefficient-mass bound and measurability
hypothesis, the combining inequality and `Qk_le_of_pointwise` in
`UniqueGames.EldanMoshkovitz.BarycenterVariance` give `Q_k(f) = O_k(1/n²)`.
The sphere fourth moment supplies `𝔼 θ_l⁴ = 3/(n(n+2)) ≤ 3/n²`. -/

variable {n : ℕ}

open MeasureTheory

/-- **§6.3, from the entrywise decomposition to `Q_k(f) = O_k(1/n²)`.**

Suppose that for `sphereLaw`-a.e. `θ` each entry of `P_{θ^⊥}(b_k(f;θ) − b_k(f))` splits as the
paper's

`T_res[I] − T'_res[I] + (1 − (1−θ_l²)^{α(I)})·c_θ(I)`

with `α(I) ≤ k` (which `UniqueGames.EldanMoshkovitz.multIdx_le` supplies), with both residuals of
squared `ℓ²` mass `≤ C(θ_l⁴ + 1/n²)`, and with `∑_I c_θ(I)² ≤ S` (the paper's (23), where
`S = 2`), and that `θ ↦ hsNormSqDefect k f θ` is a.e. strongly measurable.  Then

`Q_k(f) ≤ 4(6C + 3k²S)/n²`.

The decomposition, the residual estimates and the coefficient-mass bound are hypotheses; the
theorem performs the combination and the sphere average. -/
theorem Qk_le_of_entrywise_decomposition (hn : 0 < n) {k : ℕ} {f : (Fin n → ℝ) → ℝ}
    (l : Fin n)
    (hmeas : AEStronglyMeasurable (fun θ : Fin n → ℝ => hsNormSqDefect k f θ) (sphereLaw n))
    {C S : ℝ} (hC : 0 ≤ C) (hS0 : 0 ≤ S)
    (r r' c : (Fin n → ℝ) → (Fin k → Fin n) → ℝ) (α : (Fin n → ℝ) → (Fin k → Fin n) → ℕ)
    (hα : ∀ θ I, α θ I ≤ k)
    (hdec : ∀ᵐ θ ∂(sphereLaw n), ∀ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (barycenterHyperplane k θ f) I
          - applyTensor (projPerpMatrix θ) (barycenter k f) I
        = r θ I - r' θ I + (1 - (1 - θ l ^ 2) ^ (α θ I)) * c θ I)
    (hB : ∀ᵐ θ ∂(sphereLaw n),
      ∑ I : Fin k → Fin n, (r θ I) ^ 2 ≤ C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2))
    (hB' : ∀ᵐ θ ∂(sphereLaw n),
      ∑ I : Fin k → Fin n, (r' θ I) ^ 2 ≤ C * (θ l ^ 4 + 1 / (n : ℝ) ^ 2))
    (hS : ∀ᵐ θ ∂(sphereLaw n), ∑ I : Fin k → Fin n, (c θ I) ^ 2 ≤ S) :
    Qk k f ≤ 4 * (6 * C + 3 * (k : ℝ) ^ 2 * S) / (n : ℝ) ^ 2 := by
  have hCS : 0 ≤ 6 * C + 3 * (k : ℝ) ^ 2 * S := by positivity
  refine Qk_le_of_pointwise hn hCS l hmeas ?_
  filter_upwards [hdec, hB, hB', hS, ae_abs_le_one_sphereLaw (n := n) hn] with θ hd hb hb' hs habs
  have hθ1 : θ l ^ 2 ≤ 1 := by
    have := habs l
    nlinarith [abs_nonneg (θ l), sq_abs (θ l)]
  exact sum_sq_defect_le_of_decomposition_sq Finset.univ
    (fun I => applyTensor (projPerpMatrix θ) (barycenterHyperplane k θ f) I)
    (fun I => applyTensor (projPerpMatrix θ) (barycenter k f) I)
    (r θ) (r' θ) (c θ) (α θ) k hθ1 (fun I _ => hα θ I) (fun I _ => hd I) n hb hb' hs hS0

end

end UniqueGames.EldanMoshkovitz
