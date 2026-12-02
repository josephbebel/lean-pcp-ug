import Grassmann.EKL.LevelOneSharp

/-!
# The fourth moment of a level-one function, by output rank

For the level-one part `g = f^{=1}`, this file bounds `‖g²‖₂²` by splitting Parseval's sum for
`g²` according to the rank of the frequency `X`.  The coefficient of `g²` at `X` is the
convolution `∑_Y ĝ(Y) ĝ(X - Y)` of rank-one coefficients, so it vanishes for `rank X > 2`; for
`rank X = 2` only the at most `q⁴` maps `Y ≤ X` (in the order `MapLE`) contribute, which gives a
total of at most `q⁴ (‖g‖₂²)²` (`semanticLevel_one_product_rank_two_mass_le`); and `X = 0`
contributes `(‖g‖₂²)²`.  The result is
`‖g²‖₂² ≤ (1 + q⁴)(‖g‖₂²)² + ∑_{rank X = 1} |(g²)^(X)|²`
(`semanticLevel_one_fourth_moment_le_rank_one_mass`).  The remaining rank-one sum is bounded
separately, using the rank-one pencils.
-/

noncomputable section
namespace Grassmann.EKL
open scoped Classical BigOperators

section RankTwo
variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance : Fintype (W →ₗ[K] V) := Fintype.ofFinite _

/-- If `c` is supported on rank-one maps, then
`∑_{rank X = 2} |∑_Y c(Y) c(X - Y)|² ≤ q⁴ (∑_Y |c(Y)|²)²`. -/
theorem rank_two_convolution_mass_le
    (c : (W →ₗ[K] V) → ℂ)
    (hc : ∀ Y, Module.finrank K (LinearMap.range Y) ≠ 1 → c Y = 0) :
    (∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
        Module.finrank K (LinearMap.range X) = 2),
      ‖∑ Y : W →ₗ[K] V, c Y * c (X - Y)‖^2) ≤
      (Nat.card K : ℝ)^4 * (∑ Y : W →ₗ[K] V, ‖c Y‖^2)^2 := by
  classical
  let M (X : W →ₗ[K] V) := Finset.univ.filter (fun Y => MapLE Y X)
  let R := Finset.univ.filter (fun X : W →ₗ[K] V =>
    Module.finrank K (LinearMap.range X) = 2)
  have hpoint (X : W →ₗ[K] V) (hX : X ∈ R) :
      ‖∑ Y : W →ₗ[K] V, c Y * c (X-Y)‖^2 ≤
        (Nat.card K : ℝ)^4 * ∑ Y : W →ₗ[K] V, ‖c Y‖^2 * ‖c (X-Y)‖^2 := by
    have hr : Module.finrank K (LinearMap.range X) = 2 := (Finset.mem_filter.mp hX).2
    have hsum : (∑ Y : W →ₗ[K] V, c Y * c (X-Y)) =
        ∑ Y ∈ M X, c Y * c (X-Y) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro Y hY hnot
      by_cases hy : Module.finrank K (LinearMap.range Y) = 1
      · by_cases hz : Module.finrank K (LinearMap.range (X-Y)) = 1
        · have hm : MapLE Y X := (mapLE_iff_rank_add Y X).2 (by omega)
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)).elim
        · rw [hc (X-Y) hz, mul_zero]
      · rw [hc Y hy, zero_mul]
    have hcard : ((M X).card : ℝ) ≤ (Nat.card K : ℝ)^4 := by
      have hcount := mapLE_card_le (K := K) X
      have hn : (M X).card ≤ Nat.card K ^ 4 := by
        simpa only [M, Nat.card_eq_fintype_card, Fintype.card_subtype,
          hr, show (2 : ℕ)^2=4 by norm_num] using hcount
      exact_mod_cast hn
    have hnorm : ‖∑ Y ∈ M X, c Y * c (X-Y)‖ ≤
        ∑ Y ∈ M X, ‖c Y‖ * ‖c (X-Y)‖ := by
      simpa only [norm_mul] using norm_sum_le (M X) (fun Y => c Y * c (X-Y))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (M X) (fun _ => (1 : ℝ))
      (fun Y => ‖c Y‖ * ‖c (X-Y)‖)
    have hsquare : (∑ Y ∈ M X, ‖c Y‖ * ‖c (X-Y)‖)^2 ≤
        ((M X).card : ℝ) * ∑ Y ∈ M X, ‖c Y‖^2 * ‖c (X-Y)‖^2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
        mul_one, mul_pow] using hcs
    rw [hsum]
    calc
      _ ≤ (∑ Y ∈ M X, ‖c Y‖ * ‖c (X-Y)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ((M X).card : ℝ) * ∑ Y ∈ M X, ‖c Y‖^2 * ‖c (X-Y)‖^2 := hsquare
      _ ≤ (Nat.card K : ℝ)^4 * ∑ Y ∈ M X, ‖c Y‖^2 * ‖c (X-Y)‖^2 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun Y _ _ => by positivity))
        (by positivity)
  have htranslate (Y : W →ₗ[K] V) :
      (∑ X : W →ₗ[K] V, ‖c (X-Y)‖^2) = ∑ X : W →ₗ[K] V, ‖c X‖^2 := by
    simpa [sub_eq_add_neg] using
      (Equiv.sum_comp (Equiv.addRight (-Y)) (fun X => ‖c X‖^2))
  change (∑ X ∈ R, _) ≤ _
  calc
    _ ≤ ∑ X ∈ R, (Nat.card K : ℝ)^4 *
        ∑ Y : W →ₗ[K] V, ‖c Y‖^2 * ‖c (X-Y)‖^2 := Finset.sum_le_sum hpoint
    _ ≤ ∑ X : W →ₗ[K] V, (Nat.card K : ℝ)^4 *
        ∑ Y : W →ₗ[K] V, ‖c Y‖^2 * ‖c (X-Y)‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun X _ _ => by positivity)
    _ = (Nat.card K : ℝ)^4 *
        ∑ Y : W →ₗ[K] V, ‖c Y‖^2 * ∑ X : W →ₗ[K] V, ‖c (X-Y)‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [htranslate]
      rw [← Finset.sum_mul, pow_two]

/-- The rank-two Fourier mass of `(f^{=1})²` is at most `q⁴ (‖f^{=1}‖₂²)²`. -/
theorem semanticLevel_one_product_rank_two_mass_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ) :
    (∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
        Module.finrank K (LinearMap.range X) = 2),
      ‖semanticCoeff ψ hψ (fun A => semanticLevel ψ hψ 1 f A *
        semanticLevel ψ hψ 1 f A) X‖^2) ≤
      (Nat.card K : ℝ)^4 * (l2NormSq (semanticLevel ψ hψ 1 f))^2 := by
  have hc : ∀ Y : W →ₗ[K] V, Module.finrank K (LinearMap.range Y) ≠ 1 →
      semanticCoeff ψ hψ (semanticLevel ψ hψ 1 f) Y = 0 := by
    intro Y hY
    simp [semanticCoeff_semanticLevel, hY]
  have hh := rank_two_convolution_mass_le
    (semanticCoeff ψ hψ (semanticLevel ψ hψ 1 f)) hc
  simp_rw [← semanticCoeff_mul] at hh
  rw [← semantic_parseval] at hh
  exact hh

/-- For `g = f^{=1}`, `‖g²‖₂² ≤ (1 + q⁴)(‖g‖₂²)² + ∑_{rank X = 1} |(g²)^(X)|²`. -/
theorem semanticLevel_one_fourth_moment_le_rank_one_mass
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (fun A => semanticLevel ψ hψ 1 f A * semanticLevel ψ hψ 1 f A) ≤
      (1 + (Nat.card K : ℝ)^4) * (l2NormSq (semanticLevel ψ hψ 1 f))^2 +
      ∑ X ∈ Finset.univ.filter (fun X : W →ₗ[K] V =>
        Module.finrank K (LinearMap.range X) = 1),
        ‖semanticCoeff ψ hψ (fun A => semanticLevel ψ hψ 1 f A *
          semanticLevel ψ hψ 1 f A) X‖^2 := by
  classical
  let g := semanticLevel ψ hψ 1 f
  let c := semanticCoeff ψ hψ g
  let a (X : W →ₗ[K] V) := ‖semanticCoeff ψ hψ (fun A => g A * g A) X‖^2
  let R (r : ℕ) := Finset.univ.filter (fun X : W →ₗ[K] V =>
    Module.finrank K (LinearMap.range X) = r)
  have hc (Y : W →ₗ[K] V) (hY : Module.finrank K (LinearMap.range Y) ≠ 1) : c Y = 0 := by
    simp [c, g, semanticCoeff_semanticLevel, hY]
  have hhigh (X : W →ₗ[K] V) (hX : 2 < Module.finrank K (LinearMap.range X)) : a X = 0 := by
    have hz : semanticCoeff ψ hψ (fun A => g A * g A) X = 0 := by
      rw [semanticCoeff_mul]
      apply Finset.sum_eq_zero
      intro Y hY
      by_cases hy : Module.finrank K (LinearMap.range Y) = 1
      · by_cases hz : Module.finrank K (LinearMap.range (X-Y)) = 1
        · have hr := finrank_range_add_le Y (X-Y)
          rw [show Y+(X-Y)=X by abel] at hr
          omega
        · exact mul_eq_zero.mpr (Or.inr (hc (X-Y) hz))
      · exact mul_eq_zero.mpr (Or.inl (hc Y hy))
    simp [a, hz]
  have hzero : a 0 ≤ (l2NormSq g)^2 := by
    have hconv : semanticCoeff ψ hψ (fun A => g A * g A) 0 =
        ∑ Y : W →ₗ[K] V, c Y * c (-Y) := by
      simpa only [zero_sub] using semanticCoeff_mul ψ hψ g g 0
    have hnorm : ‖∑ Y : W →ₗ[K] V, c Y * c (-Y)‖ ≤
        ∑ Y : W →ₗ[K] V, ‖c Y‖ * ‖c (-Y)‖ := by
      simpa only [norm_mul] using
        norm_sum_le Finset.univ (fun Y : W →ₗ[K] V => c Y * c (-Y))
    have hneg : (∑ Y : W →ₗ[K] V, ‖c (-Y)‖^2) = ∑ Y : W →ₗ[K] V, ‖c Y‖^2 := by
      simpa using Equiv.sum_comp (Equiv.neg (W →ₗ[K] V)) (fun Y => ‖c Y‖^2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (W →ₗ[K] V)) (fun Y => ‖c Y‖) (fun Y => ‖c (-Y)‖)
    have hm : (∑ Y : W →ₗ[K] V, ‖c Y‖^2) = l2NormSq g :=
      (semantic_parseval ψ hψ g).symm
    dsimp only [a]
    rw [hconv]
    calc
      _ ≤ (∑ Y : W →ₗ[K] V, ‖c Y‖ * ‖c (-Y)‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ Y : W →ₗ[K] V, ‖c Y‖^2) * ∑ Y : W →ₗ[K] V, ‖c (-Y)‖^2 := hcs
      _ = _ := by rw [hneg, hm, pow_two]
  have htwo : (∑ X ∈ R 2, a X) ≤ (Nat.card K : ℝ)^4 * (l2NormSq g)^2 :=
    semanticLevel_one_product_rank_two_mass_le ψ hψ f
  have hterm (X : W →ₗ[K] V) : a X ≤
      (if X = 0 then a 0 else 0) +
      (if Module.finrank K (LinearMap.range X) = 1 then a X else 0) +
      (if Module.finrank K (LinearMap.range X) = 2 then a X else 0) := by
    by_cases h0 : X = 0
    · subst X
      rw [ite_eq_left rfl]
      have ha0 : 0 ≤ a 0 := sq_nonneg _
      split_ifs <;> linarith only [ha0]
    · have hr0 : Module.finrank K (LinearMap.range X) ≠ 0 := by
        intro hz
        exact h0 (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
      by_cases h1 : Module.finrank K (LinearMap.range X) = 1
      · simp [h0, h1]
      · by_cases h2 : Module.finrank K (LinearMap.range X) = 2
        · simp [h0, h2]
        · rw [hhigh X (by omega)]
          simp [h0, h1, h2]
  rw [semantic_parseval]
  change (∑ X : W →ₗ[K] V, a X) ≤ _
  calc
    _ ≤ ∑ X : W →ₗ[K] V,
        ((if X = 0 then a 0 else 0) +
        (if Module.finrank K (LinearMap.range X) = 1 then a X else 0) +
        (if Module.finrank K (LinearMap.range X) = 2 then a X else 0)) :=
      Finset.sum_le_sum (fun X _ => hterm X)
    _ = a 0 + (∑ X ∈ R 1, a X) + ∑ X ∈ R 2, a X := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, R, Finset.sum_filter]
    _ ≤ (l2NormSq g)^2 + (∑ X ∈ R 1, a X) +
        (Nat.card K : ℝ)^4 * (l2NormSq g)^2 :=
      add_le_add (add_le_add hzero le_rfl) htwo
    _ = _ := by ring

end RankTwo
end Grassmann.EKL
