import PCP.BGHSV04.LowDegree.DirectionSampler
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The size condition of the general-dimension line sampler

`exists_generalDimension_canonicalLineSampler` builds a `λ`-biased canonical-line sampler on
`F^m` from the small-bias space of Alon, Goldreich, Håstad and Peralta (AGHP), under one numeric
hypothesis `hlarge`: the size bound of the seed space,

```
4 · (m·log₂|F| / λ + 1)²,
```

(the squared bound of Sections 6–8; see `ERRATA.md` E142 on Lemma B.1) must be less than `|F^m|`.
Theorem B.4 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter
PCPs and Applications to Coding*, uses the bias `λ = α / (m·log₂|F|)`, so with
`N := m·log₂|F| = log₂|F^m|` the condition reads

```
4 · (N²/α + 1)² < 2^N,
```

a polynomial-versus-exponential comparison in `N`. This file proves that it holds for every `N`
past a threshold depending only on `α` (`exists_threshold_aghpSeedFits`), and rewrites it in the
form of `hlarge` for a binary field (`canonicalLineSampler_hlarge_of_aghpSeedFits`).
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open Filter Asymptotics

noncomputable section

/-- **The AGHP seed space fits for every large enough bit length.**

For every `α > 0` there is `N₀` such that `4·(N²/α + 1)² < 2^N` for all `N ≥ N₀`. With
`N = log₂|F^m|`, the left side is the seed-space bound in the `hlarge` hypothesis of
`exists_generalDimension_canonicalLineSampler` at `λ = α/N`, and the right side is `|F^m|`. -/
theorem exists_threshold_aghpSeedFits (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      4 * (((N : ℝ) ^ 2 / alpha) + 1) ^ 2 < (2 : ℝ) ^ N := by
  set C : ℝ := 4 * (1 / alpha + 1) ^ 2 with hCdef
  have hinv : 0 < 1 / alpha := by positivity
  have hCpos : 0 < C := by
    rw [hCdef]; positivity
  have hlittle :
      (fun N : ℕ => (N : ℝ) ^ 4) =o[atTop] fun N : ℕ => (2 : ℝ) ^ N :=
    isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 (by norm_num)
  have hev := hlittle.def (c := 1 / (2 * C)) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hone : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (le_max_right N₁ 1) hN
  have hbound := hN₁ N (le_trans (le_max_left N₁ 1) hN)
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hnorm : (N : ℝ) ^ 4 ≤ 1 / (2 * C) * (2 : ℝ) ^ N := by
    have h1 : ‖(N : ℝ) ^ 4‖ = (N : ℝ) ^ 4 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : ‖(2 : ℝ) ^ N‖ = (2 : ℝ) ^ N := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hpowpos)]
    rw [h1, h2] at hbound
    exact hbound
  -- `4·(N²/α + 1)² ≤ C·N⁴` once `N ≥ 1`
  have hsq : (N : ℝ) ^ 2 / alpha + 1 ≤ (1 / alpha + 1) * (N : ℝ) ^ 2 := by
    have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hone
    have : (N : ℝ) ^ 2 / alpha = (1 / alpha) * (N : ℝ) ^ 2 := by
      field_simp
    rw [this]
    nlinarith [hNsq, hinv]
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) ^ 2 / alpha + 1 := by positivity
  have hpoly : 4 * (((N : ℝ) ^ 2 / alpha) + 1) ^ 2 ≤ C * (N : ℝ) ^ 4 := by
    have hmul : (((N : ℝ) ^ 2 / alpha) + 1) ^ 2 ≤ ((1 / alpha + 1) * (N : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ hnonneg hsq 2
    have hexp : ((1 / alpha + 1) * (N : ℝ) ^ 2) ^ 2 = (1 / alpha + 1) ^ 2 * (N : ℝ) ^ 4 := by
      ring
    rw [hCdef]
    nlinarith [hmul, hexp]
  have hfinal : C * (N : ℝ) ^ 4 ≤ (2 : ℝ) ^ N / 2 := by
    have := mul_le_mul_of_nonneg_left hnorm (le_of_lt hCpos)
    have hCne : C ≠ 0 := ne_of_gt hCpos
    calc C * (N : ℝ) ^ 4 ≤ C * (1 / (2 * C) * (2 : ℝ) ^ N) := this
      _ = (2 : ℝ) ^ N / 2 := by field_simp
  linarith [hpoly, hfinal, hpowpos]

/-- The number of points of `F^{n+1}` for a binary field, in terms of the bit length
`N = (n+1)·dim_{𝔽₂} F`. -/
theorem card_fun_fin_eq_two_pow
    (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] (n : ℕ) :
    ((Fintype.card (Fin (n + 1) → F) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((n + 1) * Module.finrank (ZMod 2) F) := by
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  rw [Fintype.card_fun, hcard, Fintype.card_fin]
  push_cast
  rw [← pow_mul]
  ring_nf

/-- At the bias `λ = α / (m·log₂|F|)` of Theorem B.4, the `hlarge` hypothesis of
`exists_generalDimension_canonicalLineSampler` follows from the comparison
`4·(N²/α + 1)² < 2^N`, `N = m·log₂|F|`, which `exists_threshold_aghpSeedFits` provides for large
`N`. -/
theorem canonicalLineSampler_hlarge_of_aghpSeedFits
    {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {n : ℕ} {alpha : ℝ}
    (halpha : 0 < alpha)
    (hN : 0 < (n + 1) * Module.finrank (ZMod 2) F)
    (hfits :
      4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) ^ 2 / alpha) + 1) ^ 2 <
        (2 : ℝ) ^ ((n + 1) * Module.finrank (ZMod 2) F)) :
    4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) /
        (alpha / (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ))) + 1) ^ 2 <
      ((Fintype.card (Fin (n + 1) → F) : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hdiv :
      ((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) /
          (alpha / (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ))) =
        ((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ)) ^ 2 / alpha := by
    field_simp
  rw [hdiv, card_fun_fin_eq_two_pow F n]
  exact hfits

/-- **The general-dimension canonical-line sampler at the bias of Theorem B.4.**

`exists_generalDimension_canonicalLineSampler` at `λ = α/(m·log₂|F|)`, the bias Theorem B.4
(`exists_bsvwLowDegreeTestConstant`) requires, with `hlarge` replaced by the hypothesis
`hfits : 4·(N²/α + 1)² < 2^N` for `N = m·log₂|F|`; `exists_threshold_aghpSeedFits` shows `hfits`
holds once `N` passes a threshold depending only on `α`. The sampler has nonzero directions with
nonzero pivot coordinates, is `λ`-biased, and has fewer than `4·(N/λ + 1)²` seeds. -/
theorem exists_generalDimension_canonicalLineSampler_of_aghpSeedFits
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {n : ℕ} {alpha : ℝ}
    (halpha : 0 < alpha)
    (hN : 0 < (n + 1) * Module.finrank (ZMod 2) F)
    (hfits :
      4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) ^ 2 / alpha) + 1) ^ 2 <
        (2 : ℝ) ^ ((n + 1) * Module.finrank (ZMod 2) F)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)),
      (∀ y : Y, direction y ≠ 0) ∧
      (∀ y : Y, direction y (pivot y) ≠ 0) ∧
      finiteFieldSmallBias (F := F) direction
        (alpha / (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ)) ∧
      ((Fintype.card Y : ℕ) : ℝ) <
        4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) /
          (alpha / (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ))) + 1) ^ 2 := by
  have hNpos : (0 : ℝ) < (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hlambda : 0 < alpha / (((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) := by
    positivity
  exact exists_generalDimension_canonicalLineSampler (F := F) (n := n) hN hlambda
    (canonicalLineSampler_hlarge_of_aghpSeedFits halpha hN hfits)

end

end
end PCP.BGHSV04
