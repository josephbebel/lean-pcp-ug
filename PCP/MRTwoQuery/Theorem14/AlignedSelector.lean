import PCP.MRTwoQuery.Statements.Producers

/-!
# The aligned grid-parameter selector for Theorem 14 of Moshkovitz–Raz

This file constructs the parameters of the §9.6 grid construction used in the proof of Theorem 14
of Moshkovitz and Raz, "Two Query PCP with Sub-Constant Error" (subfield `𝕂`, field `𝔽`, decoding
degree `d'`, and the grid dimensions), in an order that makes the condition
`|𝔽|² < 8|𝕂|d'²` (called hMD below, as in `theorem14_hMD_aligned`) hold.

## Aligning the decoding degree with the field size

If `d'` is fixed first and `|𝔽|` is then chosen as a power of `|𝕂|` above the field budget,
`|𝔽|` overshoots by a factor up to `|𝕂|`, and hMD would require `|𝕂|·(1/ε)^1574 < 8`, which is
impossible. The selector here chooses `|𝔽|` first and then sets `d' := |𝔽|/C`, so the ratio of
`|𝔽|` to `d'` is the scale `C`, and `|𝕂| ≥ 4C²` gives hMD.

This requires the §18 field budget of Theorem 14 to be linear in `d'`, so that it can be absorbed
into `C`. The first part of the file proves this: every budget term of the form `⌈num·X⌉` is at
most `num·⌈X⌉`, so `budget(d') ≤ (polylog scale)·d'`.

## Main definitions and results

* `section96AlignedGridDim`, `section96AlignedGridAlpha`, ..., `section96AlignedDecodingDegree`:
  the chosen parameters, as total definitions.
* `section96AlignedGridSelection`: the selected grid parameters.
* `section96SelectParametersForGridAligned_nonempty`: the selection exists and satisfies the
  prime and `Δ` floors and hMD.
* `log_alignedDecodingDegree_le`, `log_alignedInnerDecodingDegree_le`: logarithmic bounds on the
  chosen decoding degrees, used for the size bounds of Theorem 14.
-/

noncomputable section
open scoped BigOperators

namespace PCP.MRTwoQuery
section

/-- For `n : ℕ` and `x : ℝ`, `⌈n·x⌉ ≤ n·⌈x⌉`: the right side is an integer at least `n·x`. This is
why the Theorem 14 field budget is linear in `d'`. -/
theorem nat_ceil_mul_natCast_le (n : ℕ) (x : ℝ) :
    Nat.ceil ((n : ℝ) * x) ≤ n * Nat.ceil x := by
  rw [Nat.ceil_le]
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg n)

/-- The §18 field budget is linear in `d'`: `theorem14FieldBudgetMin ε d' = ⌈d'·(1/ε)^787⌉ ≤
⌈(1/ε)^787⌉·d'`. For `1/ε ≤ (log n)^α` the scale `⌈(1/ε)^787⌉` is polylogarithmic in `n`. -/
theorem theorem14FieldBudgetMin_le_linear (ε : ℝ) (d' : ℕ) :
    theorem14FieldBudgetMin ε d' ≤ Nat.ceil (Real.rpow ((1 : ℝ) / ε) (787 : ℕ)) * d' := by
  rw [theorem14FieldBudgetMin, Nat.mul_comm]
  exact nat_ceil_mul_natCast_le d' _

/-- The scaled real-power field budget is linear in its numerator:
`theorem14ScaledFieldRealRpowBudgetMin ε C e num = ⌈num·(C/ε)^(1/e)⌉ ≤ ⌈(C/ε)^(1/e)⌉·num`. -/
theorem theorem14ScaledFieldRealRpowBudgetMin_le_linear (ε C e : ℝ) (num : ℕ) :
    theorem14ScaledFieldRealRpowBudgetMin ε C e num ≤
      Nat.ceil (Real.rpow (C / ε) e⁻¹) * num := by
  rw [theorem14ScaledFieldRealRpowBudgetMin, Nat.mul_comm]
  exact nat_ceil_mul_natCast_le num _

/-- The field-code budget is linear in its numerator: `theorem14FieldCodeBudgetMin ε num =
theorem14FieldBudgetMin (ε/κ) num ≤ ⌈(κ/ε)^787⌉·num` (`κ = theorem14CodeAbsorptionConstant`). -/
theorem theorem14FieldCodeBudgetMin_le_linear (ε : ℝ) (num : ℕ) :
    theorem14FieldCodeBudgetMin ε num ≤
      Nat.ceil (Real.rpow ((1 : ℝ) / (ε / theorem14CodeAbsorptionConstant)) (787 : ℕ)) * num := by
  rw [theorem14FieldCodeBudgetMin]
  exact theorem14FieldBudgetMin_le_linear _ num

/-- The polylogarithmic cofactor `Bmax` in the bound on the grid decoding degree: each of the six
terms of the maximum `section96GridDecodingDegree` is at most `(k+1)·d` times one of the six
terms of this maximum. -/
def section96GridDecodeCofactor (k j d Delta : ℕ) : ℕ :=
  max ((1 + k + Nat.clog 2 (d + 2) + Delta) ^ 4)
    (max 1
      (max (section96GridInnerDim k d)
        (max (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
          (max (Nat.ceil ((12 : ℝ) * (((j + 1) * section96GridInnerDim k d : ℕ) : ℝ)
                  * PCP.logNatSize ((j + 1) * section96GridInnerDim k d)))
            ((4 * Nat.clog 2 ((j + 1) * section96GridInnerDim k d + 1)) *
              ((j + 1) * section96GridInnerDim k d))))))

/-- `D0 = section96GridDecodingDegree k j d Delta ≤
(k+1)·d · section96GridDecodeCofactor k j d Delta` for `0 < (k+1)·d`. Every term of the maximum
has the factor `(k+1)d`, using `⌈12·(k+1)d·L⌉ ≤ (k+1)d·(⌈12L⌉+1)` for the ceiling term. -/
theorem section96GridDecodingDegree_le (k j d Delta : ℕ) (hcpos : 0 < (k + 1) * d) :
    section96GridDecodingDegree k j d Delta ≤
      (k + 1) * d * section96GridDecodeCofactor k j d Delta := by
  have hc0 : (0 : ℝ) ≤ (((k + 1) * d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcR1 : (1 : ℝ) ≤ (((k + 1) * d : ℕ) : ℝ) := by
    have : 1 ≤ (k + 1) * d := hcpos
    exact_mod_cast this
  have hLnn : (0 : ℝ) ≤ PCP.logNatSize ((k + 1) * d) := by
    have h2 : Real.log 2 ≤ PCP.logNatSize ((k + 1) * d) := by
      unfold PCP.logNatSize
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (le_max_right _ _))
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hL4 :
      Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d)) ≤
        ((k + 1) * d) * (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1) := by
    have e1 : ((Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ)
          * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ)
        ≤ (12 : ℝ) * (((k + 1) * d : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * d) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one
        (mul_nonneg (mul_nonneg (by norm_num) hc0) hLnn))
    have e2 : (12 : ℝ) * PCP.logNatSize ((k + 1) * d)
        ≤ ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) := Nat.le_ceil _
    have e3 : (((k + 1) * d : ℕ) : ℝ) * ((12 : ℝ) * PCP.logNatSize ((k + 1) * d))
        ≤ (((k + 1) * d : ℕ) : ℝ)
            * ((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left e2 hc0
    have hcastR : ((((k + 1) * d) * (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
            : ℕ) : ℝ)
        = (((k + 1) * d : ℕ) : ℝ)
            * (((Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ) + 1) := by
      push_cast; ring
    have hreal : ((Nat.ceil ((12 : ℝ) * (((k + 1) * d : ℕ) : ℝ)
          * PCP.logNatSize ((k + 1) * d)) : ℕ) : ℝ)
        ≤ ((((k + 1) * d) * (Nat.ceil ((12 : ℝ) * PCP.logNatSize ((k + 1) * d)) + 1)
            : ℕ) : ℝ) := by
      rw [hcastR]; nlinarith [e1, e3, hcR1]
    exact_mod_cast hreal
  rw [section96GridDecodeCofactor, section96GridDecodingDegree]
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
  · exact le_trans
      (Nat.mul_le_mul (Nat.le_mul_of_pos_left d (Nat.succ_pos k)) (le_refl _))
      (Nat.mul_le_mul (le_refl _) (le_max_left _ _))
  · refine le_trans (le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul (le_refl _) (le_max_of_le_right (le_max_left _ _)))
  · refine le_trans (le_of_eq ?_)
      (Nat.mul_le_mul (le_refl _)
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    unfold section96GridInnerDim; ring
  · exact le_trans hL4
      (Nat.mul_le_mul (le_refl _)
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  · exact Nat.mul_le_mul (le_refl _)
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_left _ _)))))
  · exact Nat.mul_le_mul (le_refl _)
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_right _ _)))))

/-- `D0/((k+1)·d) ≤ section96GridDecodeCofactor k j d Delta`. This is the polylogarithmic quotient
`Q` in the bound `alignedInnerDecodingDegree_le` on the inner decoding degree. -/
theorem section96GridDecodingDegree_div_le (k j d Delta : ℕ) (hcpos : 0 < (k + 1) * d) :
    section96GridDecodingDegree k j d Delta / ((k + 1) * d) ≤
      section96GridDecodeCofactor k j d Delta := by
  refine le_trans (Nat.div_le_div_right (section96GridDecodingDegree_le k j d Delta hcpos)) ?_
  rw [Nat.mul_div_cancel_left _ hcpos]

/-! ### The field budget is linear in `d'`

`fieldBudgetT14` is a nested maximum of 10 terms: 8 linear in `d'` (numerator `m·d'`) and 2 capped
terms (`innerDec^{10}`, `innerDec^{6}`). The lemmas below bound each term by `scale·d'` (linear
terms) or `scale·cap^p` (capped terms, using `innerDec ≤ |𝕂|³·Q` from
`alignedInnerDecodingDegree_le`), and fold them into `max budgetCap (budgetScale·d')`. The bound
`fieldBudgetT14 ≤ max budgetCap (budgetScale·d')` itself is `theorem14FieldBudgetT14_le` in
`PCP.MRTwoQuery.Theorem14.Budgets`. -/

/-- A scaled real-power budget with numerator `m·d'` is at most `⌈(C/ε)^{1/e}⌉·m·d'`. -/
theorem theorem14ScaledFieldRealRpowBudgetMin_monomial_le (ε C e : ℝ) (m d' : ℕ) :
    theorem14ScaledFieldRealRpowBudgetMin ε C e (m * d') ≤
      Nat.ceil (Real.rpow (C / ε) e⁻¹) * m * d' := by
  have h := theorem14ScaledFieldRealRpowBudgetMin_le_linear ε C e (m * d')
  rwa [← mul_assoc] at h

/-- A scaled real-power budget with numerator `x^p` is at most `⌈(C/ε)^{1/e}⌉·cap^p` when
`x ≤ cap`. For the `innerDec^{10}` and `innerDec^{6}` terms, `cap = |𝕂|³·Q`
(`alignedInnerDecodingDegree_le`) is polylogarithmic and independent of `d'`. -/
theorem theorem14ScaledFieldRealRpowBudgetMin_pow_le_cap (ε C e : ℝ) (p : ℕ) {x cap : ℕ}
    (h : x ≤ cap) :
    theorem14ScaledFieldRealRpowBudgetMin ε C e (x ^ p) ≤
      Nat.ceil (Real.rpow (C / ε) e⁻¹) * cap ^ p := by
  refine le_trans (theorem14ScaledFieldRealRpowBudgetMin_le_linear ε C e (x ^ p)) ?_
  gcongr

/-- The field-code budget with numerator `m·d'` is linear in `d'`. -/
theorem theorem14FieldCodeBudgetMin_monomial_le (ε : ℝ) (m d' : ℕ) :
    theorem14FieldCodeBudgetMin ε (m * d') ≤
      Nat.ceil (Real.rpow ((1 : ℝ) / (ε / theorem14CodeAbsorptionConstant)) (787 : ℕ)) * m * d' := by
  have h := theorem14FieldCodeBudgetMin_le_linear ε (m * d')
  rwa [← mul_assoc] at h

/-- `16·d' + 1 ≤ 17·d'` for `d' ≥ 1`. -/
theorem sixteen_mul_succ_le (d' : ℕ) (h : 1 ≤ d') : 16 * d' + 1 ≤ 17 * d' := by omega

/-- A budget `max (scaled ε₁ …) (scaled ε₂ …)` with numerator `m·d'` is at most `S·d'` when both
scales are at most `S`. (Every `theorem14Outer*BudgetT14` has this form.) -/
theorem two_scaled_monomial_le (ε₁ ε₂ C e : ℝ) (m d' S : ℕ)
    (hS₁ : Nat.ceil (Real.rpow (C / ε₁) e⁻¹) * m ≤ S)
    (hS₂ : Nat.ceil (Real.rpow (C / ε₂) e⁻¹) * m ≤ S) :
    max (theorem14ScaledFieldRealRpowBudgetMin ε₁ C e (m * d'))
        (theorem14ScaledFieldRealRpowBudgetMin ε₂ C e (m * d')) ≤ S * d' :=
  max_le
    (le_trans (theorem14ScaledFieldRealRpowBudgetMin_monomial_le ε₁ C e m d') (by gcongr))
    (le_trans (theorem14ScaledFieldRealRpowBudgetMin_monomial_le ε₂ C e m d') (by gcongr))

/-- A budget `max (scaled ε₁ …) (scaled ε₂ …)` with numerator `x^p` is at most `Cap` when `x ≤ cap`
and both capped values are at most `Cap`. (This covers the `innerDec^{10}` and `innerDec^{6}`
terms.) -/
theorem two_scaled_pow_le_cap (ε₁ ε₂ C e : ℝ) (p : ℕ) {x cap : ℕ} (hx : x ≤ cap) (Cap : ℕ)
    (hC₁ : Nat.ceil (Real.rpow (C / ε₁) e⁻¹) * cap ^ p ≤ Cap)
    (hC₂ : Nat.ceil (Real.rpow (C / ε₂) e⁻¹) * cap ^ p ≤ Cap) :
    max (theorem14ScaledFieldRealRpowBudgetMin ε₁ C e (x ^ p))
        (theorem14ScaledFieldRealRpowBudgetMin ε₂ C e (x ^ p)) ≤ Cap :=
  max_le
    (le_trans (theorem14ScaledFieldRealRpowBudgetMin_pow_le_cap ε₁ C e p hx) hC₁)
    (le_trans (theorem14ScaledFieldRealRpowBudgetMin_pow_le_cap ε₂ C e p hx) hC₂)

/-- A linear term `a ≤ scale·d'` with `scale ≤ budgetScale` is at most
`max budgetCap (budgetScale·d')`. -/
theorem budget_le_maxCap_of_scale {a scale budgetScale d' budgetCap : ℕ}
    (h : a ≤ scale * d') (hs : scale ≤ budgetScale) :
    a ≤ max budgetCap (budgetScale * d') :=
  le_trans h (le_trans (by gcongr) (le_max_right _ _))

/-- A capped term `a ≤ c` with `c ≤ budgetCap` is at most `max budgetCap X`. -/
theorem budget_le_maxCap_of_cap {a c budgetCap X : ℕ} (h : a ≤ c) (hc : c ≤ budgetCap) :
    a ≤ max budgetCap X :=
  le_trans h (le_trans hc (le_max_left _ _))

/-- The nested maximum of `fieldBudgetT14` is at most `max budgetCap (budgetScale·d')`, given the
8 linear bounds `≤ budgetScale·d'` (`c1` = `16d'+1`, `c2` = field, `c3` = code, `c4` = scaled inner,
`c5` = distance, `c6` = RMRR field, and the absorption terms `aF`, `aD`) and the 2 capped bounds
`≤ budgetCap` (`cap7` = `innerDec^{10}`, `cap8` = `innerDec^{6}`). The tree of maxima is that of
`fieldBudgetT14 = max fieldBudgetCoreT14 (max outerAbsorptionField outerAbsorptionDimDecoding)`. -/
theorem fieldBudgetT14_fold_template
    {c1 c2 c3 c4 c5 c6 cap7 cap8 aF aD budgetCap budgetScale d' : ℕ}
    (h1 : c1 ≤ budgetScale * d') (h2 : c2 ≤ budgetScale * d') (h3 : c3 ≤ budgetScale * d')
    (h4 : c4 ≤ budgetScale * d') (h5 : c5 ≤ budgetScale * d') (h6 : c6 ≤ budgetScale * d')
    (h7 : cap7 ≤ budgetCap) (h8 : cap8 ≤ budgetCap)
    (hF : aF ≤ budgetScale * d') (hD : aD ≤ budgetScale * d') :
    max (max c1 (max c2 (max c3 (max c4 (max c5 (max c6 (max cap7 cap8)))))))
        (max aF aD) ≤ max budgetCap (budgetScale * d') := by
  have hlin : ∀ {x : ℕ}, x ≤ budgetScale * d' → x ≤ max budgetCap (budgetScale * d') :=
    fun h => le_trans h (le_max_right _ _)
  have hcap : ∀ {x : ℕ}, x ≤ budgetCap → x ≤ max budgetCap (budgetScale * d') :=
    fun h => le_trans h (le_max_left _ _)
  exact max_le
    (max_le (hlin h1) (max_le (hlin h2) (max_le (hlin h3) (max_le (hlin h4)
      (max_le (hlin h5) (max_le (hlin h6) (max_le (hcap h7) (hcap h8))))))))
    (max_le (hlin hF) (hlin hD))

/-! ### Field coverage at a combined scale `C`

`section96GridFieldBound_aligned_le` (in `PCP.MRTwoQuery.Section8Realizations`) is stated at the
scale `C = section96FieldScale …`. The selector needs a scale that also dominates the scales of the
§18 field budget, so that the Theorem 14 `requestedFieldBound` is covered as well. The lemma below
allows any `C ≥ section96FieldScale …`: the structural floor is still at most `max Bindep (C·d')`,
so `C·(F/C) ≤ F` covers it, and `|𝕂| ≥ 4C²` gives hMD. -/

/-- Field coverage at a combined scale. Let `C ≥ section96FieldScale …` and `d' := F/C`. If `1 ≤ C`,
`4C² ≤ K`, `C·(D0+1) ≤ F`, `Bindep ≤ F` and `innerDec ≤ d'`, then `D0 ≤ d'`,
`section96GridFieldBound(…,d',…) ≤ F`, and hMD `F² < 8K·d'²`. The case
`C = section96FieldScale …` is `section96GridFieldBound_aligned_le`. -/
theorem section96GridFieldBound_aligned_le_of_scale
    {gridAlpha k j m innerDim innerDec D0 K F C : ℕ}
    (hCscale : section96FieldScale k j m innerDim ≤ C)
    (hC1 : 1 ≤ C)
    (hK : 4 * C ^ 2 ≤ K)
    (hFtarget : C * (D0 + 1) ≤ F)
    (hBindep :
      max gridAlpha (max (2 * j + 2) ((32 * section96AbsorbBase ^ 2 * innerDim) ^ 8)) ≤ F)
    (hinner : innerDec ≤ F / C) :
    D0 ≤ F / C ∧
      section96GridFieldBound gridAlpha k j m (F / C) innerDim innerDec ≤ F ∧
      F ^ 2 < 8 * K * (F / C) ^ 2 := by
  obtain ⟨hD0, hCd'le, _hFlt, hMD⟩ := theorem14_hMD_aligned hC1 hFtarget hK
  refine ⟨hD0, ?_, hMD⟩
  have hCpos : 0 < C := hC1
  have hCF : C ≤ F := by
    have h1 : C * 1 ≤ C * (D0 + 1) := Nat.mul_le_mul (le_refl _) (by omega)
    simpa using le_trans h1 hFtarget
  have hd'1 : 1 ≤ F / C := (Nat.one_le_div_iff hCpos).mpr hCF
  have hscale :=
    section96GridFieldBound_le_scale gridAlpha k j m (F / C) innerDim innerDec hd'1 hinner
  refine hscale.trans (max_le hBindep ?_)
  exact le_trans (by gcongr) hCd'le

/-- Field-budget coverage: if `fieldBudget ≤ max budgetCap (budgetScale·d')`, `budgetScale ≤ C`,
`C·d' ≤ |𝔽|` and `budgetCap ≤ |𝔽|`, then `fieldBudget ≤ |𝔽|`. Together with
`section96GridFieldBound_aligned_le_of_scale`, a single `d' := |𝔽|/C` covers both the structural
grid floor and the §18 field budget. -/
theorem section96FieldBudget_aligned_cover
    {fieldBudget budgetScale budgetCap C fieldCard d' : ℕ}
    (hfold : fieldBudget ≤ max budgetCap (budgetScale * d'))
    (hscale : budgetScale ≤ C)
    (hCd' : C * d' ≤ fieldCard)
    (hcap : budgetCap ≤ fieldCard) :
    fieldBudget ≤ fieldCard :=
  le_trans hfold (max_le hcap (le_trans (by gcongr) hCd'))

/-! ### Logarithmic bounds on the decoding degrees

The decoding degree `d' := |𝔽|/C` need not stay near the grid floor `D0`: the choice
`|𝔽| = |𝕂|^{g₂'}` overshoots the field target by a factor up to `|𝕂|³` (the granularity `|𝕂|`, the
choice `g₂' = max 2 g₂` that makes `𝕂` a proper subfield, and the slack in `fieldCard_le`), so
`d' ≲ |𝕂|³·(fieldTarget+2)`. Since `log|𝕂| = O(log log n)`, this adds only `3·log|𝕂|` to the
logarithm. The lemmas below give `log d' ≤ 3·log|𝕂| + log(fieldTarget+2)` and the corresponding
bound for the inner decoding degree. -/
/-- If `n ≤ |𝕂|³·M` with `|𝕂| ≥ 1` and `M ≥ 1`, then `log n ≤ 3·log|𝕂| + log M`. It is applied with
`M = fieldTarget+2` for `d'` and with `M = Q` (polylogarithmic) for `innerDec`. -/
theorem log_le_of_le_cube_mul {n subfieldCard M : ℕ} (hsc : 1 ≤ subfieldCard) (hM : 1 ≤ M)
    (hbound : n ≤ subfieldCard ^ 3 * M) :
    Real.log (n : ℝ) ≤ 3 * Real.log (subfieldCard : ℝ) + Real.log (M : ℝ) := by
  have hscR : (1 : ℝ) ≤ (subfieldCard : ℝ) := by exact_mod_cast hsc
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hbR : (n : ℝ) ≤ (subfieldCard : ℝ) ^ 3 * (M : ℝ) := by exact_mod_cast hbound
  have hlogsc_nn : 0 ≤ Real.log (subfieldCard : ℝ) := Real.log_nonneg hscR
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hMR
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith
  · have hposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
    have hlog := Real.log_le_log hposR hbR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    linarith [hlog]

/-- If `|𝔽| ≤ |𝕂|³·(fieldTarget+2)` (the bound `fieldCard_le` of the selector), then `d' := |𝔽|/C`
satisfies `log d' ≤ 3·log|𝕂| + log(fieldTarget+2)`. Compared with `D0`, the extra term
`3·log|𝕂|` is `O(log log n)`. -/
theorem log_alignedDecodingDegree_le
    {subfieldCard fieldTarget C fieldCard : ℕ} (hsc : 1 ≤ subfieldCard)
    (hfieldCard_le :
      fieldCard ≤
        subfieldCard ^ 2 * (subfieldCard * (fieldTarget + 2)) * subfieldCard ^ (0 : ℕ)) :
    Real.log ((fieldCard / C : ℕ) : ℝ) ≤
      3 * Real.log (subfieldCard : ℝ) + Real.log ((fieldTarget : ℝ) + 2) := by
  have hbound : fieldCard / C ≤ subfieldCard ^ 3 * (fieldTarget + 2) := by
    have hdiv : fieldCard / C ≤ fieldCard := Nat.div_le_self _ _
    have heq : subfieldCard ^ 2 * (subfieldCard * (fieldTarget + 2)) * subfieldCard ^ (0 : ℕ)
        = subfieldCard ^ 3 * (fieldTarget + 2) := by ring
    exact hdiv.trans (hfieldCard_le.trans (le_of_eq heq))
  have h := log_le_of_le_cube_mul hsc (show 1 ≤ fieldTarget + 2 by omega) hbound
  rwa [show ((fieldTarget + 2 : ℕ) : ℝ) = (fieldTarget : ℝ) + 2 by push_cast; ring] at h

/-- With `kg := (k+1)·gridEncDeg`, if `|𝔽| ≤ |𝕂|³·(fieldTarget+2)` and `fieldTarget+2 ≤ C·kg·Q`,
then `innerDec = (|𝔽|/C)/kg ≤ |𝕂|³·Q`. Here `Q` is polylogarithmic, so (unlike `innerDec ≤ d'`) this
bound keeps the `innerDec^{10}` and `innerDec^{6}` budget terms polylogarithmic. -/
theorem alignedInnerDecodingDegree_le
    {subfieldCard fieldTarget C fieldCard kg Q : ℕ} (hkg : 0 < kg) (hC : 0 < C)
    (hfieldCard_le : fieldCard ≤ subfieldCard ^ 3 * (fieldTarget + 2))
    (htgt : fieldTarget + 2 ≤ C * kg * Q) :
    (fieldCard / C) / kg ≤ subfieldCard ^ 3 * Q := by
  rw [Nat.div_div_eq_div_mul]
  calc fieldCard / (C * kg)
      ≤ (subfieldCard ^ 3 * (fieldTarget + 2)) / (C * kg) := Nat.div_le_div_right hfieldCard_le
    _ ≤ (subfieldCard ^ 3 * (C * kg * Q)) / (C * kg) := Nat.div_le_div_right (by gcongr)
    _ = subfieldCard ^ 3 * Q := by
        rw [show subfieldCard ^ 3 * (C * kg * Q) = (subfieldCard ^ 3 * Q) * (C * kg) by ring]
        exact Nat.mul_div_cancel _ (Nat.mul_pos hC hkg)

/-- Under the hypotheses of `alignedInnerDecodingDegree_le` and `|𝕂|, Q ≥ 1`,
`log innerDec ≤ 3·log|𝕂| + log Q`; both terms are `O(log log n)`. -/
theorem log_alignedInnerDecodingDegree_le
    {subfieldCard fieldTarget C fieldCard kg Q : ℕ} (hkg : 0 < kg) (hC : 0 < C)
    (hsc : 1 ≤ subfieldCard) (hQ : 1 ≤ Q)
    (hfieldCard_le : fieldCard ≤ subfieldCard ^ 3 * (fieldTarget + 2))
    (htgt : fieldTarget + 2 ≤ C * kg * Q) :
    Real.log (((fieldCard / C) / kg : ℕ) : ℝ) ≤
      3 * Real.log (subfieldCard : ℝ) + Real.log (Q : ℝ) :=
  log_le_of_le_cube_mul hsc hQ (alignedInnerDecodingDegree_le hkg hC hfieldCard_le htgt)

/-! ### The aligned grid selector

Fixing `decodingDegree = D0 = section96GridDecodingDegree …` (the grid floor) and then choosing
`|𝔽|` above the field budget makes hMD `|𝔽|² < 8|𝕂|·D0²` fail: `|𝔽| = |𝕂|^{g₂'}` overshoots by a
factor up to `|𝕂|`, so `|𝕂|·(1/ε)^1574 < 8` would be needed.

The aligned selector reverses the order: choose `|𝕂| ≥ max (4C²) (p²·⌈(1/ε)^1574⌉)`, where `C` is
the combined scale; choose `|𝔽|` a power of `|𝕂|` above `max (max Bindep budgetCap) (C·(D0+1))`;
and set `decodingDegree := |𝔽|/C`. Then `decodingDegree ≥ D0`, the ratio of `|𝔽|` to
`decodingDegree` is `C`, and hMD follows from `section96GridFieldBound_aligned_le_of_scale`.
Moreover `decodingDegree/|𝔽| ≈ 1/C` is small (`C ≥ 262145`), which gives the `δ_min`-absorption
fields of `Section96SelectedParameters`.

The source `section96SelectedSource fieldCard gridDim gridEncDeg decodingDegree …` of
`PCP.MRTwoQuery.Section8Realizations` is parametric in `decodingDegree`, so `d' := |𝔽|/C` can be
used directly. The natural-number floors among the fields of `Section96SelectedParameters` all
follow from the single bound `section96GridFieldBound(…,d',…) ≤ |𝔽|` through the
`section96GridFieldBound_*_le` lemmas, and `hHMDSubfieldFloor` follows from the floor
`|𝕂| ≥ p²·⌈(1/ε)^1574⌉`.

The definitions below lead to `section96AlignedGridSelection`;
`section96SelectParametersForGridAligned_nonempty` gives the selected parameters together with
the prime and `Δ` floors and `|𝔽|² < 8|𝕂|·d'²`, under the core parameter range, `0 < α ≤ 1/4`,
and explicit thresholds on the prime and `Δ`. -/

/-! ### The grid parameters

These definitions name the grid dimension, alphabet and encoding degree used by the selector, so
that its hypotheses and conclusions can be stated with them. -/

/-- The grid dimension `m = max 5 ⌈ℓ^{1-α}⌉₊`, where `ℓ = logb 2 n`. -/
def section96AlignedGridDim (α : ℝ) (n : ℕ) : ℕ := max 5 ⌈Real.rpow (Real.logb 2 n) (1 - α)⌉₊

/-- The grid alphabet size `h = 2^{max 1 ⌈ℓ^α⌉₊}`, where `ℓ = logb 2 n`. The `max 1` gives `h ≥ 2`
for all `n` and `α`; for `2 ≤ n` and `0 < α` it equals `2^⌈ℓ^α⌉₊`
(`section96AlignedGridAlpha_eq_of_two_le`). -/
def section96AlignedGridAlpha (α : ℝ) (n : ℕ) : ℕ :=
  2 ^ max 1 ⌈Real.rpow (Real.logb 2 n) α⌉₊

/-- The grid encoding degree `d = m·(h-1)`. -/
def section96AlignedGridEncDeg (α : ℝ) (n : ℕ) : ℕ :=
  section96AlignedGridDim α n * (section96AlignedGridAlpha α n - 1)

/-- The inner dimension `4b = section96GridInnerDim k d`. -/
def section96AlignedInnerDim (α : ℝ) (n k : ℕ) : ℕ :=
  section96GridInnerDim k (section96AlignedGridEncDeg α n)

/-- The grid decoding-degree floor `D0`, a lower bound on the decoding degree `d' = |𝔽|/C`. -/
def section96AlignedD0 (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin : ℕ) : ℕ :=
  section96GridDecodingDegree k (k + profile.T (section96DeltaChoice profile DeltaMin))
    (section96AlignedGridEncDeg α n) (section96DeltaChoice profile DeltaMin)

/-- The combined scale `C = max (section96FieldScale …) (budgetScaleFn Δ m)`. -/
def section96AlignedC (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin : ℕ)
    (budgetScaleFn : ℕ → ℕ → ℕ) : ℕ :=
  max (section96FieldScale k (k + profile.T (section96DeltaChoice profile DeltaMin))
        (section96AlignedGridDim α n) (section96AlignedInnerDim α n k))
    (budgetScaleFn (section96DeltaChoice profile DeltaMin) (section96AlignedGridDim α n))

/-- The part `Bindep` of the field floor that does not depend on `d'`. -/
def section96AlignedBindep (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin : ℕ) : ℕ :=
  max (section96AlignedGridAlpha α n)
    (max (2 * (k + profile.T (section96DeltaChoice profile DeltaMin)) + 2)
      ((32 * section96AbsorbBase ^ 2 * section96AlignedInnerDim α n k) ^ 8))

/-- The field target `max Bindep (C·(D0+1))`, below which `|𝔽|` may not lie. -/
def section96AlignedFieldTarget (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) : ℕ :=
  max (section96AlignedBindep profile α n k DeltaMin)
    (section96AlignedC profile α n k DeltaMin budgetScaleFn *
      (section96AlignedD0 profile α n k DeltaMin + 1))

/-- The floor below which `|𝕂|` may not lie: the maximum of `4C²`, `p²·⌈(1/ε)^1574⌉` (with the
prime's upper bound in place of `p`), the outer-root subfield bound, and the requested subfield
budget. -/
def section96AlignedSubfieldFloor (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  max (4 * section96AlignedC profile α n k DeltaMin budgetScaleFn ^ 2)
    (max ((2 * max 1 pmin) ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)))
      (max (section96GridSubfieldBound (section96AlignedGridDim α n))
        (subfieldBudgetOfGridDim (section96AlignedGridDim α n))))

/-! ### The chosen parameters

Each chosen parameter is a definition (using `.choose` on the Bertrand and `Nat.clog` existence
statements where a choice is made), and each fact about the choices is a separate lemma about
these definitions. -/

/-- For `0 < α` and `2 ≤ n`, `section96AlignedGridAlpha α n = 2 ^ ⌈ℓ^α⌉₊`. -/
theorem section96AlignedGridAlpha_eq_of_two_le {α : ℝ} {n : ℕ} (hα : 0 < α) (hn : 2 ≤ n) :
    section96AlignedGridAlpha α n = 2 ^ ⌈Real.rpow (Real.logb 2 n) α⌉₊ := by
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 n := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hra1 : (1 : ℝ) ≤ Real.rpow (Real.logb 2 n) α := Real.one_le_rpow hℓ1 (le_of_lt hα)
  have h1 : 1 ≤ ⌈Real.rpow (Real.logb 2 n) α⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Real.rpow (Real.logb 2 n) α⌉₊ : ℝ) := le_trans hra1 (Nat.le_ceil _)
    exact_mod_cast this
  rw [section96AlignedGridAlpha, max_eq_right h1]

/-- `5 ≤ gridDim`, unconditionally. -/
theorem section96AlignedGridDim_ge_five (α : ℝ) (n : ℕ) : 5 ≤ section96AlignedGridDim α n :=
  le_max_left _ _

/-- `2 ≤ gridAlpha`, unconditionally (by the `max 1` in `section96AlignedGridAlpha`). -/
theorem two_le_section96AlignedGridAlpha (α : ℝ) (n : ℕ) : 2 ≤ section96AlignedGridAlpha α n :=
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ section96AlignedGridAlpha α n := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

/-- `0 < gridEncDeg`, unconditionally. -/
theorem section96AlignedGridEncDeg_pos (α : ℝ) (n : ℕ) : 0 < section96AlignedGridEncDeg α n := by
  have h5 := section96AlignedGridDim_ge_five α n
  have h2 := two_le_section96AlignedGridAlpha α n
  exact Nat.mul_pos (by omega) (by omega)

/-- `0 < (k+1)·gridEncDeg`, unconditionally. -/
theorem section96AlignedKdPos (α : ℝ) (n k : ℕ) :
    0 < (k + 1) * section96AlignedGridEncDeg α n :=
  Nat.mul_pos (by omega) (section96AlignedGridEncDeg_pos α n)

/-- A prime `p ∈ [pmin, 2·max 1 pmin]`, by Bertrand's postulate. -/
def section96AlignedPrime (pmin : ℕ) : ℕ :=
  (section96_exists_bounded_prime_ge pmin).choose

theorem section96AlignedPrime_ge (pmin : ℕ) : pmin ≤ section96AlignedPrime pmin :=
  (section96_exists_bounded_prime_ge pmin).choose_spec.1

theorem section96AlignedPrime_le (pmin : ℕ) : section96AlignedPrime pmin ≤ 2 * max 1 pmin :=
  (section96_exists_bounded_prime_ge pmin).choose_spec.2.1

theorem section96AlignedPrime_prime (pmin : ℕ) : Nat.Prime (section96AlignedPrime pmin) :=
  (section96_exists_bounded_prime_ge pmin).choose_spec.2.2

theorem section96AlignedPrime_two_le (pmin : ℕ) : 2 ≤ section96AlignedPrime pmin :=
  (section96AlignedPrime_prime pmin).two_le

/-- The subfield degree `g₁`: the least exponent for which `p^{g₁}`, with
`p = section96AlignedPrime pmin`, is strictly above the subfield floor
`section96AlignedSubfieldFloor`. -/
def section96AlignedSubfieldDegree (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  (section96_exists_pow_gt_le_mul_add_two (section96AlignedPrime pmin)
    (section96AlignedSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96AlignedPrime_two_le pmin)).choose

/-- The subfield cardinality `|𝕂| = p^{g₁}`. -/
def section96AlignedSubfieldCard (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  section96AlignedPrime pmin ^
    section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim

theorem section96AlignedSubfieldDegree_pos (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    0 < section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim :=
  (section96_exists_pow_gt_le_mul_add_two _ _ (section96AlignedPrime_two_le pmin)).choose_spec.1

/-- The subfield floor is strictly below `|𝕂|`; so `|𝕂|` exceeds `4C²`, the bound of
`hHMDSubfieldFloor`, the outer-root subfield bound, and the requested subfield budget. -/
theorem section96AlignedSubfieldFloor_lt (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim <
      section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
  (section96_exists_pow_gt_le_mul_add_two _ _ (section96AlignedPrime_two_le pmin)).choose_spec.2.1

/-- `|𝕂| ≤ p·(subfieldFloor + 2)`. -/
theorem section96AlignedSubfieldCard_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim ≤
      section96AlignedPrime pmin *
        (section96AlignedSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim + 2) :=
  (section96_exists_pow_gt_le_mul_add_two _ _ (section96AlignedPrime_two_le pmin)).choose_spec.2.2

theorem two_le_section96AlignedSubfieldCard (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    2 ≤ section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim :=
  section8_two_le_prime_power (section96AlignedPrime_prime pmin)
    (section96AlignedSubfieldDegree_pos profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-- The tower exponent `g₂`: the least exponent for which `|𝕂|^{g₂}` is strictly above the field
target `max Bindep (C·(D0+1))`. -/
def section96AlignedG2 (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  (section96_exists_pow_gt_le_mul_add_two
    (section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn)
    (two_le_section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)).choose

/-- The tower exponent `g₂' = max 2 g₂`, which makes `𝕂` a proper subfield of `𝔽`. -/
def section96AlignedG2' (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  max 2 (section96AlignedG2 profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

/-- The field degree `g₁·g₂'`, a multiple of `g₁`. -/
def section96AlignedFieldDegree (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim *
    section96AlignedG2' profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim

/-- The field cardinality `|𝔽| = p^{g₁·g₂'}`. -/
def section96AlignedFieldCard (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  section96AlignedPrime pmin ^
    section96AlignedFieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim

/-- The decoding degree `d' := |𝔽|/C`. -/
def section96AlignedDecodingDegree (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim /
    section96AlignedC profile α n k DeltaMin budgetScaleFn

/-- The inner decoding degree `d'/((k+1)·gridEncDeg)`. -/
def section96AlignedInnerDec (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ℕ :=
  section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim /
    ((k + 1) * section96AlignedGridEncDeg α n)

/-! ### The field tower -/

theorem section96AlignedFieldDegree_pos (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    0 < section96AlignedFieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim :=
  Nat.mul_pos
    (section96AlignedSubfieldDegree_pos profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem section96AlignedSubfieldDegree_dvd (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim ∣
      section96AlignedFieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
  ⟨section96AlignedG2' profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim, rfl⟩

theorem one_lt_section96AlignedFieldCard (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    1 < section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim :=
  Nat.one_lt_pow
    (Nat.pos_iff_ne_zero.mp
      (section96AlignedFieldDegree_pos profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))
    (section96AlignedPrime_prime pmin).one_lt

/-- The field-tower factorization `|𝔽| = |𝕂|^{g₂'}`. -/
theorem section96AlignedFieldCard_eq_pow (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim =
      section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^
        section96AlignedG2' profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim := by
  rw [section96AlignedFieldCard, section96AlignedSubfieldCard, section96AlignedFieldDegree,
    pow_mul]

/-- The field target is strictly below `|𝔽|`, so `C·(D0+1) ≤ |𝔽|` and `Bindep ≤ |𝔽|`. -/
theorem section96AlignedFieldTarget_lt (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn <
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := by
  rw [section96AlignedFieldCard_eq_pow]
  refine lt_of_lt_of_le
    ((section96_exists_pow_gt_le_mul_add_two _ _
      (two_le_section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim)).choose_spec.2.1) ?_
  exact Nat.pow_le_pow_right
    (le_trans (by norm_num)
      (two_le_section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))
    (le_max_right _ _)

/-- `|𝔽| ≤ |𝕂|²·(|𝕂|·(fieldTarget+2))·|𝕂|^0`, the upper bound on `|𝔽|` in the form of the
`fieldCard_le` field (with `deltaFieldDegreeBudget = 0`). -/
theorem section96AlignedFieldCard_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim ≤
      section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^ 2 *
        (section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim *
          (section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn + 2)) *
        section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim ^ (0 : ℕ) := by
  rw [section96AlignedFieldCard_eq_pow]
  have h := section96_fieldCard_upper_of_g2bump
    (section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    0
    (section96AlignedG2 profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)
    (section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn)
    (le_trans (by norm_num)
      (two_le_section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))
    ((section96_exists_pow_gt_le_mul_add_two _ _
      (two_le_section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim)).choose_spec.2.2)
  simpa [section96AlignedG2'] using h

/-! ### Bounds on the combined scale `C` -/

/-- The structural field scale `section96FieldScale …` is at most the combined scale `C`. -/
theorem section96FieldScale_le_alignedC (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) :
    section96FieldScale k (k + profile.T (section96DeltaChoice profile DeltaMin))
        (section96AlignedGridDim α n) (section96AlignedInnerDim α n k) ≤
      section96AlignedC profile α n k DeltaMin budgetScaleFn :=
  le_max_left _ _

/-- `262145 ≤ C`, since the structural field scale is at least `262145`. -/
theorem section96AlignedC_ge_262145 (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) :
    262145 ≤ section96AlignedC profile α n k DeltaMin budgetScaleFn :=
  le_trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (section96FieldScale_le_alignedC profile α n k DeltaMin budgetScaleFn)

theorem one_le_section96AlignedC (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) :
    1 ≤ section96AlignedC profile α n k DeltaMin budgetScaleFn :=
  le_trans (by norm_num) (section96AlignedC_ge_262145 profile α n k DeltaMin budgetScaleFn)

/-! ### Field coverage at the chosen parameters

`section96Aligned_cover` applies `section96GridFieldBound_aligned_le_of_scale` to the chosen
parameters. The three lemmas after it extract its conclusions: `section96Aligned_D0_le`
(`D0 ≤ d'`), `section96Aligned_fieldBound_le` (the structural field floor) and
`section96Aligned_hMD` (hMD). -/

theorem section96Aligned_cover (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedD0 profile α n k DeltaMin ≤
        section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ∧
      section96GridFieldBound (section96AlignedGridAlpha α n) k
          (k + profile.T (section96DeltaChoice profile DeltaMin)) (section96AlignedGridDim α n)
          (section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim)
          (section96AlignedInnerDim α n k)
          (section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim) ≤
        section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ∧
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim ^ 2 <
        8 * section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim *
          section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim ^ 2 := by
  have hK : 4 * section96AlignedC profile α n k DeltaMin budgetScaleFn ^ 2 ≤
      section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _)
      (section96AlignedSubfieldFloor_lt profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))
  have hFtarget : section96AlignedC profile α n k DeltaMin budgetScaleFn *
      (section96AlignedD0 profile α n k DeltaMin + 1) ≤
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
    le_of_lt (lt_of_le_of_lt (le_max_right _ _)
      (section96AlignedFieldTarget_lt profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))
  have hBindep : section96AlignedBindep profile α n k DeltaMin ≤
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _)
      (section96AlignedFieldTarget_lt profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))
  exact section96GridFieldBound_aligned_le_of_scale
    (section96FieldScale_le_alignedC profile α n k DeltaMin budgetScaleFn)
    (one_le_section96AlignedC profile α n k DeltaMin budgetScaleFn)
    hK hFtarget hBindep (Nat.div_le_self _ _)

/-- The grid decoding-degree floor `D0 ≤ d'`. -/
theorem section96Aligned_D0_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedD0 profile α n k DeltaMin ≤
      section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
  (section96Aligned_cover profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim).1

/-- The structural field floor `section96GridFieldBound(…,d',…) ≤ |𝔽|`. -/
theorem section96Aligned_fieldBound_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96GridFieldBound (section96AlignedGridAlpha α n) k
        (k + profile.T (section96DeltaChoice profile DeltaMin)) (section96AlignedGridDim α n)
        (section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim)
        (section96AlignedInnerDim α n k)
        (section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim) ≤
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
  (section96Aligned_cover profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim).2.1

/-- The condition hMD `|𝔽|² < 8·|𝕂|·d'²`. -/
theorem section96Aligned_hMD (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^ 2 <
      8 * section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim *
        section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^ 2 :=
  (section96Aligned_cover profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim).2.2

/-- `32·m ≤ 32·B²·m`, where `B = section96AbsorbBase`. -/
theorem section96Aligned_four_mul_le (m : ℕ) : 32 * m ≤ 32 * section96AbsorbBase ^ 2 * m := by
  have hbase32 : (32 : ℕ) ≤ 32 * section96AbsorbBase ^ 2 :=
    Nat.le_mul_of_pos_right 32 (pow_pos section96AbsorbBase_pos 2)
  calc 32 * m ≤ (32 * section96AbsorbBase ^ 2) * m := Nat.mul_le_mul_right _ hbase32
    _ = 32 * section96AbsorbBase ^ 2 * m := by ring

/-! ### The conditions of `Section96SelectedParameters` at the chosen parameters

Each condition is a separate lemma, derived from the three coverage lemmas above. The local
notation abbreviates the fully applied definitions. -/

section AlignedFacts

variable (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin pmin : ℕ) (ε : ℝ)
  (budgetScaleFn : ℕ → ℕ → ℕ) (subfieldBudgetOfGridDim : ℕ → ℕ)

local notation "mA" => section96AlignedGridDim α n
local notation "hAA" => section96AlignedGridAlpha α n
local notation "encA" => section96AlignedGridEncDeg α n
local notation "innerDimA" => section96AlignedInnerDim α n k
local notation "DeltaA" => section96DeltaChoice profile DeltaMin
local notation "jA" => k + profile.T (section96DeltaChoice profile DeltaMin)
local notation "D0A" => section96AlignedD0 profile α n k DeltaMin
local notation "KA" =>
  section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "FA" =>
  section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "dA" =>
  section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "innerDecA" =>
  section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim

/-- `1 ≤ innerDim`. -/
theorem one_le_section96AlignedInnerDim : 1 ≤ innerDimA := by
  show 1 ≤ section96GridInnerDim k (section96AlignedGridEncDeg α n)
  have := section96GridInnerDim_pos (section96AlignedKdPos α n k)
  omega

/-! #### Subfield floors (from `section96AlignedSubfieldFloor_lt`) -/

/-- The §16 outer-root subfield bound sits strictly below `|𝕂|`. -/
theorem section96Aligned_K_grid : section96GridSubfieldBound mA < KA :=
  lt_of_le_of_lt (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (section96AlignedSubfieldFloor_lt profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_root1_K_absorb : (32 * section96AbsorbBase ^ 2 * mA) ^ 8 ≤ KA :=
  le_of_lt (lt_of_le_of_lt
    (le_of_eq (rfl : (32 * section96AbsorbBase ^ 2 * mA) ^ 8 = section96GridSubfieldBound mA))
    (section96Aligned_K_grid profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim))

theorem section96Aligned_root1_K : (32 * mA) ^ 8 ≤ KA :=
  le_trans (Nat.pow_le_pow_left (section96Aligned_four_mul_le mA) 8)
    (section96Aligned_root1_K_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-! #### Field floors (from `section96Aligned_fieldBound_le` and the `section96GridFieldBound_*_le`
lemmas; the `+1` slack in each floor gives the strict versions) -/

theorem section96Aligned_gridAlpha_le : hAA ≤ FA :=
  le_trans (section96GridFieldBound_gridAlpha_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_distance_absorb : 262144 * dA + 1 ≤ FA :=
  le_trans (section96GridFieldBound_distance_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_dec_lt_field : dA < FA := by
  have h1 : dA ≤ 262144 * dA := Nat.le_mul_of_pos_left _ (by norm_num)
  have h2 := section96Aligned_distance_absorb profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_outerFirst_le :
    4 * section96AbsorbBase ^ 4 * (dA * (k + 1)) + k + 1 ≤ FA :=
  le_trans (section96GridFieldBound_outerFirst_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_first_absorb_nat :
    4 * section96AbsorbBase ^ 4 * (dA * (k + 1)) + k ≤ FA := by
  have h := section96Aligned_outerFirst_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_first_nat : dA * (k + 1) + k < FA := by
  have h1 : dA * (k + 1) ≤ 4 * section96AbsorbBase ^ 4 * (dA * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos section96AbsorbBase_pos 4))
  have h2 := section96Aligned_outerFirst_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_root2_F_absorb :
    mA * dA * (32 * section96AbsorbBase ^ 2 * mA) ^ 4 ≤ FA :=
  le_trans (section96GridFieldBound_outerRoot_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_root2_F : mA * dA * (32 * mA) ^ 4 ≤ FA :=
  le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (section96Aligned_four_mul_le mA) 4))
    (section96Aligned_root2_F_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_twoJ_le : 2 * jA + 2 ≤ FA :=
  le_trans (section96GridFieldBound_two_j_add_two_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_tuple_half : k ≤ FA / 2 := by
  apply (Nat.le_div_iff_mul_le Nat.two_pos).2
  have h := section96Aligned_twoJ_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_tuple_half_inner : jA ≤ FA / 2 := by
  apply (Nat.le_div_iff_mul_le Nat.two_pos).2
  have h := section96Aligned_twoJ_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_innerFirst_le :
    4 * section96AbsorbBase ^ 4 * (innerDecA * (jA + 1)) + jA + 1 ≤ FA :=
  le_trans (section96GridFieldBound_innerFirst_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_inner_first_absorb :
    4 * section96AbsorbBase ^ 4 * (innerDecA * (jA + 1)) + jA < FA := by
  have h := section96Aligned_innerFirst_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_inner_first : innerDecA * (jA + 1) + jA < FA := by
  have h1 : innerDecA * (jA + 1) ≤ 4 * section96AbsorbBase ^ 4 * (innerDecA * (jA + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos section96AbsorbBase_pos 4))
  have h2 := section96Aligned_innerFirst_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim
  omega

theorem section96Aligned_inner_root1_absorb : (32 * section96AbsorbBase ^ 2 * innerDimA) ^ 8 ≤ FA :=
  le_trans (section96GridFieldBound_innerRoot1_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_inner_root2_absorb :
    innerDimA * innerDecA * (32 * section96AbsorbBase ^ 2 * innerDimA) ^ 4 ≤ FA :=
  le_trans (section96GridFieldBound_innerRoot2_le hAA k jA mA dA innerDimA innerDecA)
    (section96Aligned_fieldBound_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_inner_root1 : (32 * innerDimA) ^ 8 ≤ FA :=
  le_trans (Nat.pow_le_pow_left (section96Aligned_four_mul_le innerDimA) 8)
    (section96Aligned_inner_root1_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_inner_root2 : innerDimA * innerDecA * (32 * innerDimA) ^ 4 ≤ FA :=
  le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (section96Aligned_four_mul_le innerDimA) 4))
    (section96Aligned_inner_root2_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-! #### Analytic facts (from `section96Aligned_D0_le` by monotonicity) -/

theorem section96Aligned_enc_gap : (k + 1) * encA ≤ dA :=
  le_trans (section96GridDecodingDegree_encoding_gap k jA encA DeltaA)
    (section96Aligned_D0_le profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_enc_le_dec : encA ≤ dA :=
  le_trans (Nat.le_mul_of_pos_left _ (by omega))
    (section96Aligned_enc_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_pow_gap :
    (4 * Nat.clog 2 ((k + 1) * encA + 1)) * ((k + 1) * encA) ≤ dA :=
  le_trans (section96GridDecodingDegree_power_gap k jA encA DeltaA)
    (section96Aligned_D0_le profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_poly_product :
    encA * (1 + k + Nat.clog 2 (encA + 2) + DeltaA) ^ 4 ≤ dA :=
  le_trans (section96GridDecodingDegree_poly_product k jA encA DeltaA)
    (section96Aligned_D0_le profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_dec_cond :
    (dA : ℝ) ≥
      (12 : ℝ) * (((k + 1) * encA : ℕ) : ℝ) * PCP.logNatSize ((k + 1) * encA) := by
  have hcast : ((D0A : ℕ) : ℝ) ≤ (dA : ℝ) := by
    exact_mod_cast section96Aligned_D0_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim
  exact le_trans (section96GridDecodingDegree_decoding_condition k jA encA DeltaA) hcast

theorem section96Aligned_idiv : D0A / ((k + 1) * encA) ≤ innerDecA :=
  Nat.div_le_div_right
    (section96Aligned_D0_le profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_ienc : (jA + 1) * innerDimA ≤ innerDecA :=
  le_trans
    (section96GridDecodingDegree_inner_encoding_gap (k := k)
      (d := section96AlignedGridEncDeg α n) jA DeltaA (section96AlignedKdPos α n k))
    (section96Aligned_idiv profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_ipow :
    (4 * Nat.clog 2 ((jA + 1) * innerDimA + 1)) * ((jA + 1) * innerDimA) ≤ innerDecA :=
  le_trans
    (section96GridDecodingDegree_inner_power_gap (k := k)
      (d := section96AlignedGridEncDeg α n) jA DeltaA (section96AlignedKdPos α n k))
    (section96Aligned_idiv profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_idec :
    (innerDecA : ℝ) ≥
      (12 : ℝ) * (((jA + 1) * innerDimA : ℕ) : ℝ) * PCP.logNatSize ((jA + 1) * innerDimA) := by
  have hcast : ((D0A / ((k + 1) * encA) : ℕ) : ℝ) ≤ (innerDecA : ℝ) := by
    exact_mod_cast section96Aligned_idiv profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim
  exact le_trans
    (section96GridDecodingDegree_inner_decoding_condition (k := k)
      (d := section96AlignedGridEncDeg α n) jA DeltaA (section96AlignedKdPos α n k))
    hcast

theorem section96Aligned_hi2 : 2 ≤ (jA + 1) * innerDimA :=
  section96_two_le_jPlusOne_mul_gridInnerDim jA (section96AlignedKdPos α n k)

theorem section96Aligned_hkd2 (one_le_k : 1 ≤ k) : 2 ≤ (k + 1) * encA :=
  section96_two_le_kPlusOne_mul_gridDeg one_le_k (section96AlignedGridEncDeg_pos α n)

theorem section96Aligned_ic0 :
    ((4 * Nat.clog 2 ((jA + 1) * innerDimA + 1) : ℕ) : ℝ) ≤
      (12 : ℝ) * PCP.logNatSize ((jA + 1) * innerDimA) :=
  section96_c0_dimension_bound_of_two_le ((jA + 1) * innerDimA)
    (section96Aligned_hi2 profile α n k DeltaMin)

theorem section96Aligned_c0 (one_le_k : 1 ≤ k) :
    ((4 * Nat.clog 2 ((k + 1) * encA + 1) : ℕ) : ℝ) ≤
      (12 : ℝ) * PCP.logNatSize ((k + 1) * encA) :=
  section96_c0_dimension_bound_of_two_le ((k + 1) * encA)
    (section96Aligned_hkd2 α n k one_le_k)

end AlignedFacts

/-! ### The source profiles, the `δ_min` bounds, and the selected parameters -/

/-- The Reed–Muller source domain profile at the chosen parameters (`|𝔽|`, `m`, `d = m(h-1)`,
`d' = |𝔽|/C`), built with `section96SelectedSource`; its projections hold by `rfl`. -/
def section96AlignedSource (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ReedMullerDomainProfile :=
  section96SelectedSource
    (section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)
    (section96AlignedGridDim α n) (section96AlignedGridEncDeg α n)
    (section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (one_lt_section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96AlignedGridEncDeg_pos α n)
    (section96Aligned_enc_le_dec profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_dec_lt_field profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

section AlignedProfiles

variable (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin pmin : ℕ) (ε : ℝ)
  (budgetScaleFn : ℕ → ℕ → ℕ) (subfieldBudgetOfGridDim : ℕ → ℕ)

local notation "srcA" =>
  section96AlignedSource profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim

@[simp] theorem section96AlignedSource_dimension :
    (srcA).dimension = section96AlignedGridDim α n := rfl

@[simp] theorem section96AlignedSource_encodingDegree :
    (srcA).encodingDegree = section96AlignedGridEncDeg α n := rfl

@[simp] theorem section96AlignedSource_decodingDegree :
    (srcA).decodingDegree =
      section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

@[simp] theorem section96AlignedSource_fieldCard :
    (srcA).fieldCard =
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

end AlignedProfiles

/-- The inner target profile of dimension `4b` (`section96OuterTargetProfile` at the source
`section96AlignedSource`); its projections hold by `rfl`. -/
noncomputable def section96AlignedOuterProfile (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) : ReedMullerDomainProfile :=
  section96OuterTargetProfile
    (section96AlignedSource profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)
    k
    (section96Aligned_enc_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)
    (section96Aligned_pow_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

section AlignedDeltaFacts

variable (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin pmin : ℕ) (ε : ℝ)
  (budgetScaleFn : ℕ → ℕ → ℕ) (subfieldBudgetOfGridDim : ℕ → ℕ)

local notation "srcA" =>
  section96AlignedSource profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "outerA" =>
  section96AlignedOuterProfile profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "pA" => section96AlignedPrime pmin
local notation "DeltaA" => section96DeltaChoice profile DeltaMin
local notation "jA" => k + profile.T (section96DeltaChoice profile DeltaMin)
local notation "innerDimA" => section96AlignedInnerDim α n k
local notation "KA" =>
  section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "FA" =>
  section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "dA" =>
  section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "innerDecA" =>
  section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "cvalA" =>
  max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))

@[simp] theorem section96AlignedOuterProfile_dimension : (outerA).dimension = innerDimA := rfl

@[simp] theorem section96AlignedOuterProfile_encodingDegree :
    (outerA).encodingDegree = innerDimA := rfl

@[simp] theorem section96AlignedOuterProfile_decodingDegree :
    (outerA).decodingDegree = innerDecA := rfl

@[simp] theorem section96AlignedOuterProfile_fieldCard : (outerA).fieldCard = FA := rfl

/-- The outer Reed–Muller left-reader `δ_min` is `< 1` at the chosen parameters. -/
theorem section96Aligned_outerDeltaMin_lt_one : rmLeftReaderDeltaMin srcA KA k < 1 :=
  section96_outerDeltaMin_lt_one srcA KA k
    (le_trans (by norm_num) (section96AlignedGridDim_ge_five α n))
    (section96Aligned_first_nat profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)
    (section96Aligned_root1_K profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)
    (section96Aligned_root2_F profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

theorem section96Aligned_outerDeltaMin_nonneg : 0 ≤ rmLeftReaderDeltaMin srcA KA k := by
  rw [rmLeftReaderDeltaMin]
  exact le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

/-- The outer Reed–Muller left-reader `δ_min` is `< 1/B²`, where `B = section96AbsorbBase`. -/
theorem section96Aligned_outerDeltaMin_absorb :
    rmLeftReaderDeltaMin srcA KA k < (1 : ℝ) / section96AbsorbBase ^ 2 :=
  section96_outerDeltaMin_absorb srcA KA k section96AbsorbBase section96AbsorbBase_pos
    (le_trans (by norm_num) (section96AlignedGridDim_ge_five α n))
    (section96Aligned_first_absorb_nat profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_root1_K_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_root2_F_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-- `1 / T(Δ)^{1-α} < 1/B` for the chosen `Δ`, where `B = section96AbsorbBase`. -/
theorem section96Aligned_tau_absorb :
    (1 : ℝ) / Real.rpow (profile.T DeltaA : ℝ) (1 - profile.alpha) <
      (1 : ℝ) / section96AbsorbBase :=
  section96_tau_absorb_of_DeltaChoice profile DeltaMin
    (by have := (section96DeltaChoice_bounds profile DeltaMin).2.2; omega)

theorem section96Aligned_outerReducedDeltaMin_lt_one :
    rightDegreeReductionDeltaMin profile DeltaA (rmLeftReaderDeltaMin srcA KA k) < 1 :=
  section96_rightDegreeReductionDeltaMin_lt_one profile
    (section96DeltaChoice_bounds profile DeltaMin).2.2
    (section96Aligned_outerDeltaMin_nonneg profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_outerDeltaMin_lt_one profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-- The inner Reed–Muller point-reader `δ_min` is `< 1` at the inner profile of dimension `4b`. -/
theorem section96Aligned_innerDeltaMin_lt_one : rmLeftPointReaderDeltaMin outerA jA < 1 :=
  section96_innerDeltaMin_lt_one outerA jA innerDimA innerDecA rfl rfl
    (one_le_section96AlignedInnerDim α n k)
    (section96Aligned_inner_first profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_inner_root1 profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_inner_root2 profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

theorem section96Aligned_innerPointDeltaMin_nonneg :
    0 ≤ rmLeftPointReaderDeltaMin outerA jA := by
  rw [rmLeftPointReaderDeltaMin]
  exact le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

theorem section96Aligned_innerReducedDeltaMin_lt_one :
    rightDegreeReductionDeltaMin profile DeltaA (rmLeftPointReaderDeltaMin outerA jA) < 1 :=
  section96_rightDegreeReductionDeltaMin_lt_one profile
    (section96DeltaChoice_bounds profile DeltaMin).2.2
    (section96Aligned_innerPointDeltaMin_nonneg profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_innerDeltaMin_lt_one profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-- The inner Reed–Muller left-reader `δ_min` (whole-field reader at the inner profile) is
`< 1/B²`, where `B = section96AbsorbBase`. -/
theorem section96Aligned_innerDeltaMin_absorb :
    rmLeftReaderDeltaMin outerA (outerA).fieldCard jA < (1 : ℝ) / section96AbsorbBase ^ 2 :=
  section96_outerDeltaMin_absorb outerA (outerA).fieldCard jA section96AbsorbBase
    section96AbsorbBase_pos (one_le_section96AlignedInnerDim α n k)
    (le_of_lt (section96Aligned_inner_first_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim))
    (section96Aligned_inner_root1_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (section96Aligned_inner_root2_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-- The §9.4 smallness of the inner code distance, `(d'/|𝔽| + 1/p)·131072 < 1`, for
`262145 ≤ pmin`. -/
theorem section96Aligned_innerCode_small (hpmin_innerCode : 262145 ≤ pmin) :
    ((dA : ℝ) / (FA : ℝ) + 1 / (pA : ℝ)) * 131072 < 1 :=
  section96_innerCode_small_of_small_floor dA FA pA
    (one_lt_section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (le_trans hpmin_innerCode (section96AlignedPrime_ge pmin))
    (section96Aligned_distance_absorb profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)

/-- The §9.4 smallness `< 1/4` of the inner `δ_min` at the chosen parameters, from the floors on
`pmin` and `Δmin`. -/
theorem section96Aligned_innerDeltaMin_small (hpmin_pos : 1 ≤ pmin)
    (hDeltaMin_pos : 1 ≤ DeltaMin)
    (hpmin_innerDelta : cvalA * Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
    (hDeltaMin_innerDelta : cvalA * Real.rpow (1 / (DeltaMin : ℝ)) (1 - profile.alpha) < 1 / 4) :
    cvalA *
      max (Real.rpow (1 / (pA : ℝ)) (1 / 12))
        (Real.rpow (1 / (DeltaA : ℝ)) (1 - profile.alpha)) < 1 / 4 :=
  section96_innerDeltaMin_small_of_floors cvalA
    (le_trans (Real.sqrt_nonneg 2) (le_max_left _ _))
    profile.alpha profile.alpha_lt_one pmin pA DeltaMin DeltaA
    hpmin_pos (section96AlignedPrime_ge pmin) hDeltaMin_pos
    (section96DeltaChoice_bounds profile DeltaMin).1
    hpmin_innerDelta hDeltaMin_innerDelta

end AlignedDeltaFacts

/-- The `Section96SelectedParameters` record at the chosen parameters. Its data fields are the
definitions above (so projections hold by `rfl`) and each condition is one of the lemmas above.
The numeric hypotheses are `1 ≤ k` and the floors on `pmin` and `Δmin`. -/
noncomputable def section96AlignedSelected (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k N DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ)
    (one_le_k : 1 ≤ k) (hDeltaMin_pos : 1 ≤ DeltaMin) (hpmin_innerCode : 262145 ≤ pmin)
    (hpmin_innerDelta :
      (max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
    (hDeltaMin_innerDelta :
      (max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (DeltaMin : ℝ)) (1 - profile.alpha) < 1 / 4) :
    Section96SelectedParameters 12 profile :=
  { fieldPrime := section96AlignedPrime pmin
    fieldDegree :=
      section96AlignedFieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    subfieldDegree :=
      section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    subfieldDegree_dvd :=
      section96AlignedSubfieldDegree_dvd profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    subfieldDegree_pos :=
      section96AlignedSubfieldDegree_pos profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    fieldPrime_prime := section96AlignedPrime_prime pmin
    degree_ne_zero :=
      ne_of_gt (section96AlignedFieldDegree_pos profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim)
    source :=
      section96AlignedSource profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    fieldCard_eq := rfl
    tupleArity := k
    tupleCount := N
    Delta := section96DeltaChoice profile DeltaMin
    dimension_gt_four := lt_of_lt_of_le (by norm_num) (section96AlignedGridDim_ge_five α n)
    one_le_tupleArity := one_le_k
    Delta_pos := (section96DeltaChoice_bounds profile DeltaMin).2.1
    tupleArity_le_half_fieldCard :=
      section96Aligned_tuple_half profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    innerTupleArity_le_half_fieldCard :=
      section96Aligned_tuple_half_inner profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    decoding_condition :=
      section96Aligned_dec_cond profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    encodingDegree_gap :=
      section96Aligned_enc_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    powerReduction_gap :=
      section96Aligned_pow_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    c0_dimension_bound := section96Aligned_c0 α n k one_le_k
    outerDeltaMin_lt_one :=
      section96Aligned_outerDeltaMin_lt_one profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    outerReducedDeltaMin_lt_one :=
      section96Aligned_outerReducedDeltaMin_lt_one profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    outerDeltaMin_absorb :=
      section96Aligned_outerDeltaMin_absorb profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    outerReducedTau_absorb := section96Aligned_tau_absorb profile DeltaMin
    innerDecoding_condition :=
      section96Aligned_idec profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    innerEncodingDegree_gap :=
      section96Aligned_ienc profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    innerPowerReduction_gap :=
      section96Aligned_ipow profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
    innerC0_dimension_bound :=
      section96Aligned_ic0 profile α n k DeltaMin
    innerDeltaMin_lt_one :=
      section96Aligned_innerDeltaMin_lt_one profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    innerReducedDeltaMin_lt_one :=
      section96Aligned_innerReducedDeltaMin_lt_one profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    innerDeltaMin_absorb :=
      section96Aligned_innerDeltaMin_absorb profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    outerDistance_absorb :=
      section96Aligned_distance_absorb profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    innerCode_small :=
      section96Aligned_innerCode_small profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim hpmin_innerCode
    innerDeltaMin_small :=
      section96Aligned_innerDeltaMin_small profile DeltaMin pmin (by omega) hDeltaMin_pos
        hpmin_innerDelta hDeltaMin_innerDelta }

/-- The `Section96SelectedParametersFor` structure built from `section96AlignedSelected`; its
`tupleArity` and `tupleCount` equations hold by `rfl`. -/
noncomputable def section96AlignedSelectedFor (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k N DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ)
    (one_le_k : 1 ≤ k) (hDeltaMin_pos : 1 ≤ DeltaMin) (hpmin_innerCode : 262145 ≤ pmin)
    (hpmin_innerDelta :
      (max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
    (hDeltaMin_innerDelta :
      (max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (DeltaMin : ℝ)) (1 - profile.alpha) < 1 / 4) :
    Section96SelectedParametersFor profile α n k N ε :=
  { selected :=
      section96AlignedSelected profile α n k N DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim one_le_k hDeltaMin_pos hpmin_innerCode hpmin_innerDelta
        hDeltaMin_innerDelta
    tupleArity_eq := rfl
    tupleCount_eq := rfl }

/-! ### The conditions of `Section96SelectedGridParametersFor`

The field-regularity floors of Theorem 21 of the Moshkovitz–Raz low-degree test, the subfield
floor of hMD, the grid capacity and asymptotic facts (under the parameter-range hypotheses
`hrange` and the bounds on `α`), and the bounds used for the size estimates. -/

section AlignedGridFacts

variable (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin pmin : ℕ) (ε : ℝ)
  (budgetScaleFn : ℕ → ℕ → ℕ) (subfieldBudgetOfGridDim : ℕ → ℕ)

local notation "mA" => section96AlignedGridDim α n
local notation "hAA" => section96AlignedGridAlpha α n
local notation "encA" => section96AlignedGridEncDeg α n
local notation "innerDimA" => section96AlignedInnerDim α n k
local notation "DeltaA" => section96DeltaChoice profile DeltaMin
local notation "jA" => k + profile.T (section96DeltaChoice profile DeltaMin)
local notation "pA" => section96AlignedPrime pmin
local notation "KA" =>
  section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "FA" =>
  section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "dA" =>
  section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "innerDecA" =>
  section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim
local notation "ℓA" => Real.logb 2 (n : ℝ)

/-- Grid capacity `n ≤ h^m`, for `0 < α < 1` and `2 ≤ n`. -/
theorem section96Aligned_gridCapacity (hα_pos : 0 < α) (hα_lt_one : α < 1) (two_le_n : 2 ≤ n) :
    n ≤ hAA ^ mA := by
  rw [section96AlignedGridAlpha_eq_of_two_le hα_pos two_le_n]
  exact paperGrid_capacity n α hα_pos hα_lt_one two_le_n

/-- The outer field-regularity floor `2^20·m·d' ≤ |𝔽|` of Theorem 21 of the Moshkovitz–Raz
low-degree test. -/
theorem section96Aligned_FregFloor : 1048576 * mA * dA ≤ FA :=
  calc 1048576 * mA * dA = mA * dA * 1048576 := by ring
    _ ≤ mA * dA * (32 * section96AbsorbBase ^ 2 * mA) ^ 4 :=
        Nat.mul_le_mul (le_refl _)
          (section96_1048576_le_absorb_pow mA
            (by have := section96AlignedGridDim_ge_five α n; omega))
    _ ≤ FA := section96Aligned_root2_F_absorb profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim

/-- The inner field-regularity floor `2^20·(4b)·innerDec ≤ |𝔽|`. -/
theorem section96Aligned_FregInnerFloor : 1048576 * innerDimA * innerDecA ≤ FA :=
  calc 1048576 * innerDimA * innerDecA = innerDimA * innerDecA * 1048576 := by ring
    _ ≤ innerDimA * innerDecA * (32 * section96AbsorbBase ^ 2 * innerDimA) ^ 4 :=
        Nat.mul_le_mul (le_refl _)
          (section96_1048576_le_absorb_pow innerDimA (one_le_section96AlignedInnerDim α n k))
    _ ≤ FA := section96Aligned_inner_root2_absorb profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim

/-- The subfield floor of hMD, `p²·⌈(1/ε)^1574⌉ ≤ |𝕂|`: the subfield floor contains
`(2·max 1 pmin)²·⌈(1/ε)^1574⌉`, and `p ≤ 2·max 1 pmin` by Bertrand's postulate. -/
theorem section96Aligned_HMDSubfieldFloor :
    pA ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) ≤ KA := by
  have hstep : pA ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) ≤
      (2 * max 1 pmin) ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (section96AlignedPrime_le pmin) 2) (le_refl _)
  exact le_of_lt (lt_of_le_of_lt
    (le_trans hstep (le_max_of_le_right (le_max_left _ _)))
    (section96AlignedSubfieldFloor_lt profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim))

/-- The requested subfield budget `subfieldBudgetOfGridDim m` is at most `|𝕂|`. -/
theorem section96Aligned_subfieldBudget_le : subfieldBudgetOfGridDim mA ≤ KA :=
  le_of_lt (lt_of_le_of_lt
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    (section96AlignedSubfieldFloor_lt profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim))

/-- `1 ≤ logb 2 n` for `2 ≤ n`. -/
theorem section96Aligned_one_le_logb {n : ℕ} (two_le_n : 2 ≤ n) : (1 : ℝ) ≤ Real.logb 2 n :=
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 n :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast two_le_n)

/-- `m ≤ ℓ^{1-α} + 6`, for `α < 1` and `2 ≤ n`. -/
theorem section96AlignedGridDim_le_real (hα_lt_one : α < 1) (two_le_n : 2 ≤ n) :
    (mA : ℝ) ≤ Real.rpow ℓA (1 - α) + 6 := by
  have hℓ1 : (1 : ℝ) ≤ ℓA := section96Aligned_one_le_logb two_le_n
  show ((max 5 ⌈Real.rpow ℓA (1 - α)⌉₊ : ℕ) : ℝ) ≤ Real.rpow ℓA (1 - α) + 6
  have hceil_le : (⌈Real.rpow ℓA (1 - α)⌉₊ : ℝ) ≤ Real.rpow ℓA (1 - α) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt (Real.rpow_pos_of_pos
      (lt_of_lt_of_le one_pos hℓ1) (1 - α))))
  have h1α_ge_one : (1 : ℝ) ≤ Real.rpow ℓA (1 - α) :=
    Real.one_le_rpow hℓ1 (by linarith)
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · show ((5 : ℕ) : ℝ) ≤ Real.rpow ℓA (1 - α) + 6
    have : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [this]; linarith
  · linarith

/-- `logb 2 h = ⌈ℓ^α⌉₊`, for `0 < α` and `2 ≤ n`. -/
theorem section96AlignedGridAlpha_logb_eq (hα_pos : 0 < α) (two_le_n : 2 ≤ n) :
    Real.logb 2 (hAA : ℝ) = (⌈Real.rpow ℓA α⌉₊ : ℝ) := by
  rw [section96AlignedGridAlpha_eq_of_two_le hα_pos two_le_n]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- `logb 2 h ≤ ℓ^α + 1`, for `0 < α` and `2 ≤ n`. -/
theorem section96AlignedGridAlpha_logb_le (hα_pos : 0 < α) (two_le_n : 2 ≤ n) :
    Real.logb 2 (hAA : ℝ) ≤ Real.rpow ℓA α + 1 := by
  rw [section96AlignedGridAlpha_logb_eq α n hα_pos two_le_n]
  have hℓ1 : (1 : ℝ) ≤ ℓA := section96Aligned_one_le_logb two_le_n
  exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt (Real.rpow_pos_of_pos
    (lt_of_lt_of_le one_pos hℓ1) α)))

/-- `m·logb 2 h ≤ logb 2 n + o(log n)`: the grid of size `h^m` is not much larger than `n`. -/
theorem section96Aligned_grid_log_near_tight (hα_pos : 0 < α) (hα_lt_one : α < 1)
    (two_le_n : 2 ≤ n) :
    (mA : ℝ) * Real.logb 2 (hAA : ℝ) ≤
      Real.logb 2 (n : ℝ) +
        (Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) +
          6 * Real.rpow (Real.logb 2 (n : ℝ)) α + 6) := by
  have hℓ1 : (1 : ℝ) ≤ ℓA := section96Aligned_one_le_logb two_le_n
  have ha_le : (⌈Real.rpow ℓA α⌉₊ : ℝ) ≤ Real.rpow ℓA α + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt (Real.rpow_pos_of_pos
      (lt_of_lt_of_le one_pos hℓ1) α)))
  rw [section96AlignedGridAlpha_logb_eq α n hα_pos two_le_n]
  exact grid_log_near_tight_algebra hℓ1 ha_le (Nat.cast_nonneg _)
    (section96AlignedGridDim_le_real α n hα_lt_one two_le_n)

/-- `k ≤ ⌈ℓ^α⌉₊`, from the arity bound in the core parameter range. -/
theorem section96Aligned_k_le_ceil (hrange : section96CoreParameterRange α n k ε) :
    k ≤ ⌈Real.rpow ℓA α⌉₊ := by
  have two_le_n : 2 ≤ n := hrange.1
  have hlogInput_eq : PCP.logInputSize n = ℓA := by
    show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 n
    rw [show Nat.max n 2 = n from max_eq_left two_le_n]
    rfl
  have hk_le : (k : ℝ) ≤ Real.rpow ℓA α := by
    have h := hrange.2.2.1
    rw [section96TupleScale, hlogInput_eq] at h
    exact h
  have : (k : ℝ) ≤ (⌈Real.rpow ℓA α⌉₊ : ℝ) := le_trans hk_le (Nat.le_ceil _)
  exact_mod_cast this

/-- `2^⌈ℓ^α⌉₊ ≤ d + 1`, for `0 < α` and `2 ≤ n`. -/
theorem section96Aligned_two_pow_le_encDeg (hα_pos : 0 < α) (two_le_n : 2 ≤ n) :
    2 ^ ⌈Real.rpow ℓA α⌉₊ ≤ encA + 1 := by
  have h1 : hAA - 1 ≤ encA :=
    Nat.le_mul_of_pos_left _ (by have := section96AlignedGridDim_ge_five α n; omega)
  have h2 : 2 ≤ hAA := two_le_section96AlignedGridAlpha α n
  have h3 : hAA ≤ encA + 1 := by omega
  rw [section96AlignedGridAlpha_eq_of_two_le hα_pos two_le_n] at h3
  exact h3

/-- The §9.4 Hadamard-arity bound `T(Δ)⁴·k + 5 ≤ ((j+1)·4b + 1)⁴`. -/
theorem section96Aligned_hadArity_budget (hα_pos : 0 < α)
    (hrange : section96CoreParameterRange α n k ε) :
    profile.T DeltaA ^ (4 : ℕ) * k + 5 ≤
      ((jA + 1) * section96GridInnerDim k encA + 1) ^ (4 : ℕ) :=
  section96_hadArity_pow_budget hrange.2.1
    (le_of_lt (section96DeltaChoice_bounds profile DeltaMin).2.2)
    (section96GridInnerDim_ge_four (section96AlignedKdPos α n k))
    (section96GridInnerDim_ge_arity hrange.2.1
      (section96Aligned_k_le_ceil α n k ε hrange)
      (section96Aligned_two_pow_le_encDeg α n hα_pos hrange.1))

/-- The §9.5 bound `log(k·d) ≤ m^{9/10}`, for `0 < α ≤ 1/4` in the core parameter range. -/
theorem section96Aligned_subpower_bound (hα_pos : 0 < α) (hα_quarter : α ≤ (1 : ℝ) / 4)
    (hrange : section96CoreParameterRange α n k ε) :
    PCP.logNatSize (Nat.max 2 (k * encA)) ≤
      Real.rpow ((Nat.max 2 mA : ℕ) : ℝ) (9 / 10) := by
  have two_le_n : 2 ≤ n := hrange.1
  have hℓ1 : (1 : ℝ) ≤ ℓA := section96Aligned_one_le_logb two_le_n
  have hlogInput_eq : PCP.logInputSize n = ℓA := by
    show Real.log ((Nat.max n 2 : ℕ) : ℝ) / Real.log 2 = Real.logb 2 n
    rw [show Nat.max n 2 = n from max_eq_left two_le_n]
    rfl
  have hk_le : (k : ℝ) ≤ Real.rpow ℓA α := by
    have h := hrange.2.2.1
    rw [section96TupleScale, hlogInput_eq] at h
    exact h
  have hℓm : Real.rpow ℓA (1 - α) ≤ (mA : ℝ) := by
    show Real.rpow ℓA (1 - α) ≤ ((max 5 ⌈Real.rpow ℓA (1 - α)⌉₊ : ℕ) : ℝ)
    calc Real.rpow ℓA (1 - α) ≤ (⌈Real.rpow ℓA (1 - α)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((max 5 ⌈Real.rpow ℓA (1 - α)⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have ha1 : 1 ≤ ⌈Real.rpow ℓA α⌉₊ := by
    have hra1 : (1 : ℝ) ≤ Real.rpow ℓA α := Real.one_le_rpow hℓ1 (le_of_lt hα_pos)
    have : (1 : ℝ) ≤ (⌈Real.rpow ℓA α⌉₊ : ℝ) := le_trans hra1 (Nat.le_ceil _)
    exact_mod_cast this
  have ha_le : (⌈Real.rpow ℓA α⌉₊ : ℝ) ≤ Real.rpow ℓA α + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt (Real.rpow_pos_of_pos
      (lt_of_lt_of_le one_pos hℓ1) α)))
  have hd_eq : encA = mA * (2 ^ ⌈Real.rpow ℓA α⌉₊ - 1) := by
    show mA * (hAA - 1) = mA * (2 ^ ⌈Real.rpow ℓA α⌉₊ - 1)
    rw [section96AlignedGridAlpha_eq_of_two_le hα_pos two_le_n]
  have hrhs : Real.rpow ((Nat.max 2 mA : ℕ) : ℝ) (9 / 10) =
      Real.rpow ((mA : ℕ) : ℝ) (9 / 10) := by
    rw [show Nat.max 2 mA = mA from
      max_eq_right (le_trans (by norm_num) (section96AlignedGridDim_ge_five α n))]
  rw [hrhs]
  exact gridSubpowerWitness_bound (k := k) (m := mA) (a := ⌈Real.rpow ℓA α⌉₊)
    (encDeg := encA) hℓ1 hα_pos hα_quarter hrange.2.1 hk_le
    (section96AlignedGridDim_ge_five α n) hℓm ha1 ha_le hd_eq

end AlignedGridFacts

/-- The aligned grid selection: a `Section96SelectedGridParametersFor` whose data fields are the
definitions above (`gridDim`, `gridAlpha`, `subfieldBound := subfieldFloor`,
`fieldBound := fieldTarget`, `deltaFieldDegreeBudget := 0`) and whose conditions, including
`hHMDSubfieldFloor`, are the lemmas above. -/
noncomputable def section96AlignedGridSelection (profile : RightDegreeReductionProfile)
    (α : ℝ) (hα_pos : 0 < α) (hα_quarter : α ≤ (1 : ℝ) / 4)
    (n k N : ℕ) (ε : ℝ)
    (hrange : section96CoreParameterRange α n k ε)
    (pmin DeltaMin : ℕ) (subfieldBudgetOfGridDim : ℕ → ℕ)
    (budgetScaleFn : ℕ → ℕ → ℕ)
    (hpmin_innerCode : 262145 ≤ pmin)
    (hDeltaMin_pos : 1 ≤ DeltaMin)
    (hpmin_innerDelta :
      (max (Real.sqrt 2)
          (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
    (hDeltaMin_innerDelta :
      (max (Real.sqrt 2)
          (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (DeltaMin : ℝ)) (1 - profile.alpha) < 1 / 4) :
    Section96SelectedGridParametersFor profile α n k N ε :=
  { toSel :=
      section96AlignedSelectedFor profile α n k N DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim hrange.2.1 hDeltaMin_pos hpmin_innerCode hpmin_innerDelta
        hDeltaMin_innerDelta
    gridDim := section96AlignedGridDim α n
    gridAlpha := section96AlignedGridAlpha α n
    dimension_eq := rfl
    encodingDegree_eq := rfl
    gridAlpha_le_fieldCard :=
      section96Aligned_gridAlpha_le profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    hFregFloor :=
      section96Aligned_FregFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    hFregInnerFloor :=
      section96Aligned_FregInnerFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    hHMDSubfieldFloor :=
      section96Aligned_HMDSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    gridCapacity := section96Aligned_gridCapacity α n hα_pos (by linarith) hrange.1
    two_le_gridAlpha := two_le_section96AlignedGridAlpha α n
    decoding_condition_poly :=
      section96Aligned_poly_product profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    subpower_exponent := 9 / 10
    subpower_exponent_pos := by norm_num
    subpower_exponent_lt_one := by norm_num
    subpower_bound :=
      section96Aligned_subpower_bound α n k ε hα_pos hα_quarter hrange
    hadArity_pow_budget :=
      section96Aligned_hadArity_budget profile α n k DeltaMin ε hα_pos hrange
    subfieldBound :=
      section96AlignedSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    fieldBound := section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn
    deltaFieldDegreeBudget := 0
    subfieldCard_le :=
      section96AlignedSubfieldCard_le profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    fieldCard_le :=
      section96AlignedFieldCard_le profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim
    grid_log_near_tight :=
      section96Aligned_grid_log_near_tight α n hα_pos (by linarith) hrange.1 }

/-! ### Facts about the aligned grid selection

The projections of `section96AlignedGridSelection` reduce by `rfl` to the definitions above, so
each fact is a one-line consequence of the corresponding lemma. -/

section AlignedPayoffs

variable (profile : RightDegreeReductionProfile) {α : ℝ} (hα_pos : 0 < α)
  (hα_quarter : α ≤ (1 : ℝ) / 4) (n k N : ℕ) (ε : ℝ)
  (hrange : section96CoreParameterRange α n k ε) (pmin DeltaMin : ℕ)
  (subfieldBudgetOfGridDim : ℕ → ℕ) (budgetScaleFn : ℕ → ℕ → ℕ)
  (hpmin_innerCode : 262145 ≤ pmin) (hDeltaMin_pos : 1 ≤ DeltaMin)
  (hpmin_innerDelta :
    (max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
      Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
  (hDeltaMin_innerDelta :
    (max (Real.sqrt 2) (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
      Real.rpow (1 / (DeltaMin : ℝ)) (1 - profile.alpha) < 1 / 4)

local notation "selA" =>
  section96AlignedGridSelection profile α hα_pos hα_quarter n k N ε hrange pmin DeltaMin
    subfieldBudgetOfGridDim budgetScaleFn hpmin_innerCode hDeltaMin_pos hpmin_innerDelta
    hDeltaMin_innerDelta

@[simp] theorem section96AlignedGridSelection_gridDim :
    (selA).gridDim = section96AlignedGridDim α n := rfl

@[simp] theorem section96AlignedGridSelection_gridAlpha :
    (selA).gridAlpha = section96AlignedGridAlpha α n := rfl

@[simp] theorem section96AlignedGridSelection_fieldPrime :
    (selA).toSel.selected.fieldPrime = section96AlignedPrime pmin := rfl

@[simp] theorem section96AlignedGridSelection_Delta :
    (selA).toSel.selected.Delta = section96DeltaChoice profile DeltaMin := rfl

@[simp] theorem section96AlignedGridSelection_subfieldDegree :
    (selA).toSel.selected.subfieldDegree =
      section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

@[simp] theorem section96AlignedGridSelection_source :
    (selA).toSel.selected.source =
      section96AlignedSource profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

@[simp] theorem section96AlignedGridSelection_fieldBound :
    (selA).fieldBound = section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn := rfl

@[simp] theorem section96AlignedGridSelection_subfieldBound :
    (selA).subfieldBound =
      section96AlignedSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

/-- The prime floor. -/
theorem section96AlignedGridSelection_pmin_le : pmin ≤ (selA).toSel.selected.fieldPrime :=
  section96AlignedPrime_ge pmin

/-- The prime is at most `2·max 1 pmin` (Bertrand's postulate). -/
theorem section96AlignedGridSelection_prime_le :
    (selA).toSel.selected.fieldPrime ≤ 2 * max 1 pmin :=
  section96AlignedPrime_le pmin

/-- The Δ floor. -/
theorem section96AlignedGridSelection_DeltaMin_le : DeltaMin ≤ (selA).toSel.selected.Delta :=
  (section96DeltaChoice_bounds profile DeltaMin).1

/-- The requested subfield budget is at most `|𝕂|`. -/
theorem section96AlignedGridSelection_subfieldBudget_le :
    subfieldBudgetOfGridDim (selA).gridDim ≤
      (selA).toSel.selected.fieldPrime ^ (selA).toSel.selected.subfieldDegree :=
  section96Aligned_subfieldBudget_le profile α n k DeltaMin pmin ε budgetScaleFn
    subfieldBudgetOfGridDim

/-- The condition hMD `|𝔽|² < 8·|𝕂|·d'²`. -/
theorem section96AlignedGridSelection_hMD :
    (selA).toSel.selected.source.fieldCard ^ 2 <
      8 * (selA).toSel.selected.fieldPrime ^ (selA).toSel.selected.subfieldDegree *
        (selA).toSel.selected.source.decodingDegree ^ 2 :=
  section96Aligned_hMD profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim

@[simp] theorem section96AlignedGridSelection_deltaFieldDegreeBudget :
    (selA).deltaFieldDegreeBudget = 0 := rfl

@[simp] theorem section96AlignedGridSelection_source_decodingDegree :
    (selA).toSel.selected.source.decodingDegree =
      section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

@[simp] theorem section96AlignedGridSelection_source_encodingDegree :
    (selA).toSel.selected.source.encodingDegree = section96AlignedGridEncDeg α n := rfl

@[simp] theorem section96AlignedGridSelection_source_dimension :
    (selA).toSel.selected.source.dimension = section96AlignedGridDim α n := rfl

@[simp] theorem section96AlignedGridSelection_source_fieldCard :
    (selA).toSel.selected.source.fieldCard =
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

/-- The inner decoding degree of the selection equals `section96AlignedInnerDec`. Rewrite with this
before the projection lemmas, so that the composite pattern still matches. -/
theorem section96AlignedGridSelection_innerDec_eq :
    (selA).toSel.selected.source.decodingDegree /
        ((k + 1) * (selA).toSel.selected.source.encodingDegree) =
      section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := rfl

/-- The grid decoding-degree floor is at most the decoding degree of the selection (the two need
not be equal). -/
theorem section96AlignedGridSelection_D0_le :
    section96GridDecodingDegree k
        (k + profile.T (selA).toSel.selected.Delta)
        ((selA).gridDim * ((selA).gridAlpha - 1)) (selA).toSel.selected.Delta ≤
      (selA).toSel.selected.source.decodingDegree :=
  section96Aligned_D0_le profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim

/-- `m ≤ ℓ^{1-α} + 6` for the grid dimension of the selection. -/
theorem section96AlignedGridSelection_gridDim_le_real :
    ((selA).gridDim : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) (1 - α) + 6 :=
  section96AlignedGridDim_le_real α n (lt_of_le_of_lt hα_quarter (by norm_num)) hrange.1

/-- `logb 2 h ≤ ℓ^α + 1` for the grid alphabet of the selection. -/
theorem section96AlignedGridSelection_gridAlpha_logb_le :
    Real.logb 2 ((selA).gridAlpha : ℝ) ≤ Real.rpow (Real.logb 2 (n : ℝ)) α + 1 :=
  section96AlignedGridAlpha_logb_le α n hα_pos hrange.1

end AlignedPayoffs

/-! ### Coverage of the Theorem 14 field budget -/

/-- `1 ≤ d'` (the aligned decoding degree is positive). -/
theorem one_le_section96AlignedDecodingDegree (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    1 ≤ section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim :=
  le_trans (section96AlignedKdPos α n k)
    (section96Aligned_enc_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

/-- `1 ≤ innerDec` (the aligned inner decoding degree is positive). -/
theorem one_le_section96AlignedInnerDec (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    1 ≤ section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim :=
  (Nat.one_le_div_iff (section96AlignedKdPos α n k)).mpr
    (section96Aligned_enc_gap profile α n k DeltaMin pmin ε budgetScaleFn subfieldBudgetOfGridDim)

/-- `C·d' ≤ |𝔽|`, since `d' = |𝔽|/C`. -/
theorem section96Aligned_C_mul_dec_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedC profile α n k DeltaMin budgetScaleFn *
        section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ≤
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

/-- `C·(D0+1) ≤ |𝔽|`. -/
theorem section96Aligned_C_D0_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedC profile α n k DeltaMin budgetScaleFn *
        (section96AlignedD0 profile α n k DeltaMin + 1) ≤
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
  le_of_lt (lt_of_le_of_lt (le_max_right _ _)
    (section96AlignedFieldTarget_lt profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim))

/-- Any field budget with `fieldBudget ≤ max budgetCap (budgetScaleFn Δ m · d')` (the form given by
`fieldBudgetT14_fold_template`) and `budgetCap ≤ C·(D0+1)` is at most `|𝔽|`. For Theorem 14 the
bound on the budget is `theorem14FieldBudgetT14_le`. -/
theorem section96Aligned_requestedFieldBudget_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) {fieldBudget budgetCap : ℕ}
    (hfold : fieldBudget ≤
      max budgetCap
        (budgetScaleFn (section96DeltaChoice profile DeltaMin) (section96AlignedGridDim α n) *
          section96AlignedDecodingDegree profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim))
    (hcap : budgetCap ≤
      section96AlignedC profile α n k DeltaMin budgetScaleFn *
        (section96AlignedD0 profile α n k DeltaMin + 1)) :
    fieldBudget ≤
      section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim :=
  section96FieldBudget_aligned_cover hfold (le_max_right _ _)
    (section96Aligned_C_mul_dec_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim)
    (le_trans hcap
      (section96Aligned_C_D0_le profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim))

/-- Existence of the aligned grid selection, with the prime and `Δ` floors and hMD. The witness
is `section96AlignedGridSelection`, and the conjuncts are the lemmas above. -/
theorem section96SelectParametersForGridAligned_nonempty
    (profile : RightDegreeReductionProfile)
    (α : ℝ) (hα_pos : 0 < α) (hα_quarter : α ≤ (1 : ℝ) / 4)
    (n k N : ℕ) (ε : ℝ)
    (hrange : section96CoreParameterRange α n k ε)
    (pmin DeltaMin : ℕ) (subfieldBudgetOfGridDim : ℕ → ℕ)
    (budgetScaleFn : ℕ → ℕ → ℕ)
    (hpmin_innerCode : 262145 ≤ pmin)
    (hDeltaMin_pos : 1 ≤ DeltaMin)
    (hpmin_innerDelta :
      (max (Real.sqrt 2)
          (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (pmin : ℝ)) (1 / 12) < 1 / 4)
    (hDeltaMin_innerDelta :
      (max (Real.sqrt 2)
          (Real.rpow (1 / profile.T_theta_linear.choose) (1 - profile.alpha))) *
        Real.rpow (1 / (DeltaMin : ℝ)) (1 - profile.alpha) < 1 / 4) :
    Nonempty {selGrid : Section96SelectedGridParametersFor profile α n k N ε //
      pmin ≤ selGrid.toSel.selected.fieldPrime ∧
        DeltaMin ≤ selGrid.toSel.selected.Delta ∧
        selGrid.toSel.selected.source.fieldCard ^ 2 <
          8 * selGrid.toSel.selected.fieldPrime ^ selGrid.toSel.selected.subfieldDegree *
            selGrid.toSel.selected.source.decodingDegree ^ 2} :=
  ⟨⟨section96AlignedGridSelection profile α hα_pos hα_quarter n k N ε hrange pmin DeltaMin
      subfieldBudgetOfGridDim budgetScaleFn hpmin_innerCode hDeltaMin_pos hpmin_innerDelta
      hDeltaMin_innerDelta,
    section96AlignedGridSelection_pmin_le profile hα_pos hα_quarter n k N ε hrange pmin DeltaMin
      subfieldBudgetOfGridDim budgetScaleFn hpmin_innerCode hDeltaMin_pos hpmin_innerDelta
      hDeltaMin_innerDelta,
    section96AlignedGridSelection_DeltaMin_le profile hα_pos hα_quarter n k N ε hrange pmin
      DeltaMin subfieldBudgetOfGridDim budgetScaleFn hpmin_innerCode hDeltaMin_pos
      hpmin_innerDelta hDeltaMin_innerDelta,
    section96AlignedGridSelection_hMD profile hα_pos hα_quarter n k N ε hrange pmin DeltaMin
      subfieldBudgetOfGridDim budgetScaleFn hpmin_innerCode hDeltaMin_pos hpmin_innerDelta
      hDeltaMin_innerDelta⟩⟩

/-! ### Defining equations

The definitions of the selector are made irreducible at the end of the file. These equations,
proved by `rfl` before that point, expose their `max` shapes for the logarithmic bounds used in the
size estimates (proved with the lemmas of `PCP.MRTwoQuery.Section9.GridAsymptotics`). -/

theorem section96AlignedGridEncDeg_eq (α : ℝ) (n : ℕ) :
    section96AlignedGridEncDeg α n =
      section96AlignedGridDim α n * (section96AlignedGridAlpha α n - 1) := rfl

theorem section96AlignedInnerDim_eq (α : ℝ) (n k : ℕ) :
    section96AlignedInnerDim α n k =
      section96GridInnerDim k (section96AlignedGridEncDeg α n) := rfl

theorem section96AlignedInnerDim_eq_grid (α : ℝ) (n k : ℕ) :
    section96AlignedInnerDim α n k =
      section96GridInnerDim k
        (section96AlignedGridDim α n * (section96AlignedGridAlpha α n - 1)) := rfl

theorem section96AlignedD0_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    section96AlignedD0 profile α n k DeltaMin =
      section96GridDecodingDegree k (k + profile.T (section96DeltaChoice profile DeltaMin))
        (section96AlignedGridEncDeg α n) (section96DeltaChoice profile DeltaMin) := rfl

theorem section96AlignedD0_eq_grid (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    section96AlignedD0 profile α n k DeltaMin =
      section96GridDecodingDegree k (k + profile.T (section96DeltaChoice profile DeltaMin))
        (section96AlignedGridDim α n * (section96AlignedGridAlpha α n - 1))
        (section96DeltaChoice profile DeltaMin) := rfl

theorem section96AlignedC_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) :
    section96AlignedC profile α n k DeltaMin budgetScaleFn =
      max (section96FieldScale k (k + profile.T (section96DeltaChoice profile DeltaMin))
            (section96AlignedGridDim α n) (section96AlignedInnerDim α n k))
        (budgetScaleFn (section96DeltaChoice profile DeltaMin)
          (section96AlignedGridDim α n)) := rfl

theorem section96AlignedBindep_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    section96AlignedBindep profile α n k DeltaMin =
      max (section96AlignedGridAlpha α n)
        (max (2 * (k + profile.T (section96DeltaChoice profile DeltaMin)) + 2)
          ((32 * section96AbsorbBase ^ 2 * section96AlignedInnerDim α n k) ^ 8)) := rfl

theorem section96AlignedFieldTarget_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) :
    section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn =
      max (section96AlignedBindep profile α n k DeltaMin)
        (section96AlignedC profile α n k DeltaMin budgetScaleFn *
          (section96AlignedD0 profile α n k DeltaMin + 1)) := rfl

theorem section96AlignedSubfieldFloor_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedSubfieldFloor profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim =
      max (4 * section96AlignedC profile α n k DeltaMin budgetScaleFn ^ 2)
        (max ((2 * max 1 pmin) ^ 2 * Nat.ceil (Real.rpow ((1 : ℝ) / ε) (1574 : ℕ)))
          (max (section96GridSubfieldBound (section96AlignedGridDim α n))
            (subfieldBudgetOfGridDim (section96AlignedGridDim α n)))) := rfl

theorem section96AlignedSubfieldCard_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim =
      section96AlignedPrime pmin ^
        section96AlignedSubfieldDegree profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim := rfl

/-! ### Floor and positivity facts -/

/-- `1 ≤ D0`, since `D0` is at least `(k+1)·gridEncDeg ≥ 1`. -/
theorem one_le_section96AlignedD0 (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    1 ≤ section96AlignedD0 profile α n k DeltaMin := by
  have hkd : (k + 1) * section96AlignedGridEncDeg α n ≤
      section96AlignedD0 profile α n k DeltaMin := by
    rw [section96AlignedD0_eq]
    unfold section96GridDecodingDegree
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h1 : 0 < (k + 1) * section96AlignedGridEncDeg α n := section96AlignedKdPos α n k
  omega

/-- `Bindep` is at most `section96GridFieldBound` at the chosen grid parameters, for any `d'` and
`innerDec`. -/
theorem section96AlignedBindep_le_gridFieldBound (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin d' innerDec : ℕ) :
    section96AlignedBindep profile α n k DeltaMin ≤
      section96GridFieldBound (section96AlignedGridAlpha α n) k
        (k + profile.T (section96DeltaChoice profile DeltaMin)) (section96AlignedGridDim α n)
        d' (section96AlignedInnerDim α n k) innerDec := by
  rw [section96AlignedBindep_eq]
  exact section96_bindep_le_gridFieldBound _ _ _ _ _ _ _

/-- A bound on `log(section96GridFieldBound … + 2)` at the chosen grid parameters (for any `d'`
and `innerDec`) is also a bound on `log(Bindep + 2)`. -/
theorem section96_log_alignedBindep_le {profile : RightDegreeReductionProfile} {α : ℝ}
    {n k DeltaMin d' innerDec : ℕ} {B : ℝ}
    (hAfield : Real.log ((section96GridFieldBound (section96AlignedGridAlpha α n) k
        (k + profile.T (section96DeltaChoice profile DeltaMin)) (section96AlignedGridDim α n)
        d' (section96AlignedInnerDim α n k) innerDec + 2 : ℕ) : ℝ) ≤ B) :
    Real.log ((section96AlignedBindep profile α n k DeltaMin + 2 : ℕ) : ℝ) ≤ B :=
  le_trans (section96_log_add_two_mono
    (section96AlignedBindep_le_gridFieldBound profile α n k DeltaMin d' innerDec)) hAfield

/-! ### The polylogarithmic cofactor `Q` and the bound on `innerDec` -/

/-- The polylogarithmic cofactor `Q`, with `fieldTarget + 2 ≤ C·kg·Q` for
`kg = (k+1)·gridEncDeg` (`section96AlignedFieldTarget_add_two_le`); this is the hypothesis `htgt`
of `alignedInnerDecodingDegree_le`. Every summand is `2^{O(log log n)}`. -/
def section96AlignedQ (profile : RightDegreeReductionProfile) (α : ℝ) (n k DeltaMin : ℕ) : ℕ :=
  section96AlignedD0 profile α n k DeltaMin / ((k + 1) * section96AlignedGridEncDeg α n)
    + (32 * section96AbsorbBase ^ 2 * section96AlignedInnerDim α n k) ^ 8
    + 2 * profile.T (section96DeltaChoice profile DeltaMin)
    + 8

/-- The defining equation of `section96AlignedQ`. -/
theorem section96AlignedQ_eq (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    section96AlignedQ profile α n k DeltaMin =
      section96AlignedD0 profile α n k DeltaMin / ((k + 1) * section96AlignedGridEncDeg α n)
        + (32 * section96AbsorbBase ^ 2 * section96AlignedInnerDim α n k) ^ 8
        + 2 * profile.T (section96DeltaChoice profile DeltaMin)
        + 8 := rfl

theorem eight_le_section96AlignedQ (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) : 8 ≤ section96AlignedQ profile α n k DeltaMin :=
  Nat.le_add_left 8 _

theorem one_le_section96AlignedQ (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) : 1 ≤ section96AlignedQ profile α n k DeltaMin :=
  le_trans (by norm_num) (eight_le_section96AlignedQ profile α n k DeltaMin)

/-- `(k+1)·gridEncDeg ≤ D0`. -/
theorem section96Aligned_kg_le_D0 (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    (k + 1) * section96AlignedGridEncDeg α n ≤ section96AlignedD0 profile α n k DeltaMin := by
  rw [section96AlignedD0_eq]
  unfold section96GridDecodingDegree
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- `1 ≤ D0/kg`. -/
theorem one_le_section96AlignedQ0 (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    1 ≤ section96AlignedD0 profile α n k DeltaMin /
      ((k + 1) * section96AlignedGridEncDeg α n) :=
  (Nat.one_le_div_iff (section96AlignedKdPos α n k)).mpr
    (section96Aligned_kg_le_D0 profile α n k DeltaMin)

/-- `D0 + 1 ≤ kg·(D0/kg + 1)`. -/
theorem section96AlignedD0_succ_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    section96AlignedD0 profile α n k DeltaMin + 1 ≤
      ((k + 1) * section96AlignedGridEncDeg α n) *
        (section96AlignedD0 profile α n k DeltaMin /
          ((k + 1) * section96AlignedGridEncDeg α n) + 1) := by
  set kg := (k + 1) * section96AlignedGridEncDeg α n with hkgdef
  set D0 := section96AlignedD0 profile α n k DeltaMin with hD0def
  have hkg0 : 0 < kg := section96AlignedKdPos α n k
  have h1 := Nat.div_add_mod D0 kg
  have h2 : D0 % kg + 1 ≤ kg := Nat.mod_lt D0 hkg0
  calc D0 + 1 = kg * (D0 / kg) + (D0 % kg + 1) := by rw [← Nat.add_assoc, h1]
    _ ≤ kg * (D0 / kg) + kg := Nat.add_le_add_left h2 _
    _ = kg * (D0 / kg + 1) := (Nat.mul_succ kg _).symm

/-- `gridAlpha ≤ kg + 1` (`h − 1 ≤ m·(h−1) = encDeg ≤ kg`). -/
theorem section96AlignedGridAlpha_le_kd_succ (α : ℝ) (n k : ℕ) :
    section96AlignedGridAlpha α n ≤ (k + 1) * section96AlignedGridEncDeg α n + 1 := by
  have h2 : 2 ≤ section96AlignedGridAlpha α n := two_le_section96AlignedGridAlpha α n
  have h5 : 5 ≤ section96AlignedGridDim α n := section96AlignedGridDim_ge_five α n
  have henc : section96AlignedGridAlpha α n - 1 ≤ section96AlignedGridEncDeg α n := by
    rw [section96AlignedGridEncDeg_eq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hkd : section96AlignedGridEncDeg α n ≤ (k + 1) * section96AlignedGridEncDeg α n :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  omega

/-- `2^{max 1 ⌈ℓ^α⌉₊ − 1} ≤ D0` (`2^E = gridAlpha`,
`2^{E−1} ≤ gridAlpha − 1 ≤ encDeg ≤ kg ≤ D0`). -/
theorem section96Aligned_two_pow_le_D0 (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) :
    2 ^ (max 1 ⌈Real.rpow (Real.logb 2 (n : ℝ)) α⌉₊ - 1) ≤
      section96AlignedD0 profile α n k DeltaMin := by
  set E := max 1 ⌈Real.rpow (Real.logb 2 (n : ℝ)) α⌉₊ with hE
  have hE1 : 1 ≤ E := le_max_left _ _
  have hga : section96AlignedGridAlpha α n = 2 ^ E := rfl
  have hpow : 2 ^ (E - 1) ≤ 2 ^ E - 1 := by
    have h2 : (2 : ℕ) ^ E = 2 * 2 ^ (E - 1) := by
      conv_lhs => rw [show E = E - 1 + 1 by omega]
      rw [pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ (2 : ℕ) ^ (E - 1) := Nat.one_le_two_pow
    omega
  have henc : section96AlignedGridAlpha α n - 1 ≤ section96AlignedGridEncDeg α n := by
    rw [section96AlignedGridEncDeg_eq]
    exact Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by norm_num)
      (section96AlignedGridDim_ge_five α n))
  have hkd : section96AlignedGridEncDeg α n ≤ (k + 1) * section96AlignedGridEncDeg α n :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  calc 2 ^ (E - 1) ≤ 2 ^ E - 1 := hpow
    _ = section96AlignedGridAlpha α n - 1 := by rw [hga]
    _ ≤ section96AlignedGridEncDeg α n := henc
    _ ≤ (k + 1) * section96AlignedGridEncDeg α n := hkd
    _ ≤ section96AlignedD0 profile α n k DeltaMin :=
        section96Aligned_kg_le_D0 profile α n k DeltaMin

/-! #### Arithmetic for the bound `fieldTarget + 2 ≤ C·kg·Q` -/

/-- `max a b + 2 ≤ B` if `a + 2 ≤ B` and `b + 2 ≤ B`. -/
theorem section96_max_add_two_le {a b B : ℕ} (ha : a + 2 ≤ B) (hb : b + 2 ≤ B) :
    max a b + 2 ≤ B := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

/-- `C·(D0+1) + 2 ≤ C·kg·Q`, if `D0 + 1 ≤ kg·(q0+1)` and `q0 + 3 ≤ Q`. -/
theorem section96_regime_scale_branch {C kg q0 Q D0 : ℕ} (hC : 1 ≤ C) (hkg : 1 ≤ kg)
    (hD0 : D0 + 1 ≤ kg * (q0 + 1)) (hQ : q0 + 3 ≤ Q) :
    C * (D0 + 1) + 2 ≤ C * kg * Q := by
  have h1 : C * (D0 + 1) ≤ C * (kg * (q0 + 1)) := Nat.mul_le_mul le_rfl hD0
  have h2 : 2 ≤ 2 * (C * kg) :=
    Nat.le_mul_of_pos_right 2 (Nat.mul_pos (by omega) (by omega))
  calc C * (D0 + 1) + 2 ≤ C * (kg * (q0 + 1)) + 2 * (C * kg) := Nat.add_le_add h1 h2
    _ = C * kg * (q0 + 3) := by ring
    _ ≤ C * kg * Q := Nat.mul_le_mul le_rfl hQ

/-- `h + 2 ≤ C·kg·Q`, if `h ≤ kg+1` and `8 ≤ Q`. -/
theorem section96_regime_alpha_branch {C kg h Q : ℕ} (hC : 1 ≤ C) (hkg : 1 ≤ kg)
    (hh : h ≤ kg + 1) (hQ : 8 ≤ Q) : h + 2 ≤ C * kg * Q := by
  have h8 : 8 * kg ≤ C * kg * Q := by
    calc 8 * kg = 1 * kg * 8 := by ring
      _ ≤ C * kg * Q := Nat.mul_le_mul (Nat.mul_le_mul hC le_rfl) hQ
  exact le_trans (by omega) h8

/-- `(2(k+T)+2) + 2 ≤ C·kg·Q`, if `k+1 ≤ kg` and `2T+8 ≤ Q`. -/
theorem section96_regime_arity_branch {C kg k T Q : ℕ} (hC : 1 ≤ C)
    (hkg : k + 1 ≤ kg) (hQ : 2 * T + 8 ≤ Q) :
    2 * (k + T) + 2 + 2 ≤ C * kg * Q := by
  have h1 : 2 * (k + T) + 2 + 2 ≤ (k + 1) * (2 * T + 8) := by nlinarith [Nat.zero_le (k * T)]
  have h2 : (k + 1) * (2 * T + 8) ≤ kg * Q := Nat.mul_le_mul hkg hQ
  have h3 : kg * Q ≤ C * (kg * Q) := Nat.le_mul_of_pos_left _ (by omega)
  calc 2 * (k + T) + 2 + 2 ≤ (k + 1) * (2 * T + 8) := h1
    _ ≤ kg * Q := h2
    _ ≤ C * (kg * Q) := h3
    _ = C * kg * Q := (mul_assoc C kg Q).symm

/-- `q1 + 2 ≤ C·kg·Q`, if `q1 + 8 ≤ Q`. -/
theorem section96_regime_polylog_branch {C kg q1 Q : ℕ} (hC : 1 ≤ C) (hkg : 1 ≤ kg)
    (hQ : q1 + 8 ≤ Q) : q1 + 2 ≤ C * kg * Q := by
  have h1 : Q ≤ C * kg * Q :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  exact le_trans (by omega) h1

/-- `max (max h (max (2(k+T)+2) q1)) (C·(D0+1)) + 2 ≤ C·kg·(q0+q1+2T+8)`. -/
theorem section96_regime_fieldTarget_core {C kg h k T q0 q1 D0 : ℕ}
    (hC : 1 ≤ C) (hkg : 1 ≤ kg) (hk1 : k + 1 ≤ kg) (hh : h ≤ kg + 1)
    (hD0 : D0 + 1 ≤ kg * (q0 + 1)) :
    max (max h (max (2 * (k + T) + 2) q1)) (C * (D0 + 1)) + 2 ≤
      C * kg * (q0 + q1 + 2 * T + 8) := by
  refine section96_max_add_two_le
    (section96_max_add_two_le ?_ (section96_max_add_two_le ?_ ?_)) ?_
  · exact section96_regime_alpha_branch hC hkg hh (by omega)
  · exact section96_regime_arity_branch hC hk1 (by omega)
  · exact section96_regime_polylog_branch hC hkg (by omega)
  · exact section96_regime_scale_branch hC hkg hD0 (by omega)

/-- `fieldTarget + 2 ≤ C·kg·Q`, the hypothesis `htgt` of `alignedInnerDecodingDegree_le`. -/
theorem section96AlignedFieldTarget_add_two_le (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin : ℕ) (budgetScaleFn : ℕ → ℕ → ℕ) :
    section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn + 2 ≤
      section96AlignedC profile α n k DeltaMin budgetScaleFn *
        ((k + 1) * section96AlignedGridEncDeg α n) *
        section96AlignedQ profile α n k DeltaMin := by
  have hC1 : 1 ≤ section96AlignedC profile α n k DeltaMin budgetScaleFn :=
    one_le_section96AlignedC profile α n k DeltaMin budgetScaleFn
  have hkgpos : 0 < (k + 1) * section96AlignedGridEncDeg α n := section96AlignedKdPos α n k
  have hk1kg : k + 1 ≤ (k + 1) * section96AlignedGridEncDeg α n :=
    Nat.le_mul_of_pos_right _ (section96AlignedGridEncDeg_pos α n)
  have hh : section96AlignedGridAlpha α n ≤ (k + 1) * section96AlignedGridEncDeg α n + 1 :=
    section96AlignedGridAlpha_le_kd_succ α n k
  have hD0succ := section96AlignedD0_succ_le profile α n k DeltaMin
  rw [section96AlignedFieldTarget_eq, section96AlignedBindep_eq, section96AlignedQ_eq]
  exact section96_regime_fieldTarget_core hC1 (by omega) hk1kg hh hD0succ

/-- `innerDec ≤ |𝕂|³·Q` at the chosen parameters: `alignedInnerDecodingDegree_le` with
`Q = section96AlignedQ`. -/
theorem section96AlignedInnerDec_le_cube_mul (profile : RightDegreeReductionProfile) (α : ℝ)
    (n k DeltaMin pmin : ℕ) (ε : ℝ) (budgetScaleFn : ℕ → ℕ → ℕ)
    (subfieldBudgetOfGridDim : ℕ → ℕ) :
    section96AlignedInnerDec profile α n k DeltaMin pmin ε budgetScaleFn
        subfieldBudgetOfGridDim ≤
      section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^ 3 *
        section96AlignedQ profile α n k DeltaMin := by
  have hkg : 0 < (k + 1) * section96AlignedGridEncDeg α n := section96AlignedKdPos α n k
  have hC : 0 < section96AlignedC profile α n k DeltaMin budgetScaleFn :=
    lt_of_lt_of_le one_pos (one_le_section96AlignedC profile α n k DeltaMin budgetScaleFn)
  have hFle : section96AlignedFieldCard profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim ≤
      section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^ 3 *
        (section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn + 2) := by
    have h := section96AlignedFieldCard_le profile α n k DeltaMin pmin ε budgetScaleFn
      subfieldBudgetOfGridDim
    have heq : section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
          subfieldBudgetOfGridDim ^ 2 *
        (section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim *
          (section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn + 2)) *
        section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim ^ (0 : ℕ) =
        section96AlignedSubfieldCard profile α n k DeltaMin pmin ε budgetScaleFn
            subfieldBudgetOfGridDim ^ 3 *
          (section96AlignedFieldTarget profile α n k DeltaMin budgetScaleFn + 2) := by
      ring
    exact le_trans h (le_of_eq heq)
  exact alignedInnerDecodingDegree_le hkg hC hFle
    (section96AlignedFieldTarget_add_two_le profile α n k DeltaMin budgetScaleFn)


/-! ### Making the selector's definitions irreducible

The selector is used only through the lemmas above. If downstream tactics (`omega`, `simp`,
unification) could unfold a `let`-bound `section96AlignedGridSelection` into the nested maxima
(`section96FieldScale`, `section96GridDecodingDegree`) and `.choose` terms, they would time out in
`PCP.MRTwoQuery.Theorem14.Chain`. All definitional equations needed later are stated above. -/
attribute [irreducible]
  section96AlignedGridDim section96AlignedGridAlpha section96AlignedGridEncDeg
  section96AlignedInnerDim section96AlignedD0 section96AlignedC section96AlignedBindep
  section96AlignedFieldTarget section96AlignedSubfieldFloor section96AlignedPrime
  section96AlignedSubfieldDegree section96AlignedSubfieldCard section96AlignedG2
  section96AlignedG2' section96AlignedFieldDegree section96AlignedFieldCard
  section96AlignedDecodingDegree section96AlignedInnerDec section96AlignedSource
  section96AlignedOuterProfile section96AlignedSelected section96AlignedSelectedFor
  section96AlignedGridSelection section96AlignedQ

end
end PCP.MRTwoQuery
