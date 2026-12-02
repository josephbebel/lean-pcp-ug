import UniqueGames.ConstantRegime.InfluenceList.Doob.MixedThirdFiberAvailability
import UniqueGames.ConstantRegime.InfluenceList.TailAware.Local
import UniqueGames.ConstantRegime.InfluenceList.TailAware.NoCommon

/-!
# Concrete tail-aware Doob availability

This file wires the local q-ary hypercontractive low/high Doob estimate into
the tail-aware no-common theorem.  The resulting constructor keeps the scalar
choice honest: the package constant `K` only has to dominate the degree-`d`
hypercontractive constant, and the replacement constant `C` only has to
dominate the common-influence fiber constant after the full-support conversion.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

theorem tailAwareDoobMixedScale_mono_K
    {K K' a b h n : ℝ}
    (hKK' : K ≤ K')
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tailAwareDoobMixedScale K a b h n ≤
      tailAwareDoobMixedScale K' a b h n := by
  have hmixed_nonneg : 0 ≤ mixedMomentError a b := by
    unfold mixedMomentError
    exact add_nonneg
      (mul_nonneg ha (Real.sqrt_nonneg b))
      (mul_nonneg (Real.sqrt_nonneg a) hb)
  have htail_nonneg : 0 ≤ a * Real.sqrt n + b * Real.sqrt h := by
    exact add_nonneg
      (mul_nonneg ha (Real.sqrt_nonneg n))
      (mul_nonneg hb (Real.sqrt_nonneg h))
  have hlow :
      2 * K * mixedMomentError a b ≤
        2 * K' * mixedMomentError a b := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKK' (by norm_num)) hmixed_nonneg
  have htail :
      2 * K * (a * Real.sqrt n + b * Real.sqrt h) ≤
        2 * K' * (a * Real.sqrt n + b * Real.sqrt h) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hKK' (by norm_num)) htail_nonneg
  unfold tailAwareDoobMixedScale
  linarith

/--
Concrete tail-aware availability from:

* common-influence one-coordinate replacement;
* q-ary `2 → 4` hypercontractivity for the low-degree last-support block;
* the exact last-support high-degree tail budget.

This is the substantive bridge from q-ary hypercontractive local control into
the public tail-aware no-common API.
-/
theorem tailAwareDoobNoCommonAvailability_of_commonFiber_and_qaryHypercontractive
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    {params : TailAwareDoobNoCommonScalars q rho eps}
    {θ Ccommon : ℝ} (d : ℕ)
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (hθpos : 0 < θ)
    (hK :
      qaryHypercontractive24K θ d ≤ params.K)
    (hCcommon_nonneg : 0 ≤ Ccommon)
    (hCscale :
      Ccommon * ((q : ℝ) / (1 - params.rhoPrime)) ≤ params.C)
    (commonFiber :
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (f g : LongCodeRealFunc q R),
          (∀ x : LongCodePoint q R, 0 ≤ f x) →
          (∀ x : LongCodePoint q R, f x ≤ 1) →
          (∀ x : LongCodePoint q R, 0 ≤ g x) →
          (∀ x : LongCodePoint q R, g x ≤ 1) →
            LongCodeDoobFiberReplacementStep
              params.rhoPrime params.delta Ccommon params.rhoPrime_unit
              (longCodeNoise (q := q) (R := R) params.lam f)
              (longCodeNoise (q := q) (R := R) params.lam
                (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (htail :
      2 * (params.lam ^ (2 : ℕ)) ^ (d + 1) ≤ params.Rtail) :
    TailAwareDoobNoCommonAvailability params d where
  fiber := by
    intro R _instR π f g hf0 hf1 hg0 hg1
    exact
      longCodeDoobFiberMixedThirdReplacementStep_of_commonInfluence
        (q := q) (R := R) (ρ := params.rhoPrime)
        (δ := params.delta) (Ccommon := Ccommon) (Cmixed := params.C)
        params.rhoPrime_unit params.rhoPrime_mem.2
        hCcommon_nonneg hCscale
        (longCodeNoise (q := q) (R := R) params.lam f)
        (longCodeNoise (q := q) (R := R) params.lam
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        (commonFiber π f g hf0 hf1 hg0 hg1)
  mixedThird := by
    intro R _instR π f g hf0 hf1 hg0 hg1 k hk
    let gπ : LongCodeRealFunc q R :=
      longCodePermuteRealFunc (q := q) (R := R) π g
    have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
      simpa [gπ] using
        longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
    have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
      simpa [gπ] using
        longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
    have hlocal :=
      longCodeDoobFiberMixedThird_avg_le_tailAwareScale_qaryHypercontractive
        (q := q) (R := R) (kernelRho := params.rhoPrime)
        (lam := params.lam) (θ := θ)
        params.rhoPrime_unit params.lam_unit hθ hθpos d
        f gπ hf0 hf1 hgπ0 hgπ1 k hk
    have hprofile0 : 0 ≤ params.lam ^ (2 : ℕ) := by
      positivity
    have ha :
        0 ≤ longCodeLowDegreeLastCoordProfileNat
          (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k :=
      longCodeLowDegreeLastCoordProfileNat_nonneg
        (q := q) (R := R) hprofile0 d f k hk
    have hb :
        0 ≤ longCodeLowDegreeLastCoordProfileNat
          (q := q) (R := R) (params.lam ^ (2 : ℕ)) d gπ k :=
      longCodeLowDegreeLastCoordProfileNat_nonneg
        (q := q) (R := R) hprofile0 d gπ k hk
    have hh :
        0 ≤ longCodeHighDegreeLastCoordTailProfileNat
          (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k :=
      longCodeHighDegreeLastCoordTailProfileNat_nonneg
        (q := q) (R := R) hprofile0 d f k hk
    have hn :
        0 ≤ longCodeHighDegreeLastCoordTailProfileNat
          (q := q) (R := R) (params.lam ^ (2 : ℕ)) d gπ k :=
      longCodeHighDegreeLastCoordTailProfileNat_nonneg
        (q := q) (R := R) hprofile0 d gπ k hk
    have hmono :
        tailAwareDoobMixedScale (qaryHypercontractive24K θ d)
            (longCodeLowDegreeLastCoordProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
            (longCodeLowDegreeLastCoordProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d gπ k)
            (longCodeHighDegreeLastCoordTailProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
            (longCodeHighDegreeLastCoordTailProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d gπ k)
          ≤
        tailAwareDoobMixedScale params.K
            (longCodeLowDegreeLastCoordProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
            (longCodeLowDegreeLastCoordProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d gπ k)
            (longCodeHighDegreeLastCoordTailProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d f k)
            (longCodeHighDegreeLastCoordTailProfileNat
              (q := q) (R := R) (params.lam ^ (2 : ℕ)) d gπ k) :=
      tailAwareDoobMixedScale_mono_K hK ha hb
    exact hlocal.trans (by
      simpa [gπ] using hmono)
  tailBudget := htail

/--
Tail-aware two-function no-common theorem with the local q-ary hypercontractive
Doob input instantiated.
-/
theorem twoFunctionNoCommon_of_commonFiber_and_qaryHypercontractive
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (params : TailAwareDoobNoCommonScalars q rho eps)
    {θ Ccommon : ℝ} (d : ℕ)
    (hθ : UniformQaryTheta24Bound (q : ℝ) θ)
    (hθpos : 0 < θ)
    (hK :
      qaryHypercontractive24K θ d ≤ params.K)
    (hCcommon_nonneg : 0 ≤ Ccommon)
    (hCscale :
      Ccommon * ((q : ℝ) / (1 - params.rhoPrime)) ≤ params.C)
    (commonFiber :
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (f g : LongCodeRealFunc q R),
          (∀ x : LongCodePoint q R, 0 ≤ f x) →
          (∀ x : LongCodePoint q R, f x ≤ 1) →
          (∀ x : LongCodePoint q R, 0 ≤ g x) →
          (∀ x : LongCodePoint q R, g x ≤ 1) →
            LongCodeDoobFiberReplacementStep
              params.rhoPrime params.delta Ccommon params.rhoPrime_unit
              (longCodeNoise (q := q) (R := R) params.lam f)
              (longCodeNoise (q := q) (R := R) params.lam
                (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (htail :
      2 * (params.lam ^ (2 : ℕ)) ^ (d + 1) ≤ params.Rtail) :
    TwoFunctionNoCommonInfluenceInvarianceQary q rho
      (longCodeBorellFiberBenchmark q rho eps) d params.tau := by
  exact
    twoFunctionNoCommon_of_tailAwareDoobNoCommonScalars
      (q := q) (rho := rho) (eps := eps) params d
      (tailAwareDoobNoCommonAvailability_of_commonFiber_and_qaryHypercontractive
        (q := q) (rho := rho) (eps := eps) (params := params)
        (θ := θ) (Ccommon := Ccommon) d hθ hθpos hK
        hCcommon_nonneg hCscale commonFiber htail)

end

end UniqueGames.ConstantRegime
