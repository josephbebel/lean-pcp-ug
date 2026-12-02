import UniqueGames.ConstantRegime.Pinning.Near1.FromTriangularCover

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: existence of `Near1PinningParams` from a supported triangular cover

This is the supported-prefix analogue of
`UniqueGames.ConstantRegime.Pinning.Near1.ExistsFromTriangularCover`.

Instead of assuming a full triangular cover, we only assume:

* a good-prefix family,
* a supported triangular cover relative to that family, and
* an upgrade theorem showing that near-`1` frequencies satisfy the supported constraints.

The conclusion is still `∃ τ K, Near1PinningParams d τ K`, after shrinking `τ` as needed.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

structure SupportedTriangularCoverData {d : ℕ} (F : TailForcingFamily d) where
  GoodPrefix : GoodPrefixFamily
  τ0 : ℝ
  K : ℕ
  cover : TriangularCoverParamsSupported (F := F) GoodPrefix (τ := τ0) K
  upgrade :
    ∀ {n1 : ℕ} {tailDims : List ℕ} (r : G n1 tailDims),
      mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ0 →
        TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
          TriangularConstraintsSupported
            (F := F) (n1 := n1) (tailDims := tailDims) GoodPrefix r

namespace TailForcingFamily

section

variable {d : ℕ} (F : TailForcingFamily d)

theorem triangularCoverParamsSupported_mono
    {GoodPrefix : GoodPrefixFamily} {τ₁ τ₂ : ℝ} {K : ℕ}
    (hτpos : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (h : TriangularCoverParamsSupported (F := F) GoodPrefix (τ := τ₂) K) :
    TriangularCoverParamsSupported (F := F) GoodPrefix (τ := τ₁) K := by
  rcases h with ⟨hpos, hone, hcover⟩
  refine ⟨hτpos, ?_, ?_⟩
  · exact lt_of_le_of_lt hτ hone
  · intro n1 tailDims hlen
    rcases hcover (n1 := n1) (tailDims := tailDims) hlen with ⟨ys, hys⟩
    refine ⟨ys, ?_⟩
    intro r hr htri
    have hr' : mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ₂ := by
      linarith
    exact hys r hr' htri

end

end TailForcingFamily

section

variable {d : ℕ} (F : TailForcingFamily d)

theorem near1Pinning_exists_of_supportedTriangularCoverData
    (hd3 : 3 ≤ d)
    (S : SupportedTriangularCoverData (F := F)) :
    ∃ (τ : ℝ) (K : ℕ), Near1PinningParams d τ K := by
  classical
  let dR : ℝ := (d : ℝ)
  let τ : ℝ := min S.τ0 (F.ε0 / (16 * dR))
  have hτle : τ ≤ S.τ0 := by
    simp [τ]
  have hτpos : 0 < τ := by
    have hτ₀pos : 0 < S.τ0 := S.cover.1
    have hε : 0 < F.ε0 := F.hε0
    have hdRpos : 0 < dR := by
      have : (0 : ℝ) < (d : ℕ) := by
        have : 0 < d := lt_of_lt_of_le (by decide : (0 : ℕ) < 3) hd3
        exact_mod_cast this
      simpa [dR] using this
    have hdenpos : 0 < (16 * dR) := by
      nlinarith
    have hfracpos : 0 < F.ε0 / (16 * dR) := by
      exact div_pos hε hdenpos
    exact lt_min hτ₀pos hfracpos
  have hτsmall :
      ∀ {tailDims : List ℕ}, tailDims.length + 1 = d →
        ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < F.ε0 / 4 := by
    intro tailDims hlen
    have hd_eq : ((tailDims.length + 1 : ℕ) : ℝ) = dR := by
      simp [dR, hlen]
    have hdRpos : 0 < dR := by
      have : (0 : ℝ) < (d : ℕ) := by
        have : 0 < d := lt_of_lt_of_le (by decide : (0 : ℕ) < 3) hd3
        exact_mod_cast this
      simpa [dR] using this
    have hdRne : dR ≠ 0 := ne_of_gt hdRpos
    have hτle' : τ ≤ F.ε0 / (16 * dR) := by
      simp [τ]
    have hmul :
        dR * (2 * τ) ≤ dR * (2 * (F.ε0 / (16 * dR))) := by
      have hdRnonneg : 0 ≤ dR := le_of_lt hdRpos
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hτle' (by linarith)) hdRnonneg
    have hrw : dR * (2 * (F.ε0 / (16 * dR))) = F.ε0 / 8 := by
      field_simp [dR, hdRne]
      ring
    have hle : dR * (2 * τ) ≤ F.ε0 / 8 := by
      exact le_trans hmul (le_of_eq hrw)
    have hlt : F.ε0 / 8 < F.ε0 / 4 := by
      have hε : 0 < F.ε0 := F.hε0
      simpa using
        (div_lt_div_of_pos_left (a := F.ε0) (b := (8 : ℝ)) (c := (4 : ℝ))
          hε (show (0 : ℝ) < (4 : ℝ) by norm_num)
          (show (4 : ℝ) < (8 : ℝ) by norm_num))
    have : ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) ≤ F.ε0 / 8 := by
      simpa [hd_eq] using hle
    exact lt_of_le_of_lt this hlt
  have hCover :
      TriangularCoverParamsSupported (F := F) S.GoodPrefix (τ := τ) S.K :=
    TailForcingFamily.triangularCoverParamsSupported_mono
      (F := F) (GoodPrefix := S.GoodPrefix) (K := S.K) (τ₁ := τ) (τ₂ := S.τ0)
      hτpos hτle S.cover
  have hUpgrade :
      ∀ {n1 : ℕ} {tailDims : List ℕ} (r : G n1 tailDims),
        mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ →
          TriangularConstraints (F := F) (n1 := n1) (tailDims := tailDims) r →
            TriangularConstraintsSupported
              (F := F) (n1 := n1) (tailDims := tailDims) S.GoodPrefix r := by
    intro n1 tailDims r hr hTri
    have hr' : mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - S.τ0 := by
      linarith
    exact S.upgrade r hr' hTri
  have hd2 : 2 ≤ d := le_trans (by decide : (2 : ℕ) ≤ 3) hd3
  refine ⟨τ, S.K, ?_⟩
  exact near1PinningParams_of_triangularCoverSupported
    (F := F) (GoodPrefix := S.GoodPrefix) (τ := τ) (K := S.K) hd2 hd3 hCover hUpgrade
    (by
      intro tailDims hlen
      exact hτsmall (tailDims := tailDims) hlen)

end

end

end UniqueGames.ConstantRegime
