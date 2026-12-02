import UniqueGames.ConstantRegime.Pinning.Near1.FromTriangularCover

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: existence of `Near1PinningParams` from a triangular cover hypothesis

The reduction assumes:

* a tail forcing family `F` for `d`, and
* a triangular-cover statement for some parameters.

It chooses a smaller `τ` (to satisfy the numerical constraints needed to derive the triangular
constraints from a near-`1` eigenvalue) and concludes the desired `Near1PinningParams`.

The conclusion is conditional on the supplied forcing family and triangular cover.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace TailForcingFamily

section

variable {d : ℕ} (F : TailForcingFamily d)

theorem triangularCoverParams_mono {τ₁ τ₂ : ℝ} {K : ℕ}
    (hτpos : 0 < τ₁) (hτ : τ₁ ≤ τ₂)
    (h : TriangularCoverParams (F := F) (τ := τ₂) K) :
    TriangularCoverParams (F := F) (τ := τ₁) K := by
  rcases h with ⟨hpos, hone, hcover⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hτpos
  · exact lt_of_le_of_lt hτ hone
  · intro n1 tailDims hlen
    rcases hcover (n1 := n1) (tailDims := tailDims) hlen with ⟨ys, hys⟩
    refine ⟨ys, ?_⟩
    intro r hr htri
    -- Strengthening the near-`1` threshold makes the condition harder to satisfy, so the
    -- existing cover at `τ₂` applies.
    have hr' : mixedEigenvalue (n1 := n1) (tailDims := tailDims) r ≥ 1 - τ₂ := by linarith
    exact hys r hr' htri

end

end TailForcingFamily

section

variable {d : ℕ} (F : TailForcingFamily d)

/-- If a triangular cover holds for some parameters, then `Near1PinningParams` holds for some
(possibly smaller) `τ`, with the same `K`. -/
theorem near1Pinning_exists_of_triangularCover_exists
    (hd3 : 3 ≤ d)
    (hCoverExists : ∃ (τ₀ : ℝ) (K : ℕ), TriangularCoverParams (F := F) (τ := τ₀) K) :
    ∃ (τ : ℝ) (K : ℕ), Near1PinningParams d τ K := by
  classical
  rcases hCoverExists with ⟨τ₀, K, hCover₀⟩
  -- Shrink `τ₀` so that the “component reductions + forcing thresholds” arithmetic in
  -- `Near1PinningFromTriangularCover` applies uniformly.
  let dR : ℝ := (d : ℝ)
  -- Using `16` (instead of `8`) gives strict slack: `dR * (2*τ) ≤ ε0/8 < ε0/4`.
  let τ : ℝ := min τ₀ (F.ε0 / (16 * dR))
  have hτle : τ ≤ τ₀ := by
    simp [τ]
  have hτpos : 0 < τ := by
    have hτ₀pos : 0 < τ₀ := hCover₀.1
    have hε : 0 < F.ε0 := F.hε0
    have hdRpos : 0 < dR := by
      have : (0 : ℝ) < (d : ℕ) := by
        have : 0 < d := lt_of_lt_of_le (by decide : (0:ℕ) < 3) hd3
        exact_mod_cast this
      simpa [dR] using this
    have hdenpos : 0 < (16 * dR) := by nlinarith
    have hfracpos : 0 < F.ε0 / (16 * dR) := by
      exact div_pos hε hdenpos
    -- `min` of positives is positive.
    exact lt_min hτ₀pos hfracpos
  have hτlt1 : τ < 1 := by
    -- We only need `τ < 1` (as required by `Near1PinningParams`), and this follows from the
    -- triangular cover’s `τ₀ < 1` plus `τ ≤ τ₀`.
    have hτ₀lt1 : τ₀ < 1 := hCover₀.2.1
    exact lt_of_le_of_lt (by
      -- `τ ≤ τ₀`
      exact hτle) hτ₀lt1
  have hτsmall :
      ∀ {tailDims : List ℕ}, tailDims.length + 1 = d →
        ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) < F.ε0 / 4 := by
    intro tailDims hlen
    -- Rewrite `(tailDims.length + 1 : ℝ)` as `dR`.
    have hd_eq : ((tailDims.length + 1 : ℕ) : ℝ) = dR := by simp [dR, hlen]
    have hdRpos : 0 < dR := by
      have : (0 : ℝ) < (d : ℕ) := by
        have : 0 < d := lt_of_lt_of_le (by decide : (0:ℕ) < 3) hd3
        exact_mod_cast this
      simpa [dR] using this
    have hdRne : dR ≠ 0 := ne_of_gt hdRpos
    -- Use `τ ≤ ε0 / (16*dR)`.
    have hτle' : τ ≤ F.ε0 / (16 * dR) := by
      simp [τ]
    -- Multiply the bound on `τ`, then simplify to `ε0/8`.
    have hmul :
        dR * (2 * τ) ≤ dR * (2 * (F.ε0 / (16 * dR))) := by
      have hdRnonneg : 0 ≤ dR := le_of_lt hdRpos
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτle' (by linarith)) hdRnonneg
    have hrw : dR * (2 * (F.ε0 / (16 * dR))) = F.ε0 / 8 := by
      field_simp [dR, hdRne]
      ring
    have hle : dR * (2 * τ) ≤ F.ε0 / 8 := by
      exact le_trans hmul (le_of_eq hrw)
    have hlt : F.ε0 / 8 < F.ε0 / 4 := by
      have hε : 0 < F.ε0 := F.hε0
      -- `a/8 < a/4` for `a>0`.
      simpa using
        (div_lt_div_of_pos_left (a := F.ε0) (b := (8 : ℝ)) (c := (4 : ℝ))
          hε (show (0 : ℝ) < (4 : ℝ) by norm_num) (show (4 : ℝ) < (8 : ℝ) by norm_num))
    -- Convert using `hd_eq`.
    have : ((tailDims.length + 1 : ℕ) : ℝ) * (2 * τ) ≤ F.ε0 / 8 := by
      simpa [hd_eq] using hle
    exact lt_of_le_of_lt this hlt

  -- Get a triangular cover at the shrunk `τ`.
  have hCover : TriangularCoverParams (F := F) (τ := τ) K :=
    TailForcingFamily.triangularCoverParams_mono (F := F) (K := K) (τ₁ := τ) (τ₂ := τ₀)
      hτpos hτle hCover₀

  have hd2 : 2 ≤ d := le_trans (by decide : (2:ℕ) ≤ 3) hd3
  -- Apply the reduction theorem.
  refine ⟨τ, K, ?_⟩
  exact
    near1PinningParams_of_triangularCover (F := F) (τ := τ) (K := K) hd2 hd3
      hCover
      (by
        intro tailDims hlen
        -- Use the uniform bound.
        exact hτsmall (tailDims := tailDims) hlen)

end

end

end UniqueGames.ConstantRegime
