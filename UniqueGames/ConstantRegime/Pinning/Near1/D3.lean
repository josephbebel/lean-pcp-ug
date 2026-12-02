import UniqueGames.ConstantRegime.Pinning.Near1.Params
import UniqueGames.ConstantRegime.Pinning.Near1.MuPPinning
import UniqueGames.ConstantRegime.Pinning.TailForcing.TwoFactor
import UniqueGames.ConstantRegime.Pinning.RankOne.HeadContractionRangeBot

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: a concrete near-1 pinning theorem for `d = 3` (axiom-free)

For `d = 3`, the tail has two factors. Using the explicit two-factor tail forcing lemma, we can
show that sufficiently near-`1` eigenvalues force the frequency to be `0`, hence are trivially
covered by one dictator subspace.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace Near1PinningD3
open Boolean

section

-- A concrete choice of parameters (any sufficiently small constant works).
def τ : ℝ := (1 : ℝ) / 64

lemma τ_pos : 0 < τ := by
  simp [τ]

lemma τ_lt_one : τ < 1 := by
  norm_num [τ]

theorem near1PinningParams_d3 : Near1PinningParams 3 τ 1 := by
  classical
  refine ⟨τ_pos, τ_lt_one, ?_⟩
  intro n1 tailDims hlen
  -- `tailDims.length = 2`.
  have hlen2 : tailDims.length = 2 := by
    have : tailDims.length + 1 = 3 := hlen
    linarith
  -- Destructure `tailDims = [n2,n3]`.
  cases tailDims with
  | nil =>
      cases hlen2
  | cons n2 tailDims =>
      cases tailDims with
      | nil =>
          cases hlen2
      | cons n3 tailDims =>
          cases tailDims with
          | nil =>
              -- The cover is by the single subspace `Λ_0`.
              refine ⟨fun _t => (0 : W [n2, n3]), ?_⟩
              intro r hr
              -- Build the two-factor tail forcing params with `ε0 = 1/4`.
              let params : TailForcingParams ([n2, n3] : List ℕ) :=
                tailForcingParams_twoFactor_of_eps (m := n2) (n := n3) ((1 : ℝ) / 4) (by norm_num) (by norm_num)
              have hd2 : 2 ≤ (List.length ([n2, n3] : List ℕ) + 1) := by
                simp
              have hτsmall :
                  ((List.length ([n2, n3] : List ℕ) + 1 : ℕ) : ℝ) * (2 * τ) < params.ε0 / 2 := by
                -- Here `d = 3` and `params.ε0 = 1/4`.
                have hlen3 : ((List.length ([n2, n3] : List ℕ) + 1 : ℕ) : ℝ) = (3 : ℝ) := by simp
                have hε : params.ε0 = (1 : ℝ) / 4 := by rfl
                -- Reduce to a concrete numeric inequality.
                -- (We use `rw` to avoid simp rewriting inequalities involving subtraction.)
                rw [hlen3, hε]
                norm_num [τ]
              -- Convert `mixedEigenvalue` into `muEigenvalueMix`.
              have hμ :
                  muEigenvalueMix (n1 := n1) (tailDims := ([n2, n3] : List ℕ)) r ≥ 1 - τ := by
                -- Both are `cayleyEigenvalue` against `mu` with the dot-product pairing.
                simpa [mixedEigenvalue, muEigenvalueMix, eigenMix, BpairMix, mu, cayleyEigenvalue, chi] using hr
              -- Pin the head contraction range into `⊥`, hence `r = 0`.
              have hrange :
                  LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := ([n2, n3] : List ℕ)) r) ≤ params.T :=
                range_contractHeadLinear_le_of_muEigenvalueMix_ge (n1 := n1) (tailDims := ([n2, n3] : List ℕ))
                  (params := params) (τ := τ) hd2 hτsmall r hμ
              have hbot :
                  LinearMap.range (contractHeadLinear (n1 := n1) (tailDims := ([n2, n3] : List ℕ)) r) ≤ ⊥ := by
                -- `params.T = ⊥` by construction.
                simpa [params, tailForcingParams_twoFactor_of_eps] using hrange
              have hz : r = 0 :=
                tensor_eq_zero_of_range_contractHeadLinear_le_bot (n1 := n1) (tailDims := ([n2, n3] : List ℕ)) r hbot
              -- Conclude membership in the (singleton) union of dictator subspaces.
              subst hz
              refine Set.mem_iUnion.2 ?_
              refine ⟨0, ?_⟩
              -- `0 ∈ Λ_0`.
              simp
          | cons n4 rest =>
              -- impossible: length would be ≥ 3
              cases hlen2

end

end Near1PinningD3

end

end UniqueGames.ConstantRegime
