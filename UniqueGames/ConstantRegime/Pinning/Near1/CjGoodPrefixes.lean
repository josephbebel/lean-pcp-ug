import UniqueGames.ConstantRegime.Pinning.Near1.ComponentReductions
import UniqueGames.ConstantRegime.Pinning.Collision.PrefixGoodPrefixes

/-!
# ConstantRegime: from component eigenvalues to good-prefix mass bounds

The component eigenvalue `muCjEigenvalueMix` equals `cayleyEigenvalueGT (μ := muCj ...)`.
Applying the prefix-collision Markov bound gives bad-prefix mass at most `η / δ` when this
eigenvalue is at least `1 - η` and `δ > 0`.
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {n1 : ℕ} {tailDims : List ℕ}

local notation "G1" => Tensor (n1 :: tailDims)

theorem muCjEigenvalueMix_eq_cayleyEigenvalueGT (j : ℕ) (r : G1) :
    muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j r
      =
    cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
        (μ := muCj (n1 := n1) (tailDims := tailDims) j) r := by
  classical
  -- Both sides are the same `wavg` against the dot-product pairing; unfold the abbreviations.
  simp [muCjEigenvalueMix, eigenMix, BpairMix, cayleyEigenvalue, cayleyEigenvalueGT, chiGT, chi]

theorem badPrefixMass_le_of_muCjEigenvalueMix_ge
    (j : ℕ) (r : G1) {η δ : ℝ} (hδ : 0 < δ)
    (h :
      muCjEigenvalueMix (n1 := n1) (tailDims := tailDims) j r
        ≥ 1 - η) :
    wavg (μ := distRankOne (dims := (tailDims.take (j - 1)))) (fun p : Tensor (tailDims.take (j - 1)) =>
        if
            (prefixCollision (n1 := n1) (tailDims := tailDims) j r p)
              ≤ 1 - δ
          then (1 : ℝ)
          else 0)
      ≤
    η / δ := by
  classical
  have h' :
      cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims)
          (μ := muCj (n1 := n1) (tailDims := tailDims) j) r
        ≥ 1 - η := by
    simpa [muCjEigenvalueMix_eq_cayleyEigenvalueGT (n1 := n1) (tailDims := tailDims) (j := j) (r := r)] using h
  -- Now apply the already-packaged Markov bound.
  exact badPrefixMass_le_of_muCj_eigen_ge (n1 := n1) (tailDims := tailDims)
    (j := j) (r := r) (η := η) (δ := δ) hδ h'

end

end

end UniqueGames.ConstantRegime
