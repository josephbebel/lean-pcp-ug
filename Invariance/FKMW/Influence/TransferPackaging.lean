import Invariance.FKMW.Influence.CoarseTransfer

/-!
# Coarse affine influence transfer

The coarse uniform cube-influence bound `cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`
restated as an affine transfer `cubeInfluence ≤ a · sliceInfluence + b` with `a = 0`, in the form
taken by the affine-transfer versions of slice invariance.
-/

open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}
/-- Under the hypotheses of `cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`, there are
`a ≥ 0` and `b` with `cubeInfluence_i ≤ a · sliceInfluence_i + b` for all `i` (namely `a = 0` and
`b` the coarse constant `τ₀`). -/
lemma exists_cubeInfluence_sliceInfluence_transfer_coarse
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧
      (∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
          a * sliceInfluence (n := n) (r := r) f i + b) := by
  refine ⟨0,
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)),
    by norm_num, ?_⟩
  intro i
  have hcoarse :
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
            4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
          ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
    exact cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse
      (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half
      hn_large hVar hMean i
  simpa using hcoarse

/-- The coarse bound `cubeInfluence_i ≤ τ₀` of
`cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse` written as
`cubeInfluence_i ≤ 0 · sliceInfluence_i + τ₀`, the affine form taken by
`invariance_Lipschitz_slice_sliceInfluenceTransfer`. -/
lemma cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_coarse
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (i : Fin n) :
    MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
      0 * sliceInfluence (n := n) (r := r) f i +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
            4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
          ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  simpa using
    cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse
      (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half
      hn_large hVar hMean i

end Invariance.FKMW
