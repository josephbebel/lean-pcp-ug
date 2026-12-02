import Invariance.FKMW.Cutoff.StandardizedWeight
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer

/-!
# Positivity of the cube cutoff mass

The product weight of each cube point is positive for `0 < p < 1`, and hence the cube cutoff mass
`cubeMeanP n p (triBump σ ∘ SBool n r p)` is positive for `r ≤ n` and `0 < σ`: the points of
Hamming weight `r` have `SBool = 0`, where the bump equals `1`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real

section
open Boolean Slice

open CutoffBump StandardizedWeight

variable {n r : ℕ} [DecidableEq (Fin n)]

lemma cubeWeight_pos (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (x : Fin n → Bool) :
    0 < ∏ i : Fin n, if x i then p else (1 - p) := by
  classical
  refine Finset.prod_pos ?_
  intro i hi
  by_cases hxi : x i
  · simpa [hxi] using hp_pos
  · simpa [hxi] using sub_pos.mpr hp_lt_one

/-- For `r ≤ n`, `0 < p < 1` and `σ > 0`, the cube cutoff mass
`cubeMeanP n p (triBump σ ∘ SBool n r p)` is positive. -/
lemma cubeMeanP_triBump_SBool_pos
    (hrn : r ≤ n) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (σ : ℝ) (hσ_pos : 0 < σ) :
    0 < cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) := by
  classical
  -- Normalize `DecidableEq` to avoid definitional-equality issues in later rewrites.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- Pick any point of weight exactly `r`.
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  let S : Slice n r := Classical.choice (inferInstance : Nonempty (Slice n r))
  let x0 : Fin n → Bool := sliceToBool S
  have hx0 : hammingWeight x0 = r := by
    simpa [x0] using hammingWeight_sliceToBool (S := S)
  have hS0 : StandardizedWeight.SBool n r p x0 = 0 := by
    -- `SBool` is `((|x|-r)/sqrt(...))`.
    simp [StandardizedWeight.SBool_def, hx0]
  have hφ0 : CutoffBump.triBump σ (StandardizedWeight.SBool n r p x0) = 1 := by
    -- `triBump σ 0 = 1` when `σ > 0`.
    rw [hS0]
    simp [CutoffBump.triBump_of_pos hσ_pos]
  -- The `x0` term is strictly positive, and all terms are nonnegative.
  have hterm_pos :
      0 <
        (fun x =>
          CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) *
            ∏ i : Fin n, if x i then p else (1 - p)) x0 := by
    have hw_pos : 0 < ∏ i : Fin n, if x0 i then p else (1 - p) :=
      cubeWeight_pos (n := n) (p := p) hp_pos hp_lt_one x0
    -- Avoid unfolding `SBool`: rewrite the cutoff factor directly to `1`.
    have :
        0 <
          CutoffBump.triBump σ (StandardizedWeight.SBool n r p x0) *
            ∏ i : Fin n, if x0 i then p else (1 - p) := by
      rw [hφ0]
      simpa using hw_pos
    simpa [x0] using this
  have hterm_nonneg :
      ∀ x : Fin n → Bool,
        0 ≤ CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) *
            ∏ i : Fin n, if x i then p else (1 - p) := by
    intro x
    have hφ_nonneg : 0 ≤ CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) :=
      CutoffBump.triBump_nonneg σ _
    have hw_nonneg : 0 ≤ ∏ i : Fin n, if x i then p else (1 - p) := by
      have : 0 < ∏ i : Fin n, if x i then p else (1 - p) :=
        cubeWeight_pos (n := n) (p := p) hp_pos hp_lt_one x
      exact le_of_lt this
    exact mul_nonneg hφ_nonneg hw_nonneg
  -- Compare the full sum to the single positive term.
  have hle :
      (fun x =>
          CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) *
            ∏ i : Fin n, if x i then p else (1 - p)) x0
        ≤
        ∑ x : Fin n → Bool,
          CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) *
            ∏ i : Fin n, if x i then p else (1 - p) := by
    -- `single_le_sum` on the `Finset.univ` sum.
    let f : (Fin n → Bool) → ℝ :=
      fun x =>
        CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) *
          ∏ i : Fin n, if x i then p else (1 - p)
    have hf : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ f x := by
      intro x hx
      exact hterm_nonneg x
    have hx0_mem : x0 ∈ (Finset.univ : Finset (Fin n → Bool)) := by simp
    simpa [f] using (Finset.single_le_sum (s := (Finset.univ : Finset (Fin n → Bool)))
      (f := f) hf hx0_mem)
  -- The sum is at least one positive term.
  unfold Boolean.cubeMeanP
  have hsum_pos :
      0 <
        ∑ x : Fin n → Bool,
          CutoffBump.triBump σ (StandardizedWeight.SBool n r p x) *
            ∏ i : Fin n, if x i then p else (1 - p) :=
    lt_of_lt_of_le hterm_pos hle
  simpa [mul_assoc, mul_left_comm, mul_comm] using hsum_pos

end

end Invariance.FKMW
