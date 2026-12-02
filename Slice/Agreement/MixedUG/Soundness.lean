import Slice.Agreement.MixedUG.Instance
open Finset

/-!
# Soundness for the mixed Unique Games instance

This file transfers the soundness theorem `val_pluralityDecodeOracle_ge_of_accMixAvg_ge` of
`Slice.Agreement.MixedVerifier` to the mixed Unique Games instance `mixUG`. By
`mixUG_val_eq_accMixAvg`, the value of `mixUG` under the labeling induced by an oracle `A` equals
the mixed acceptance `accMixAvg`, so a lower bound on that value bounds the value of the
plurality-decoded labeling (`val_pluralityDecodeOracle_ge_of_mixUG_val_ge`).
-/

namespace Slice
section
open Slice.UniqueTester

open scoped BigOperators
open BigOperators

noncomputable section

section

variable {n r : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Label : Type*} [Fintype Label] [DecidableEq Label] [Nonempty Label]
variable {E : Type*} [Fintype E]

omit [Fintype V] [DecidableEq V] in
/-- **Soundness of `mixUG`.** Let `0 < r ≤ n`, let the test probabilities `pEdge, pU, pV` be
positive with sum `1`, and let the total edge weight be positive. If the labeling induced by the
oracle `A` has value at least `1 - ε` in `mixUG`, then the plurality-decoded labeling has lifted
value at least `1 - ε / pEdge - ε / pU - ε / pV`. -/
theorem _root_.Slice.UniqueTester.val_pluralityDecodeOracle_ge_of_mixUG_val_ge
    {pEdge pU pV : NNReal} {eps : ℝ}
    (hr : 0 < r) (hrn : r ≤ n)
    (hpEdge : 0 < pEdge) (hpU : 0 < pU) (hpV : 0 < pV) (hpSum : pEdge + pU + pV = 1)
    (A : Oracle n r V Label) (constr : E → Games.Unique.Constraint V Label) (w : E → NNReal)
    (hposW : (0 : ℝ) < (Slice.UniqueTester.totalWeight (E := E) w : ℝ))
    (hVal :
      (mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
          (labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
        ≥
      1 - eps) :
    Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E)
        (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w
      ≥
    1 - eps / (pEdge : ℝ) - eps / (pU : ℝ) - eps / (pV : ℝ) := by
  classical
  have hEq :
      (mixUG (n := n) (r := r) (V := V) (Label := Label) (E := E) pEdge pU pV constr w).val
          (labelingOfOracle (n := n) (r := r) (V := V) (Label := Label) A)
        =
      accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (pEdge : ℝ) (pU : ℝ) (pV : ℝ) A constr w :=
    mixUG_val_eq_accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (pEdge := pEdge) (pU := pU) (pV := pV) hr hrn hpSum A constr w hposW
  have hAcc :
      accMixAvg (n := n) (r := r) (V := V) (Label := Label) (E := E)
          (pEdge : ℝ) (pU : ℝ) (pV : ℝ) A constr w
        ≥
      1 - eps := by
    simpa [hEq] using hVal
  have hpEdgeR : 0 < (pEdge : ℝ) := by exact_mod_cast hpEdge
  have hpUR : 0 < (pU : ℝ) := by exact_mod_cast hpU
  have hpVR : 0 < (pV : ℝ) := by exact_mod_cast hpV
  exact
    val_pluralityDecodeOracle_ge_of_accMixAvg_ge (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (pEdge := (pEdge : ℝ)) (pU := (pU : ℝ)) (pV := (pV : ℝ)) (eps := eps)
      hr hrn hpEdgeR hpUR hpVR (by exact_mod_cast hpSum) A constr w hposW hAcc

end

end

end
end Slice
