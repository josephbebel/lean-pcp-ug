import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Norms of curried continuous multilinear maps

Normed-group and normed-space instances for doubly and triply curried continuous linear maps,
and the bound `|T u v| ≤ ‖T‖` (resp. `|T u v w| ≤ ‖T‖`) on unit vectors.
-/

namespace Gaussian

noncomputable section

instance instNormedAddCommGroup_clm2 {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    NormedAddCommGroup (F →L[ℝ] G →L[ℝ] H) := inferInstance

instance instNormedSpace_clm2 {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    NormedSpace ℝ (F →L[ℝ] G →L[ℝ] H) := inferInstance

instance instNormedAddCommGroup_clm3 {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G →L[ℝ] H) := inferInstance

instance instNormedSpace_clm3 {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G →L[ℝ] H) := inferInstance

/-- A doubly-curried continuous linear map evaluated on unit vectors is bounded by its norm. -/
lemma norm_clm2_apply_apply_le_of_unit
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] F →L[ℝ] G) {u : E} {v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖T u v‖ ≤ ‖T‖ := by
  have h1 : ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
  have h2 : ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := (T u).le_opNorm v
  calc
    ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := h2
    _ ≤ (‖T‖ * ‖u‖) * ‖v‖ := by gcongr
    _ = ‖T‖ := by simp [hu, hv]

/-- A triply-curried continuous linear map evaluated on unit vectors is bounded by its norm. -/
lemma norm_clm3_apply_apply_apply_le_of_unit
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : E →L[ℝ] (F →L[ℝ] G →L[ℝ] H)) {u : E} {v : F} {w : G}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖T u v w‖ ≤ ‖T‖ := by
  have huv : ‖T u v‖ ≤ ‖T‖ :=
    norm_clm2_apply_apply_le_of_unit (T := T) hu hv
  have h3 : ‖T u v w‖ ≤ ‖T u v‖ * ‖w‖ := (T u v).le_opNorm w
  calc
    ‖T u v w‖ ≤ ‖T u v‖ * ‖w‖ := h3
    _ = ‖T u v‖ := by simp [hw]
    _ ≤ ‖T‖ := huv

end

end Gaussian
