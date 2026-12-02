import Slice.Agreement.MixedUG.Soundness
import Slice.Agreement.MixedUG.CoordinateChoice
open Finset

/-!
# From the mixed Unique Games instance back to an outer labeling

Starting from a labeling of the mixed instance `mixUG` induced by an oracle `A` with value at
least `1 - ε`, plurality decoding gives a coordinatewise labeling `g : V → Fin n → Label`
(`val_pluralityDecodeOracle_ge_of_mixUG_val_ge`), and choosing a coordinate `i`
(`exists_coord_outerUG_val_ge_newTester_val`) gives a labeling `V → Label` of the outer instance
`outerUG` with value at least `1 - ε / pEdge - ε / pU - ε / pV`
(`exists_outerUG_val_ge_of_mixUG_val_ge`).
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
/-- **Soundness, outer form.** Under the hypotheses of
`val_pluralityDecodeOracle_ge_of_mixUG_val_ge`, some coordinate `i` of the plurality-decoded
labeling gives an outer labeling of `outerUG` with value at least
`1 - ε / pEdge - ε / pU - ε / pV`. -/
theorem _root_.Slice.UniqueTester.exists_outerUG_val_ge_of_mixUG_val_ge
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
    ∃ i : Fin n,
      (outerUG (constr := constr) (w := w)).val
          (coordLabeling (n := n) (V := V) (Label := Label)
            (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) i)
        ≥
      1 - eps / (pEdge : ℝ) - eps / (pU : ℝ) - eps / (pV : ℝ) := by
  classical
  -- Bound the lifted value of the plurality-decoded labeling
  have hDec :
      Slice.liftedVal (n := n) (V := V) (Label := Label) (E := E)
          (pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A) constr w
        ≥
      1 - eps / (pEdge : ℝ) - eps / (pU : ℝ) - eps / (pV : ℝ) :=
    val_pluralityDecodeOracle_ge_of_mixUG_val_ge (n := n) (r := r) (V := V) (Label := Label) (E := E)
      (pEdge := pEdge) (pU := pU) (pV := pV) (eps := eps)
      hr hrn hpEdge hpU hpV hpSum A constr w hposW hVal
  -- Choose a coordinate attaining at least the lifted value
  have hEx :=
    exists_coord_outerUG_val_ge_newTester_val (n := n) (r := r) (V := V) (Label := Label) (E := E)
      hr hrn
      (g := pluralityDecodeOracle (n := n) (r := r) (V := V) (Label := Label) A)
      constr w hposW
  rcases hEx with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  exact le_trans hDec.le hi

end

end

end
end Slice
