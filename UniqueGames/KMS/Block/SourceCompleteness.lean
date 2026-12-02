import UniqueGames.KMS.Block.CompletenessColoring
import UniqueGames.KMS.SourceBlowup

/-!
# KMS completeness for the disjoint-copy source instance

The soundness argument of the Khot–Minzer–Safra (KMS) reduction replaces the regular 3Lin source
instance by `r` disjoint copies of it (`SourceBlowup.disjointCopy`) so that it has many equations.
This file proves completeness for the copy instance: an assignment `x` satisfying a `1 - ε`
fraction of the equations, copied to every copy (`copyAssignment x`), satisfies the same fraction,
so `jDeltaColoring_of_regular_satFrac` gives a `(1, 1 - 227 k ε)`-coloring of the block game of
the copy instance.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open GlobalColoring
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open UniqueGames.KMS.SourceBlowup Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- KMS completeness for `r` disjoint copies: if `x` satisfies at least a `1 - ε` fraction of the
equations of the regular instance `inst`, the satisfying blocks of `copyAssignment x` with their
fixed color lists form a `JDeltaColoring` of the block game of `disjointCopy r inst` with list
size `1` and density `1 - 227 k ε` (the conclusion also restates the hypothesis `hδ`). -/
theorem jDeltaColoring_of_disjointCopy_assignment
    {inst : ThreeLin ι E} (hreg : inst.IsRegular)
    {r ell k : ℕ} (hr : 0 < r) (hE : Nonempty E) (hell : 1 ≤ ell)
    {ε : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ 1 - ε * 227 * k)
    (x : Space ι) (hsat : 1 - ε ≤ inst.satFrac x) :
    0 ≤ 1 - ε * 227 * k ∧
      JDeltaColoring
        (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
        (satisfyingGlobalBlockSupport
          (inst := disjointCopy r inst) ell k (copyAssignment x))
        (globalBlockFixedList
          (satisfyingBlockColors
            (inst := disjointCopy r inst) (ell := ell) (k := k)
            (copyAssignment x)))
        1 (1 - ε * 227 * k) := by
  have hcopySat :
      1 - ε ≤ (disjointCopy r inst).satFrac (copyAssignment x) := by
    rw [disjointCopy_satFrac_copyAssignment hr hE inst x]
    exact hsat
  exact jDeltaColoring_of_regular_satFrac
    (inst := disjointCopy r inst) (disjointCopy_isRegular hreg) hell
    hε hδ (copyAssignment x) hcopySat

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- `jDeltaColoring_of_disjointCopy_assignment` at a target density `1 - δ`, for any `δ` with
`227 k ε ≤ δ`. -/
theorem jDeltaColoring_of_disjointCopy_assignment_at_density
    {inst : ThreeLin ι E} (hreg : inst.IsRegular)
    {r ell k : ℕ} (hr : 0 < r) (hE : Nonempty E) (hell : 1 ≤ ell)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ 1 - δ)
    (hloss : ε * 227 * k ≤ δ)
    (x : Space ι) (hsat : 1 - ε ≤ inst.satFrac x) :
    JDeltaColoring
      (globalBlockGame (disjointCopy_isRegular hreg).thin hell)
      (satisfyingGlobalBlockSupport
        (inst := disjointCopy r inst) ell k (copyAssignment x))
      (globalBlockFixedList
        (satisfyingBlockColors
          (inst := disjointCopy r inst) (ell := ell) (k := k)
          (copyAssignment x)))
      1 (1 - δ) := by
  have hsource : 0 ≤ 1 - ε * 227 * k := by
    linarith
  obtain ⟨-, hcolor⟩ := jDeltaColoring_of_disjointCopy_assignment
    hreg hr hE hell hε hsource x hsat
  have hcard : 0 ≤
      (Fintype.card (GlobalBlockVertex (disjointCopy r inst) ell k) : ℝ) := by
    positivity
  have hdensity : 1 - δ ≤ 1 - ε * 227 * k := by
    linarith
  refine ⟨?_, hcolor.2.1, hcolor.2.2.1, hcolor.2.2.2⟩
  exact (mul_le_mul_of_nonneg_right hdensity hcard).trans hcolor.1

end OuterPoints
end UniqueGames.KMS
