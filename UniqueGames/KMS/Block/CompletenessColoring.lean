import UniqueGames.DKKMS.MainResult.Section53
import UniqueGames.DKKMS.Completeness.TupleDegree
import UniqueGames.KMS.Block.Coloring

/-!
# KMS completeness: a satisfying assignment gives a coloring

Completeness of the reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and
Grassmann Graphs*: an assignment to a regular `Gap3Lin` instance that satisfies a `1 - ε` fraction
of the equations gives a `(1, 1 - 227 k ε)`-coloring of the block game, using the coloring
constructed in `UniqueGames.KMS.Block.Coloring`. The loss `227 k ε` comes from the bound on the
number of legitimate `k`-tuples containing a given equation (`ThreeLin.tupleDeg_mul_card_le`);
the tuple degrees need not be uniform.
-/

noncomputable section

namespace UniqueGames.KMS
namespace OuterPoints

open GlobalColoring
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open Boolean

universe u v

variable {ι : Type u} {E : Type v} [DecidableEq ι] [Fintype ι] [DecidableEq E]
  [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Classical in
/-- KMS completeness: if `inst` is regular and `x` satisfies at least a `1 - ε` fraction of the
equations, then the satisfying blocks with the fixed lists of satisfying colors form a
`JDeltaColoring` of `globalBlockGame` with list size `1` and density `1 - 227 k ε`. The
conclusion also restates `0 ≤ 1 - 227 k ε`, which is assumed as `hδ`. -/
theorem jDeltaColoring_of_regular_satFrac
    {inst : ThreeLin ι E} (hreg : inst.IsRegular)
    {ell k : ℕ} (hell : 1 ≤ ell)
    {ε : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ 1 - ε * 227 * k)
    (x : Space ι) (hsat : 1 - ε ≤ inst.satFrac x) :
    0 ≤ 1 - ε * 227 * k ∧
      JDeltaColoring
        (globalBlockGame hreg.thin hell)
        (satisfyingGlobalBlockSupport (inst := inst) ell k x)
        (globalBlockFixedList
          (satisfyingBlockColors (inst := inst) (ell := ell) (k := k) x))
        1 (1 - ε * 227 * k) := by
  classical
  have hdegNat : ∀ i : ι, (ThreeLin.eqsOf inst i).card = 5 := by
    intro i
    simpa [ThreeLin.eqsOf] using hreg.degree i
  have hdeg : ∀ e : E,
      (tupleDeg inst k e : ℝ) * (Fintype.card E : ℝ)
        ≤ 227 * k * ((legitTuples inst k).card : ℝ) := by
    intro e
    have h := ThreeLin.tupleDeg_mul_card_le (inst := inst) hdegNat k e
    exact_mod_cast h
  have hcount :
      ((legitTuples inst k).card : ℝ) ≤
        ((satTuples inst x k).card : ℝ) +
          ((∑ e ∈ unsatEqs inst x, tupleDeg inst k e : ℕ) : ℝ) := by
    exact_mod_cast
      (card_legitTuples_le_card_satTuples_add (inst := inst) x k)
  push_cast at hcount
  have hsum :
      ∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ)
        ≤ ε * 227 * k * ((legitTuples inst k).card : ℝ) :=
    sum_tupleDeg_unsatEqs_le_of_bound (inst := inst) (k := k) (C := 227)
      hsat hε (by norm_num) hdeg
  refine ⟨hδ, ?_⟩
  apply jDeltaColoring_of_satisfyingGlobalAssignment
    (inst := inst) hreg.thin hell x
  linarith [hcount, hsum]

end OuterPoints
end UniqueGames.KMS
