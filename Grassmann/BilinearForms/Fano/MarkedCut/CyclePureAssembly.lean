import Grassmann.BilinearForms.Fano.MarkedCut.CycleColumnCompletion
import Grassmann.BilinearForms.Fano.MarkedCut.ThreeComponentPattern

/-!
# A pure sketch from a cyclic Fano pattern

Let `n`, `a`, `b` be three planes that do not pass through a common point (`n + a + b ≠ 0`), whose
local crosses have as row directions the common points of `(n, a)`, `(a, b)`, `(b, n)` (or the
reverse cyclic pattern). If one of the local crosses is a row sketch it is already within `7 ε` of
`g`; otherwise all three are mixed, and the common-sign column completion of
`exists_commonSign_fanoCycle_columnCompletions` gives a column sketch within `35 ε` of `g`, where
`ε` is the average distance from the seven local crosses to `g`. Combined with the dual-line case,
this handles three pairwise disconnected column-side representatives
(`Cross.common_rowDirection_pair_or_exists_pureCross_close_of_three_components`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- For three distinct planes `n`, `a`, `b` with `n + a + b ≠ 0` whose local crosses have row
directions the common points of `(n, a)`, `(a, b)` and `(b, n)` respectively, some row sketch or
some column sketch is within `35 ε` of `g`, where `ε` is the average distance from the seven local
crosses to `g`. The factor is `35 = 7 · (1 + 2 · (1 + 1))`: each local distance is at most `7 ε`,
combined with the bound of `exists_commonSign_fanoCycle_columnCompletions`. -/
theorem exists_pureCross_close_of_fanoCycle_rowDirections
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (hnRow : (localCross n).rowDirection? = some (fanoCommonPoint n a hna))
    (haRow : (localCross a).rowDirection? = some (fanoCommonPoint a b hab))
    (hbRow :
      (localCross b).rowDirection? = some (fanoCommonPoint b n hnb.symm)) :
    (∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
      hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
        35 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g)) ∨
    ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
      hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
        35 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g) := by
  let localError : NonzeroVector 3 → ℝ := fun m ↦
    hammingDistance (fun T ↦ localCross m T) g
  have hlocalErrorNonneg : ∀ m, 0 ≤ localError m := by
    intro m
    exact hammingDistance_nonneg _ _
  have havgNonneg : 0 ≤ Probability.avg localError := by
    exact Probability.avg_nonneg hlocalErrorNonneg
  have herror : ∀ m, localError m ≤ 7 * Probability.avg localError := by
    intro m
    have hm := Probability.value_le_card_mul_avg_of_nonneg
      localError hlocalErrorNonneg m
    rw [card_nonzeroVector_three] at hm
    exact hm
  rcases row_or_mixed_constructor_and_conditionalProfile_of_rowDirection_eq
      (localCross n) (fanoCommonPoint n a hna) hnRow with
    ⟨phiNA, hnConstructor, _⟩ | ⟨vNA, sigmaNA, phiNA, psiNA, hnConstructor, _⟩
  · left
    refine ⟨fanoCommonPoint n a hna, phiNA, ?_⟩
    rw [← hnConstructor]
    change localError n ≤ 35 * Probability.avg localError
    have hnError := herror n
    linarith
  · rcases row_or_mixed_constructor_and_conditionalProfile_of_rowDirection_eq
        (localCross a) (fanoCommonPoint a b hab) haRow with
      ⟨phiAB, haConstructor, _⟩ |
        ⟨vAB, sigmaAB, phiAB, psiAB, haConstructor, _⟩
    · left
      refine ⟨fanoCommonPoint a b hab, phiAB, ?_⟩
      rw [← haConstructor]
      change localError a ≤ 35 * Probability.avg localError
      have haError := herror a
      linarith
    · rcases row_or_mixed_constructor_and_conditionalProfile_of_rowDirection_eq
          (localCross b) (fanoCommonPoint b n hnb.symm) hbRow with
        ⟨phiBN, hbConstructor, _⟩ |
          ⟨vBN, sigmaBN, phiBN, psiBN, hbConstructor, _⟩
      · left
        refine ⟨fanoCommonPoint b n hnb.symm, phiBN, ?_⟩
        rw [← hbConstructor]
        change localError b ≤ 35 * Probability.avg localError
        have hbError := herror b
        linarith
      · obtain ⟨s, hNA, _, _⟩ := exists_commonSign_fanoCycle_columnCompletions
          n a b hna hnb hab hnotLine vNA vAB vBN sigmaNA sigmaAB sigmaBN
            phiNA phiAB phiBN psiNA psiAB psiBN g
        right
        refine ⟨vNA,
          mixedColumnCompletion (fanoCommonPoint n a hna) sigmaNA s psiNA, ?_⟩
        change hammingDistance
            (fun T ↦ Cross.columnSketch vNA.1
              (mixedColumnCompletion (fanoCommonPoint n a hna)
                sigmaNA s psiNA) T) g ≤
          hammingDistance
              (fun T ↦ Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
                (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA T) g +
            2 * (hammingDistance
                (fun T ↦ Cross.mixedCross (fanoCommonPoint n a hna).1 vNA.1
                  (fanoCommonPoint n a hna).2 vNA.2 sigmaNA phiNA psiNA T) g +
              hammingDistance
                (fun T ↦ Cross.mixedCross (fanoCommonPoint a b hab).1 vAB.1
                  (fanoCommonPoint a b hab).2 vAB.2 sigmaAB phiAB psiAB T) g)
            at hNA
        rw [← hnConstructor, ← haConstructor] at hNA
        change hammingDistance
            (fun T ↦ Cross.columnSketch vNA.1
              (mixedColumnCompletion (fanoCommonPoint n a hna)
                sigmaNA s psiNA) T) g ≤
          localError n + 2 * (localError n + localError a) at hNA
        change hammingDistance
            (fun T ↦ Cross.columnSketch vNA.1
              (mixedColumnCompletion (fanoCommonPoint n a hna)
                sigmaNA s psiNA) T) g ≤
          35 * Probability.avg localError
        have hnError := herror n
        have haError := herror a
        linarith

/-- The same conclusion for either cyclic orientation of the row directions: `(n, a)`, `(a, b)`,
`(b, n)` or `(n, b)`, `(a, n)`, `(b, a)`. -/
theorem exists_pureCross_close_of_fanoCycle_orientation
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (n a b : NonzeroVector 3)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b)
    (hnotLine : n.1 + a.1 + b.1 ≠ 0)
    (hcycle :
      ((localCross n).rowDirection? = some (fanoCommonPoint n a hna) ∧
        (localCross a).rowDirection? = some (fanoCommonPoint a b hab) ∧
        (localCross b).rowDirection? = some (fanoCommonPoint b n hnb.symm)) ∨
      ((localCross n).rowDirection? = some (fanoCommonPoint n b hnb) ∧
        (localCross a).rowDirection? = some (fanoCommonPoint a n hna.symm) ∧
        (localCross b).rowDirection? = some (fanoCommonPoint b a hab.symm))) :
    (∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
      hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
        35 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g)) ∨
    ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
      hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
        35 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g) := by
  rcases hcycle with hforward | hreverse
  · exact exists_pureCross_close_of_fanoCycle_rowDirections
      localCross g n a b hna hnb hab hnotLine
        hforward.1 hforward.2.1 hforward.2.2
  · have hnotLineReverse : n.1 + b.1 + a.1 ≠ 0 := by
      intro hline
      apply hnotLine
      simpa [add_comm, add_left_comm, add_assoc] using hline
    exact exists_pureCross_close_of_fanoCycle_rowDirections
      localCross g n b a hnb hna hab.symm hnotLineReverse
        hreverse.1 hreverse.2.2 hreverse.2.1

/-- For three distinct pairwise non-`FanoColumnConnected` column-side planes `n`, `a`, `b`: either
some point lies in all three planes and is the row direction of the local crosses of two of them
(the case `n + a + b = 0`), or some row sketch or column sketch is within `35 ε` of `g`. -/
theorem common_rowDirection_pair_or_exists_pureCross_close_of_three_components
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ u ∈ s, u ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ¬FanoColumnConnected localCross u v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    (∃ x : NonzeroVector 3,
      x.1 ∈ fanoPlane n ∧ x.1 ∈ fanoPlane a ∧ x.1 ∈ fanoPlane b ∧
      (((localCross n).rowDirection? = some x ∧
          (localCross a).rowDirection? = some x) ∨
        ((localCross n).rowDirection? = some x ∧
          (localCross b).rowDirection? = some x) ∨
        ((localCross a).rowDirection? = some x ∧
          (localCross b).rowDirection? = some x))) ∨
    ((∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
      hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
        35 * Probability.avg (fun m : NonzeroVector 3 ↦
          hammingDistance (fun T ↦ localCross m T) g)) ∨
      ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
        hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
          35 * Probability.avg (fun m : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross m T) g)) := by
  by_cases hline : n.1 + a.1 + b.1 = 0
  · left
    exact exists_common_rowDirection_pair_of_fanoLine
      localCross s houtside hdisconnected n a b hn ha hb hna hnb hab hline
  · right
    have hcycle :=
      (fanoLine_or_cyclic_rowDirections_of_three_pairwise_not_connected
        localCross s houtside hdisconnected n a b hn ha hb hna hnb hab).resolve_left hline
    exact exists_pureCross_close_of_fanoCycle_orientation
      localCross g n a b hna hnb hab hline hcycle

end Cross

end
end Grassmann.BilinearForms
