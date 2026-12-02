import Hardness.ThreeLin.Regular.ArithmeticFrontier
import Hardness.BhangaleKhot.AKS.FrontierReduction
import Hardness.BhangaleKhot.AM.FrontierReduction
import Hardness.BhangaleKhot.GMR.FrontierReduction

namespace Hardness.BhangaleKhot.Poly.Apps

open Hardness.ThreeLin UniqueGames.DKKMS Cslib.Complexity

/-- The regular ThreeLin source allows any positive completeness tolerance. -/
theorem regularSource_npHard {ε : ℝ} (hε : 0 < ε) {source : PromiseProblem BundledThreeLin}
    (hy : source.yes = {I | Gap3LinYes ε I})
    (hn : source.no = {I | Gap3LinNo (regularizationSoundness frontierArithmeticRegularizer) I}) :
    PromiseProblem.NPHard bundledThreeLinEncoding.embedding source := by
  let s := regularizationSoundness frontierArithmeticRegularizer
  have hs : s < 1 := regularizationSoundness_lt_one _
  let e := min ε ((1 - s) / 2)
  have he : 0 < e := lt_min hε (by linarith)
  have hgap : s < 1 - e := by
    have := min_le_right ε ((1 - s) / 2)
    change s < 1 - min ε ((1 - s) / 2)
    linarith
  apply (regularThreeLinGap_npHard he hgap).mono
  · rw [hy]
    rintro I ⟨_, a, ha⟩
    have hel : e ≤ ε := min_le_left _ _
    exact ⟨a, by linarith⟩
  · rw [hn]
    exact fun _ h => h.2

/-- Bhangale–Khot Theorem 1.2, with the fixed alphabet supplied by the Frontier reduction. -/
theorem mainTheorem_frontier_npHard (δ : ℝ) (hδ : 0 < δ) (hsep : δ < 1 / 4) :
    ∃ L : ℕ, 0 < L ∧
      PromiseProblem.NPHard multWeightedGameEncoding.embedding (mainGapK L δ hsep) := by
  obtain ⟨ε, hε, L, hL, source, hy, hn, hred⟩ := mainTheoremPolyK_frontier
    (regularizationSoundness frontierArithmeticRegularizer) (regularizationSoundness_lt_one _)
    δ hδ hsep
  exact ⟨L, hL, (regularSource_npHard hε hy hn).trans hred⟩

end Hardness.BhangaleKhot.Poly.Apps

namespace Hardness.BhangaleKhot.Poly.Apps.MAS

open Hardness.ThreeLin Cslib.Complexity

/-- Theorem 1.4, for a separated Max Acyclic Subgraph gap. -/
theorem mas_frontier_npHard (ε : ℝ) (hε : 0 < ε)
    (hgap : 1 / 2 + ε < 3 / 4 - ε) :
    PromiseProblem.NPHard weightedTupleEncoding.embedding
      (masGap (3 / 4 - ε) (1 / 2 + ε) hgap) := by
  obtain ⟨e, he, source, hy, hn, hred⟩ := mas_hardness_frontier
    (regularizationSoundness frontierArithmeticRegularizer) (regularizationSoundness_lt_one _)
    ε hε hgap
  exact (regularSource_npHard he hy hn).trans hred

end Hardness.BhangaleKhot.Poly.Apps.MAS

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open Hardness.ThreeLin Cslib.Complexity

/-- Theorem 1.5, for a separated weighted predicate-CSP gap. -/
theorem pairwise_frontier_npHard {k q : ℕ} [NeZero q] {P : (Fin k → Fin q) → Bool}
    (D : PairwiseDistQ k q P) {ε : ℚ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η) (η' : ℚ) (hη' : 0 < η')
    (hgap : ((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η + η' <
      1 / 2 - δ - ε - η') :
    PromiseProblem.NPHard weightedTupleEncoding.embedding
      (amGap P (1 / 2 - δ - ε - η')
        (((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η + η') hgap) := by
  obtain ⟨e, he, L, hL, source, hy, hn, hred⟩ := pairwise_hardness_frontier D h0 h1
    (regularizationSoundness frontierArithmeticRegularizer) (regularizationSoundness_lt_one _)
    δ hδ η hη η' hη' hgap
  exact (regularSource_npHard he hy hn).trans hred

end Hardness.BhangaleKhot.Poly.Apps.AM

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open Hardness.ThreeLin Hardness.BhangaleKhot.IndependentSet Cslib.Complexity

/-- The weighted independent-set application, for any promise with the prescribed sides. -/
theorem independentSet_frontier_npHard {p : ℚ} (h0 : (0 : ℝ) ≤ p)
    (h1 : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (η : ℚ), 0 < η → ∀ (target : PromiseProblem WeightedTupleInstance),
        target.yes = {T | AKSYes p δ T} → target.no = {T | AKSNo p ε η T} →
        PromiseProblem.NPHard weightedTupleEncoding.embedding target := by
  obtain ⟨δ, hδ, e, he, L, hL, source, hy, hn, hred⟩ := independentSet_hardness_frontier h0 h1 hε
    (regularizationSoundness frontierArithmeticRegularizer) (regularizationSoundness_lt_one _)
  exact ⟨δ, hδ, fun η hη target htY htN =>
    (regularSource_npHard he hy hn).trans (hred η hη target htY htN)⟩

end Hardness.BhangaleKhot.Poly.Apps.AKS
