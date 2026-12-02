import Hardness.BhangaleKhot.AKS.Correct
import Hardness.BhangaleKhot.AKS.FrontierWriter
import Hardness.BhangaleKhot.Poly.FrontierSplit

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS Cslib.Complexity Hardness.BhangaleKhot.IndependentSet

/-- The weighted independent-set reduction with its original density soundness condition.
The caller supplies a promise with these predicates, which in particular certifies disjointness. -/
theorem independentSet_hardness_frontier {p : ℚ} (h0 : (0 : ℝ) ≤ p)
    (h1 : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) (s : ℝ) (hs : s < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : ℕ, 0 < L ∧
      ∃ source : PromiseProblem BundledThreeLin,
        source.yes = {I | Gap3LinYes ε₀ I} ∧ source.no = {I | Gap3LinNo s I} ∧
        ∀ (η : ℚ), 0 < η → ∀ target : PromiseProblem WeightedTupleInstance,
          target.yes = {T | AKSYes p δ T} → target.no = {T | AKSNo p ε η T} →
          PromiseProblem.PolyTimeReducible bundledThreeLinEncoding.embedding
            weightedTupleEncoding.embedding source target := by
  obtain ⟨δ₀, hδ₀, hsnd⟩ := aksSoundness_holds h0 h1 hε
  let δ := min δ₀ (1 / 8)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ' : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hle : δ ≤ δ₀ := min_le_left _ _
  obtain ⟨ε₀, hε₀, L, hL, source, hY, hN, hmain⟩ := mainTheoremPolyK_frontier s hs δ hδ hδ'
  refine ⟨δ, hδ, ε₀, hε₀, L, hL, source, hY, hN, fun η hη target hy hn => hmain.trans ?_⟩
  refine ⟨aksMult p η L, aksMult_computableInPolyTime p η L, ?_, ?_⟩
  · intro Q hQ
    change MainYesK L δ Q at hQ
    have hp := rat_param h0 h1
    have hshape : AKSShape p L Q := ⟨hp, hQ.1, hQ.2.1⟩
    rw [hy]
    change AKSYes p δ (aksMult p η L Q)
    rw [aksMult, dite_eq_left hshape]
    exact aksCore_yes η h0 h1 hp hQ
  · intro Q hQ
    change MainNoK L δ Q at hQ
    have hp := rat_param h0 h1
    have hshape : AKSShape p L Q := ⟨hp, hQ.1, hQ.2.1⟩
    rw [hn]
    change AKSNo p ε η (aksMult p η L Q)
    rw [aksMult, dite_eq_left hshape]
    exact aksCore_no hη h0 h1 hp hQ
      (hsnd (Fin Q.nA) (Fin Q.nB) (Fin Q.nE) L (Q.toUG hQ.1 hQ.2.1 hQ.2.2.1)
        (fun c => (MainNoK.toUG hQ c).trans hle))

end Hardness.BhangaleKhot.Poly.Apps.AKS
