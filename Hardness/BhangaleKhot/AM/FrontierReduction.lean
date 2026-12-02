import Hardness.BhangaleKhot.AM.Bridge
import Hardness.BhangaleKhot.AM.FrontierWriter
import Hardness.BhangaleKhot.AM.Soundness
import Hardness.BhangaleKhot.Poly.FrontierSplit

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS Cslib.Complexity

variable {k q : ℕ} {P : (Fin k → Fin q) → Bool}

/-- The separated weighted predicate-CSP promise. -/
def amGap [NeZero q] (P : (Fin k → Fin q) → Bool) (a b : ℝ) (hgap : b < a) :
    PromiseProblem WeightedTupleInstance where
  yes := {T | AMYes P a T}
  no := {T | AMNo P b T}
  disjoint := Set.disjoint_left.mpr fun _ hY hN => by
    obtain ⟨_, g, hg⟩ := hY
    obtain ⟨_, hn⟩ := hN
    exact (not_le_of_gt hgap) (hg.trans (hn g))

/-- Bhangale–Khot Theorem 1.5 as a Frontier polynomial-time promise reduction. -/
theorem pairwise_hardness_frontier [NeZero q] (D : PairwiseDistQ k q P)
    {ε : ℚ} (h0 : 0 < ε) (h1 : ε ≤ 1) (s : ℝ) (hs : s < 1)
    (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η) (η' : ℚ) (hη' : 0 < η')
    (hgap : ((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η + η' <
      1 / 2 - δ - ε - η') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : ℕ, 0 < L ∧ ∃ source : PromiseProblem BundledThreeLin,
      source.yes = {I | Gap3LinYes ε₀ I} ∧ source.no = {I | Gap3LinNo s I} ∧
      PromiseProblem.PolyTimeReducible bundledThreeLinEncoding.embedding weightedTupleEncoding.embedding
        source (amGap P (1 / 2 - δ - ε - η')
          (((Finset.univ.filter fun t => P t = true).card : ℝ) / (q : ℝ) ^ k + η + η') hgap) := by
  obtain ⟨δ₀, hδ₀, hsnd⟩ := BhangaleKhot.AMSoundness.amSoundness_holds D.toReal
    (ε := (ε : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1) η hη
  let d := min (min δ δ₀) (1 / 8)
  have hd : 0 < d := lt_min (lt_min hδ hδ₀) (by norm_num)
  have hd' : d < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hdδ : d ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hd₀ : d ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨ε₀, hε₀, L, hL, source, hY, hN, hmain⟩ := mainTheoremPolyK_frontier s hs d hd hd'
  letI : NeZero L := ⟨hL.ne'⟩
  refine ⟨ε₀, hε₀, L, hL, source, hY, hN, hmain.trans ?_⟩
  refine ⟨fun Q => amMult D ε L η' Q, amMult_computableInPolyTime D ε L η', ?_, ?_⟩
  · intro Q hQ
    obtain ⟨hk, g, hg⟩ := am_yes D h0.le h1 hη' hd.le hQ
    exact ⟨hk, g, (by linarith : 1 / 2 - δ - ε - η' ≤ 1 / 2 - d - ε - η').trans hg⟩
  · intro Q hQ
    exact am_no D h0.le h1 hη'
      (fun A B Ed _ L G hval f hf => hsnd A B Ed L G (fun c => (hval c).trans hd₀) f hf) hQ

end Hardness.BhangaleKhot.Poly.Apps.AM
