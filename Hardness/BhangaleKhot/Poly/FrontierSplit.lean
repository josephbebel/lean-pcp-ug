import Hardness.BhangaleKhot.Poly.MainPromise
import Hardness.BhangaleKhot.Emitter.Frontier.Reduction
import Hardness.BhangaleKhot.SplitMult.FrontierWriter
import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized

namespace Hardness.BhangaleKhot.Poly.Apps

open UniqueGames.DKKMS Cslib.Complexity

theorem bkSplitMult_mapsTo_mainYes (ell : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Set.MapsTo bkSplitMult {Q | SplitSrcYes ell (δ / 2) Q}
      {Q | MainYesK (2 ^ (ell - 1)) δ Q} := by
  intro Q hQ
  change SplitSrcYes ell (δ / 2) Q at hQ
  have hsize : (bkSplitMult Q).sA = 2 ^ (ell - 1) ∧
      (bkSplitMult Q).sB = 2 ^ (ell - 1) := by
    rw [bkSplitMult_eq hQ.1]
    exact ⟨hQ.1.2.2.1, hQ.1.2.2.1⟩
  obtain ⟨hU, c, hc⟩ := bkSplitMult_yes hQ
  exact ⟨hsize.1, hsize.2, hU, c, by linarith⟩

theorem bkSplitMult_mapsTo_mainNo (ell : ℕ) (δ : ℝ) :
    Set.MapsTo bkSplitMult {Q | SplitSrcNo ell (δ / 2) Q}
      {Q | MainNoK (2 ^ (ell - 1)) δ Q} := by
  intro Q hQ
  change SplitSrcNo ell (δ / 2) Q at hQ
  have hsize : (bkSplitMult Q).sA = 2 ^ (ell - 1) ∧
      (bkSplitMult Q).sB = 2 ^ (ell - 1) := by
    rw [bkSplitMult_eq hQ.1]
    exact ⟨hQ.1.2.2.1, hQ.1.2.2.1⟩
  obtain ⟨hU, hc⟩ := bkSplitMult_no hQ
  exact ⟨hsize.1, hsize.2, hU, fun c => by linarith [hc c]⟩

/-- The split is a Frontier deterministic reduction to the alphabet-pinned game promise. -/
theorem bkSplitMult_polyTimeReducible (ell : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (target : PromiseProblem MultWeightedGame)
    (hy : target.yes = {Q | MainYesK (2 ^ (ell - 1)) δ Q})
    (hn : target.no = {Q | MainNoK (2 ^ (ell - 1)) δ Q}) :
    ∃ source : PromiseProblem MultWeightedGame,
      source.yes = {Q | SplitSrcYes ell (δ / 2) Q} ∧
      source.no = {Q | SplitSrcNo ell (δ / 2) Q} ∧
      PromiseProblem.PolyTimeReducible multWeightedGameEncoding.embedding
        multWeightedGameEncoding.embedding source target := by
  have hY := bkSplitMult_mapsTo_mainYes ell δ hδ
  have hN := bkSplitMult_mapsTo_mainNo ell δ
  rw [← hy] at hY
  rw [← hn] at hN
  let source : PromiseProblem MultWeightedGame :=
    ⟨{Q | SplitSrcYes ell (δ / 2) Q}, {Q | SplitSrcNo ell (δ / 2) Q},
      Set.disjoint_left.mpr fun _ hyes hno => Set.disjoint_left.mp target.disjoint (hY hyes) (hN hno)⟩
  exact ⟨source, rfl, rfl, bkSplitMult, bkSplitMult_computableInPolyTime, hY, hN⟩

/-- Prepend the verified split to a Frontier randomized reduction from the weighted-game
promise. In particular this composes with the AKS and sparsification stages. -/
theorem bkSplitMult_then_rpReducible {T : Type} {enc : T ↪ List Bool}
    (ell : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    {middle : PromiseProblem MultWeightedGame} {target : PromiseProblem T}
    (hy : middle.yes = {Q | MainYesK (2 ^ (ell - 1)) δ Q})
    (hn : middle.no = {Q | MainNoK (2 ^ (ell - 1)) δ Q})
    (hred : PromiseProblem.RPReducible multWeightedGameEncoding.embedding enc middle target) :
    ∃ source : PromiseProblem MultWeightedGame,
      source.yes = {Q | SplitSrcYes ell (δ / 2) Q} ∧
      source.no = {Q | SplitSrcNo ell (δ / 2) Q} ∧
      PromiseProblem.RPReducible multWeightedGameEncoding.embedding enc source target := by
  obtain ⟨source, hY, hN, hs⟩ := bkSplitMult_polyTimeReducible ell δ hδ middle hy hn
  exact ⟨source, hY, hN, hs.trans_rpReducibleWithError hred⟩

/-- The alphabet-pinned Unique Games promise used in Theorem 1.2. -/
def mainGapK (L : ℕ) (δ : ℝ) (hδ : δ < 1 / 4) : PromiseProblem MultWeightedGame where
  yes := {Q | MainYesK L δ Q}
  no := {Q | MainNoK L δ Q}
  disjoint := Set.disjoint_left.mpr fun Q hY hN => by
    obtain ⟨_, _, _, c, hc⟩ := hY
    have hv := hN.2.2.2 c
    have hstrong := WeightedGame.strongValue_le_value c
    linarith

/-- Bhangale–Khot Theorem 1.2 as a deterministic Frontier promise reduction. -/
theorem mainTheoremPolyK_frontier (s : ℝ) (hs : s < 1) (δ : ℝ)
    (hδ : 0 < δ) (hsep : δ < 1 / 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, 0 < L ∧ ∃ source : PromiseProblem BundledThreeLin,
      source.yes = {I | Gap3LinYes ε I} ∧ source.no = {I | Gap3LinNo s I} ∧
      PromiseProblem.PolyTimeReducible bundledThreeLinEncoding.embedding
        multWeightedGameEncoding.embedding source (mainGapK L δ hsep) := by
  obtain ⟨ε, hε, ell, hemit⟩ := FE.foldedEmitterGap_frontier s hs (δ / 2) (by linarith)
  let L := 2 ^ (ell - 1)
  obtain ⟨middle, hy, hn, hsplit⟩ :=
    bkSplitMult_polyTimeReducible ell δ hδ.le (mainGapK L δ hsep) rfl rfl
  obtain ⟨source, hY, hN, hred⟩ := hemit middle hy hn
  exact ⟨ε, hε, L, by positivity, source, hY, hN, hred.trans hsplit⟩

end Hardness.BhangaleKhot.Poly.Apps
