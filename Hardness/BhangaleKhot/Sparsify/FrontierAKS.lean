import Hardness.BhangaleKhot.AKS.FrontierWriter
import Hardness.BhangaleKhot.Emitter.Frontier.Reduction
import Hardness.BhangaleKhot.Poly.FrontierSplit
import Hardness.BhangaleKhot.Sparsify.AKSCorrect
import Hardness.BhangaleKhot.Sparsify.FrontierReduction

namespace Hardness.BhangaleKhot.Sparsify

open Cslib.Complexity UniqueGames.DKKMS
open BhangaleKhot.Poly.Apps BhangaleKhot.Poly.Apps.AKS Hardness.BhangaleKhot.IndependentSet

/-- The AKS writer preserves completeness and sends low-value games to the fractional-density
and regularity promise needed by sparsification. -/
theorem aksMult_mapsTo_frac {p : ℚ} (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2) {ε : ℝ}
    (hsound : AKSSoundness p h0 h1 ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → ∀ (L : ℕ) (η : ℚ), 0 < η →
      Set.MapsTo (aksMult p η L) {Q | MainYesK L δ Q}
        {T | IndepWeightYes ((1 / 2 - δ) * p) T} ∧
      Set.MapsTo (aksMult p η L) {Q | MainNoK L δ Q}
        {T | FracNo (aksGamma p) (ε + η) (2 * η) T} := by
  obtain ⟨δ₀, hδ₀, hs⟩ := fracDense_of_AKSSoundness h0 h1 hsound
  refine ⟨δ₀, hδ₀, fun δ hδ L η hη => ⟨?_, ?_⟩⟩
  · intro Q hY
    change MainYesK L δ Q at hY
    have hShape : AKSShape p L Q := ⟨rat_param h0 h1, hY.1, hY.2.1⟩
    change IndepWeightYes _ (aksMult p η L Q)
    rw [aksMult, dite_eq_left hShape]
    exact aksCore_yes η h0 h1 hShape.1 hY
  · intro Q hN
    change MainNoK L δ Q at hN
    have hShape : AKSShape p L Q := ⟨rat_param h0 h1, hN.1, hN.2.1⟩
    change FracNo (aksGamma p) (ε + η) (2 * η) (aksMult p η L Q)
    rw [aksMult, dite_eq_left hShape]
    exact aksCore_fracNo η hShape.1 hN.1 hN.2.1 hN.2.2.1 h0 h1 hη
      (hs (Fin Q.nA) (Fin Q.nB) (Fin Q.nE) L (Q.toUG hN.1 hN.2.1 hN.2.2.1)
        fun c => (MainNoK.toUG hN c).trans hδ)

/-- The two post-processing stages of Bhangale–Khot as a Frontier reduction from weighted
unique games to bounded-degree independent set. -/
theorem aks_sparsify_rpReducible {p : ℚ} (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hsound : AKSSoundness p h0 h1 ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ : ℝ}, δ ≤ δ₀ → ∀ (L : ℕ) (η : ℚ), 0 < η →
      ∀ (P : Params) {β c₀ x₀ : ℝ},
      (∀ x, 0 ≤ x → x ≤ 1 → c₀ * x ^ 2 - x₀ ≤ aksGamma p x) →
      0 ≤ c₀ → 8 ≤ P.R → β ≤ 1 → 3 ≤ β * P.R →
      2 * β * Real.log (Real.exp 1 / β) ≤ P.dRate * alphaS P c₀ x₀ (ε + η) (2 * η) β →
      Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12 →
      2 * (η : ℝ) / 2 + 1 / P.R ≤ β / 2 → 1 ≤ P.Dmax →
      ∀ (hgap : 3 * β < ((1 / 2 - δ) * p) * (1 - 3 / P.R)),
      ∃ source : PromiseProblem MultWeightedGame,
        source.yes = {Q | MainYesK L δ Q} ∧ source.no = {Q | MainNoK L δ Q} ∧
        PromiseProblem.RPReducible multWeightedGameEncoding.embedding bundledGraphEncoding.embedding
          source (boundedDegreeISGap P.Dmax _ _ hgap) := by
  obtain ⟨δ₀, hδ₀, haks⟩ := aksMult_mapsTo_frac h0 h1 hsound
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ L η hη P β c₀ x₀ hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD hgap
  obtain ⟨hY, hN⟩ := haks δ hδ L η hη
  obtain ⟨middle, hmy, hmn, hred⟩ :=
    sparsify_rpReducible P hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD hgap
  rw [← hmy] at hY
  rw [← hmn] at hN
  let source : PromiseProblem MultWeightedGame :=
    ⟨{Q | MainYesK L δ Q}, {Q | MainNoK L δ Q},
      Set.disjoint_left.mpr fun _ hy hn => Set.disjoint_left.mp middle.disjoint (hY hy) (hN hn)⟩
  refine ⟨source, rfl, rfl, ?_⟩
  exact (show PromiseProblem.PolyTimeReducible multWeightedGameEncoding.embedding
      weightedTupleEncoding.embedding source middle from
    ⟨aksMult p η L, aksMult_computableInPolyTime p η L, hY, hN⟩).trans_rpReducibleWithError hred

/-- Compose the split, AKS writer, and sparsification on the XOR-game promise. -/
theorem split_aks_sparsify_rpReducible {p : ℚ} (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hsound : AKSSoundness p h0 h1 ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → ∀ (ell : ℕ) (η : ℚ), 0 < η →
      ∀ (P : Params) {β c₀ x₀ : ℝ},
      (∀ x, 0 ≤ x → x ≤ 1 → c₀ * x ^ 2 - x₀ ≤ aksGamma p x) →
      0 ≤ c₀ → 8 ≤ P.R → β ≤ 1 → 3 ≤ β * P.R →
      2 * β * Real.log (Real.exp 1 / β) ≤ P.dRate * alphaS P c₀ x₀ (ε + η) (2 * η) β →
      Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12 →
      2 * (η : ℝ) / 2 + 1 / P.R ≤ β / 2 → 1 ≤ P.Dmax →
      ∀ (hgap : 3 * β < ((1 / 2 - δ) * p) * (1 - 3 / P.R)),
      ∃ source : PromiseProblem MultWeightedGame,
        source.yes = {Q | BhangaleKhot.Poly.SplitSrcYes ell (δ / 2) Q} ∧
        source.no = {Q | BhangaleKhot.Poly.SplitSrcNo ell (δ / 2) Q} ∧
        PromiseProblem.RPReducible multWeightedGameEncoding.embedding bundledGraphEncoding.embedding
          source (boundedDegreeISGap P.Dmax _ _ hgap) := by
  obtain ⟨δ₀, hδ₀, haks⟩ := aks_sparsify_rpReducible h0 h1 hsound
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδ₀' ell η hη P β c₀ x₀ hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD hgap
  obtain ⟨middle, hy, hn, hred⟩ :=
    haks hδ₀' (2 ^ (ell - 1)) η hη P hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD hgap
  exact bkSplitMult_then_rpReducible ell δ hδ hy hn hred

/-- Reduce the regular 3Lin gap to the bounded-degree independent-set gap. -/
theorem threeLin_aks_sparsify_rpReducible
    {p : ℚ} (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hsound : AKSSoundness p h0 h1 ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ (η : ℚ), 0 < η →
      ∀ (P : Params) {β c₀ x₀ : ℝ},
      (∀ x, 0 ≤ x → x ≤ 1 → c₀ * x ^ 2 - x₀ ≤ aksGamma p x) →
      0 ≤ c₀ → 8 ≤ P.R → β ≤ 1 → 3 ≤ β * P.R →
      2 * β * Real.log (Real.exp 1 / β) ≤ P.dRate * alphaS P c₀ x₀ (ε + η) (2 * η) β →
      Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12 →
      2 * (η : ℝ) / 2 + 1 / P.R ≤ β / 2 → 1 ≤ P.Dmax →
      ∀ (hgap : 3 * β < ((1 / 2 - δ) * p) * (1 - 3 / P.R)),
      ∀ s : ℝ, s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ source : PromiseProblem BundledThreeLin,
        source.yes = {I | Gap3LinYes ε₀ I} ∧ source.no = {I | Gap3LinNo s I} ∧
        PromiseProblem.RPReducible bundledThreeLinEncoding.embedding bundledGraphEncoding.embedding
          source (boundedDegreeISGap P.Dmax _ _ hgap) := by
  obtain ⟨δ₀, hδ₀, hsplit⟩ := split_aks_sparsify_rpReducible h0 h1 hsound
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδ₀' η hη P β c₀ x₀ hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD hgap s hs
  obtain ⟨ε₀, hε₀, ell, hemit⟩ :=
    BhangaleKhot.Poly.FE.foldedEmitterGap_frontier s hs (δ / 2) (by linarith)
  obtain ⟨middle, hy, hn, hrp⟩ :=
    hsplit hδ.le hδ₀' ell η hη P hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD hgap
  obtain ⟨source, hY, hN, hred⟩ := hemit middle hy hn
  exact ⟨ε₀, hε₀, source, hY, hN, hred.trans_rpReducibleWithError hrp⟩

end Hardness.BhangaleKhot.Sparsify
