import Hardness.BhangaleKhot.Sparsify.FrontierGraph
import Hardness.BhangaleKhot.Sparsify.Sound
import CslibFrontier.Computability.Complexity.Classes.Promise.Randomized

namespace Hardness.BhangaleKhot.Sparsify

open Cslib Cslib.Complexity Cslib.Probability
open UniqueGames.DKKMS BhangaleKhot.Poly.Apps

/-- Run the graph writer with the computed number of independent fair bits. -/
noncomputable def frontierSparsifyProgram (P : Params) (T : WeightedTupleInstance) :
    ProbComp BundledGraph :=
  sparsifyOut P T <$> BitString.sampleList (nCoins P T)

theorem frontierSparsifyProgram_isPPTOn (P : Params) :
    IsPPTOn weightedTupleEncoding.embedding bundledGraphEncoding.embedding
      (frontierSparsifyProgram P) := by
  unfold frontierSparsifyProgram
  exact IsPPTOn.of_seeded (count := nCoins P)
    (f := fun p : WeightedTupleInstance × List Bool => sparsifyOut P p.1 p.2)
    (nCoins_computableInPolyTime P) (sparsifyOut_computableInPolyTime P)

/-- The probability of an encoded graph event is the same coin count used in the
sparsification analysis. -/
theorem frontierSparsifyProgram_event (P : Params) (T : WeightedTupleInstance)
    (S : Set BundledGraph) :
    ((ProbComp.eval (frontierSparsifyProgram P T)).toOuterMeasure S).toReal =
      probBits (nCoins P T) (fun ρ => sparsifyOut P T ρ ∈ S) := by
  classical
  rw [frontierSparsifyProgram, ProbComp.eval_map, BitString.eval_sampleList,
    BitString.toOuterMeasure_map_uniformList_toReal]
  simp [probBits, probU_eq]

/-- The bounded-degree independent-set promise with strictly separated density thresholds. -/
def boundedDegreeISGap (D : ℕ) (a b : ℝ) (hgap : b < a) : PromiseProblem BundledGraph where
  yes := {G | ISDegYes D a G}
  no := {G | ISDegNo D b G}
  disjoint := by
    rw [Set.disjoint_left]
    rintro G ⟨_, _, S, hS, hyes⟩ ⟨_, _, hno⟩
    obtain ⟨e, _⟩ := G.edges_nonempty
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hgap (by exact_mod_cast e.1.isLt.pos)))
      (hyes.trans (hno S hS))

theorem sparsifyOut_yes (P : Params) {a : ℝ} {T : WeightedTupleInstance}
    (hR : 8 ≤ P.R) (hD : 1 ≤ P.Dmax) (hT : IndepWeightYes a T) (ρ : List Bool) :
    ISDegYes P.Dmax (a * (1 - 3 / P.R)) (sparsifyOut P T ρ) := by
  obtain ⟨hk, S, hS, hw⟩ := hT
  simp only [sparsifyOut, hk, dite_true]
  exact ⟨outGraph_loopless P hk _, outGraph_maxDeg P hk _ hD,
    outGraph_yes P hk _ (by omega) hS hw⟩

theorem sparsifyOut_no (P : Params) {Γ : ℝ → ℝ} {ε κ β c₀ x₀ : ℝ}
    (hΓ : ∀ x, 0 ≤ x → x ≤ 1 → c₀ * x ^ 2 - x₀ ≤ Γ x) (hc₀ : 0 ≤ c₀)
    (hR : 8 ≤ P.R) (hβ1 : β ≤ 1) (hβR : 3 ≤ β * P.R)
    (hα : 2 * β * Real.log (Real.exp 1 / β) ≤ P.dRate * alphaS P c₀ x₀ ε κ β)
    (hdeg : Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12)
    (hκ : κ / 2 + 1 / P.R ≤ β / 2) (hD : 1 ≤ P.Dmax)
    {T : WeightedTupleInstance} (hT : FracNo Γ ε κ T) :
    2 / 3 ≤ probBits (nCoins P T) (fun ρ => ISDegNo P.Dmax (3 * β) (sparsifyOut P T ρ)) := by
  obtain ⟨hk, hden, hreg⟩ := hT
  simp only [sparsifyOut, hk, dite_true]
  rw [probBits_coins P T (fun ω => ISDegNo P.Dmax (3 * β) (outGraph P hk ω))]
  refine (sparsify_no P hk hden hreg hΓ hc₀ hR hβ1 hβR hα hdeg hκ).trans (probU_mono ?_)
  intro ω h
  exact ⟨outGraph_loopless P hk ω, outGraph_maxDeg P hk ω hD, h⟩

/-- With separated target thresholds, the same sampling analysis also gives disjoint source
promises and a Frontier one-sided randomized reduction. -/
theorem sparsify_rpReducible (P : Params) {Γ : ℝ → ℝ} {ε κ β c₀ x₀ a : ℝ}
    (hΓ : ∀ x, 0 ≤ x → x ≤ 1 → c₀ * x ^ 2 - x₀ ≤ Γ x) (hc₀ : 0 ≤ c₀)
    (hR : 8 ≤ P.R) (hβ1 : β ≤ 1) (hβR : 3 ≤ β * P.R)
    (hα : 2 * β * Real.log (Real.exp 1 / β) ≤ P.dRate * alphaS P c₀ x₀ ε κ β)
    (hdeg : Real.exp (10 * P.dRate) * (1 / 2) ^ (P.Dmax + 1) ≤ β / 12)
    (hκ : κ / 2 + 1 / P.R ≤ β / 2) (hD : 1 ≤ P.Dmax)
    (hgap : 3 * β < a * (1 - 3 / P.R)) :
    ∃ source : PromiseProblem WeightedTupleInstance,
      source.yes = {T | IndepWeightYes a T} ∧ source.no = {T | FracNo Γ ε κ T} ∧
      PromiseProblem.RPReducible weightedTupleEncoding.embedding bundledGraphEncoding.embedding
        source (boundedDegreeISGap P.Dmax _ _ hgap) := by
  let target := boundedDegreeISGap P.Dmax _ _ hgap
  have hy {T} := sparsifyOut_yes P hR hD (T := T) (a := a)
  have hn {T} := sparsifyOut_no P hΓ hc₀ hR hβ1 hβR hα hdeg hκ hD (T := T)
  let source : PromiseProblem WeightedTupleInstance :=
    ⟨{T | IndepWeightYes a T}, {T | FracNo Γ ε κ T}, Set.disjoint_left.mpr fun T hY hN => by
      have hp := hn hN
      obtain ⟨ρ, _, hρ⟩ := exists_of_probBits_pos (lt_of_lt_of_le (by norm_num) hp)
      exact Set.disjoint_left.mp target.disjoint (hy hY ρ) hρ⟩
  refine ⟨source, rfl, rfl, frontierSparsifyProgram P, frontierSparsifyProgram_isPPTOn P, ?_, ?_⟩
  · intro T hT G hG
    rw [frontierSparsifyProgram, ProbComp.eval_map, PMF.mem_support_map_iff] at hG
    obtain ⟨ρ, _, rfl⟩ := hG
    exact hy hT ρ
  · intro T hT
    rw [frontierSparsifyProgram_event]
    exact hn hT

end Hardness.BhangaleKhot.Sparsify
