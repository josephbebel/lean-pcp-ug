import Hardness.ThreeLin.FoldedEnumeration.EncodedSource
import Hardness.ThreeLin.FoldedEnumeration.Value
import Hardness.ThreeLin.FrontierSource
import PCP.Hastad.Composition.RaoGapTheorem4

/-!
# The folded 3LIN gap on encoded constraint graphs

Use the graph-game value bound, Rao repetition, and the Håstad test.
The exact equation writer realizes the same values in the raw 3LIN encoding.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

noncomputable section

local notation "𝔸" => SelectedAlphabet

theorem rawJ_length_pos {vertices edges n R : ℕ} [NeZero R]
    (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) : 0 < (rawJ G n R).length := by
  have : Nonempty (Fin R) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne R)⟩⟩
  rw [rawJ_length]
  apply Nat.mul_pos
  · exact Fintype.card_pos
  · have hcard (A : Type) (hfin : Fintype A) (hne : Nonempty A) :
        0 < @Fintype.card A hfin := @Fintype.card_pos A hfin hne
    exact hcard (Gad n R) _ inferInstance

theorem rawOfEncodedGraph_length_pos (n R : ℕ) [NeZero R] (G : Graph RelationTable)
    (hG : G.WellFormed) : 0 < (rawOfEncodedGraph n R G).length := by
  rw [rawOfEncodedGraph_eq n R G hG]
  exact rawJ_length_pos _

/-- A graph gap of `γ` yields an outer-game gap of `γ / 3`. Choose
repetition and noise to obtain the stated completeness and soundness. -/
theorem rawJ_graphGap {vertices edges n R : ℕ} (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) (hR : 2 ≤ R)
    (houter : (1 - (γ / 3) / 2) ^
        Nat.floor (Games.Rao.raoTheorem4Alpha * (γ / 3) * (n : ℝ)) ≤ (R : ℝ)⁻¹ * δ ^ 2) :
    (G.Satisfiable → (rawJ G n R).Yes (R : ℝ)⁻¹) ∧
      (γ ≤ G.unsatVal → (rawJ G n R).No (1 / 2 + δ)) := by
  let : NeZero R := ⟨by omega⟩
  have hR₁ : (1 : NNReal) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hρ : (R : NNReal)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR₁
  have hcast : (((R : NNReal)⁻¹ : NNReal) : ℝ) = (R : ℝ)⁻¹ := by push_cast; rfl
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hρpos : 0 < (((R : NNReal)⁻¹ : NNReal) : ℝ) := by rw [hcast]; positivity
  have hρhalf : (((R : NNReal)⁻¹ : NNReal) : ℝ) ≤ 1 / 2 := by
    rw [hcast, inv_le_comm₀ hRpos (by norm_num)]
    have hRt : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hgap := PCP.Hastad.foldedMax3Lin_parallelRepeat_bitGap_correct_theorem4
    (GraphGame.game G (data G)) (n := n) (R : NNReal)⁻¹ hρ hρpos hρhalf hδ
    (show 0 < γ / 3 by positivity) (by simpa only [hcast] using houter)
  obtain ⟨hopt, τ, hτ⟩ := rawJ_opt G n R hρ
  constructor
  · intro hG
    have hy := hgap.1 (GraphGame.value_eq_one_of_satisfiable G (data G) hG)
    rw [hcast] at hy
    exact ⟨τ, hy.trans hτ⟩
  · intro hG σ
    have hE : 0 < edges := by
      by_contra h
      have hz : edges = 0 := by omega
      have hzero := G.unsatVal_le (fun _ => c0)
      simp [ConstraintGraph.unsatFrac, hz] at hzero
      linarith
    have hw := GraphGame.value_le_of_unsatVal G (data G) hE
    exact (hopt σ).trans (hgap.2 (hw.trans (by linarith)))

/-- A satisfiable encoded graph versus a well-formed graph with unsatisfiability at least `γ`. -/
def encodedGraphGap (γ : ℝ) (hγ : 0 < γ) : PromiseProblem (Graph RelationTable) where
  yes := {G | G.WellFormed ∧ (G.toGraph id).Satisfiable}
  no := {G | G.WellFormed ∧ γ ≤ (G.toGraph id).unsatVal}
  disjoint := by
    refine Set.disjoint_left.mpr fun G ⟨_, hyes⟩ ⟨_, hno⟩ => ?_
    rw [((G.toGraph id).unsatVal_eq_zero_iff).mpr hyes] at hno
    exact hγ.not_ge hno

/-- Preserve the graph promise with arbitrarily small completeness loss and
soundness arbitrarily close to one half. -/
theorem encodedGraphGap_reduces_foldedRaw {γ ε δ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hgap : 1 / 2 + δ < 1 - ε) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable) rawEncoding.embedding
      (encodedGraphGap γ hγ) (rawThreeLinGap ε (1 / 2 + δ) hgap) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (max 2 (1 / ε))
  have hR₂ : 2 ≤ R := by
    have : (2 : ℝ) < R := (le_max_left _ _).trans_lt hR
    exact_mod_cast this.le
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRε : (R : ℝ)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ hRpos hε]
    rw [← one_div]
    exact ((le_max_right _ _).trans_lt hR).le
  obtain ⟨n, hn⟩ := PCP.Hastad.exists_raoTheorem4_repetition_count_for_hastad_outer
    (show 0 < γ / 3 by positivity) (show γ / 3 ≤ 1 by linarith)
    (show 0 < (R : ℝ)⁻¹ by positivity) hδ
  refine ⟨rawOfEncodedGraph n R, rawOfEncodedGraph_computableInPolyTime n R,
    fun G ⟨hG, hyes⟩ => ?_, fun G ⟨hG, hno⟩ => ?_⟩
  · change (rawOfEncodedGraph n R G).Yes ε
    rw [rawOfEncodedGraph_eq n R G hG]
    obtain ⟨σ, hσ⟩ := (rawJ_graphGap (G.toFiniteGraph id hG) hγ hδ.le hR₂ hn).1
      ((G.satisfiable_toFiniteGraph_iff id hG).mpr hyes)
    exact ⟨σ, (show 1 - ε ≤ 1 - (R : ℝ)⁻¹ by linarith).trans hσ⟩
  · change (rawOfEncodedGraph n R G).No (1 / 2 + δ)
    rw [rawOfEncodedGraph_eq n R G hG]
    apply (rawJ_graphGap (G.toFiniteGraph id hG) hγ hδ.le hR₂ hn).2
    rwa [G.unsatVal_toFiniteGraph id hG]

end

end Hardness.ThreeLin.FoldedEnumeration
