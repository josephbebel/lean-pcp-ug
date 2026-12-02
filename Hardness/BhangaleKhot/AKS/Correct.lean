import Hardness.BhangaleKhot.AKS.Bridge
import Hardness.BhangaleKhot.AKS.Soundness

namespace Hardness.BhangaleKhot.Poly.Apps.AKS

open UniqueGames.DKKMS BhangaleKhot BhangaleKhot.Poly BhangaleKhot.Poly.Apps
  Hardness.BhangaleKhot.IndependentSet

/-- Target YES: an independent set of weight `≥ (½ − δ) p`. -/
def AKSYes (p δ : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = 2, ∃ S : Finset (Fin T.nV),
    (T.toWGraph hk).IsIndependent S ∧ (1 / 2 - δ) * p ≤ (T.toWGraph hk).vertexWeight S

/-- Target NO: `(β, Γ_ρ(β) − ε − η)`-dense for every `β ∈ [0, 1]`. -/
def AKSNo (p ε η : ℝ) (T : WeightedTupleInstance) : Prop :=
  ∃ hk : T.k = 2, ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
    (T.toWGraph hk).IsDense β (aksGamma p β - ε - η)

theorem rat_param {p : ℚ} (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2) : 0 ≤ p ∧ p ≤ 1 / 2 := by
  constructor
  · exact_mod_cast h0
  · have : ((p : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by simpa using h1
    exact_mod_cast this

/-- **Completeness of the encoded step**: a `MainYesK L δ` game gives an encoded AKS instance
satisfying `AKSYes p δ`. -/
theorem aksCore_yes {p : ℚ} (η : ℚ) {L : ℕ} {δ : ℝ} (h0 : (0 : ℝ) ≤ p) (h1 : (p : ℝ) ≤ 1 / 2)
    {Q : MultWeightedGame} (hp : 0 ≤ p ∧ p ≤ 1 / 2) (hY : MainYesK L δ Q) :
    AKSYes p δ (aksCore p η L Q hp) := by
  obtain ⟨c, hc⟩ := MainYesK.toUG hY
  obtain ⟨I, hI, hw⟩ := aks_completeness (Q.toUG hY.1 hY.2.1 hY.2.2.1) h0 h1 c hc
  refine ⟨rfl, I.map (vEquiv Q L).toEmbedding,
    isIndependent_map η hp hY.1 hY.2.1 hY.2.2.1 h0 h1 hI, ?_⟩
  rw [vertexWeight_map η hp hY.1 hY.2.1 hY.2.2.1 h0 h1]
  exact hw

/-- **Soundness of the encoded step**: if the abstract AKS graph of a `MainNoK L δ` game is
`(β, Γ_ρ(β) − ε)`-dense for all `β ∈ [0, 1]`, the encoded instance satisfies `AKSNo p ε η`
(`η > 0`). -/
theorem aksCore_no {p : ℚ} {η : ℚ} (hη : 0 < η) {L : ℕ} {δ ε : ℝ} (h0 : (0 : ℝ) ≤ p)
    (h1 : (p : ℝ) ≤ 1 / 2) {Q : MultWeightedGame} (hp : 0 ≤ p ∧ p ≤ 1 / 2) (hN : MainNoK L δ Q)
    (hdense : ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      (aksGraph (Q.toUG hN.1 hN.2.1 hN.2.2.1) h0 h1).IsDense β (aksGamma p β - ε)) :
    AKSNo p ε η (aksCore p η L Q hp) :=
  ⟨rfl, fun β hβ0 hβ1 =>
    isDense_of_abstract η hp hN.1 hN.2.1 hN.2.2.1 h0 h1 hη (hdense β hβ0 hβ1)⟩

end Hardness.BhangaleKhot.Poly.Apps.AKS
