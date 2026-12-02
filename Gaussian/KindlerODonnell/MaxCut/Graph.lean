import Gaussian.KindlerODonnell.MaxCut.Mist

/-!
# The KKMO Max-Cut graph of a Unique Games instance

Given a weighted Unique Games instance `G : Hardness.BhangaleKhot.UGInstance A B Ed L` and
`ρ ∈ [-1, 1]`, the reduction of Khot–Kindler–Mossel–O'Donnell ([KKMO07], as used in
Kindler–O'Donnell Theorem 2.7) builds a weighted graph on `A × {0,1}^L`: pick a centre `u ∈ B`,
two edges `e₁, e₂` at `u` independently from the conditional edge distribution
(`Hardness.BhangaleKhot.IndependentSet.condWeight`), a `ρ`-correlated pair of strings `(x, y)`
(`rhoZWeight`), and connect `pull e₁ x` to `pull e₂ y`.

* `kkmoEdgeWeight`, `kkmoGraph`: the graph, built in the same way as the Austrin–Khot–Safra
  graph `Hardness.BhangaleKhot.IndependentSet.aksGraph`; its edge distribution sums to `1`.
* `cutWeight H S`: the weight of the (ordered) edges with exactly one endpoint in `S`;
  `cutWeight_add_edgeWeightWithin`: `cut(S) + w(S, S) + w(Sᶜ, Sᶜ) = 1`.
* `sum_sum_kkmoEdgeWeight`: `∑_{a ∈ P, b ∈ Q} ew(a, b)` as an expectation over `(e₁, e₂, z)`.
-/

noncomputable section

open scoped BigOperators

namespace Gaussian.KindlerODonnell.MaxCut

open Hardness.BhangaleKhot Hardness.BhangaleKhot.IndependentSet UniqueGames.DKKMS Classical

/-! ## Cuts in a weighted graph -/

section Cut

variable {V : Type*} [Fintype V]

/-- **The weight of the cut `(S, Sᶜ)`**: the edge mass with exactly one endpoint in `S`, written
as `w(S, V) + w(V, S) - 2 w(S, S)` so that it needs no decidable equality on `V`
(`cutWeight_eq` gives the form `w(S, Sᶜ) + w(Sᶜ, S)`). -/
def cutWeight (H : WGraph V) (S : Finset V) : ℝ :=
  ∑ a ∈ S, ∑ b, H.ew a b + ∑ a, ∑ b ∈ S, H.ew a b - 2 * ∑ a ∈ S, ∑ b ∈ S, H.ew a b

/-- `cut(S) = w(S, Sᶜ) + w(Sᶜ, S)`. -/
theorem cutWeight_eq [DecidableEq V] (H : WGraph V) (S : Finset V) :
    cutWeight H S = ∑ a ∈ S, ∑ b ∈ Sᶜ, H.ew a b + ∑ a ∈ Sᶜ, ∑ b ∈ S, H.ew a b := by
  unfold cutWeight
  simp only [← Finset.sum_add_sum_compl S (fun b => H.ew _ b)]
  rw [← Finset.sum_add_sum_compl S (fun a => ∑ b ∈ S, H.ew a b), Finset.sum_add_distrib]
  ring

theorem cutWeight_nonneg (H : WGraph V) (S : Finset V) : 0 ≤ cutWeight H S := by
  classical
  rw [cutWeight_eq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.ew_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.ew_nonneg _ _)

/-- `cut(S) + w(S, S) + w(Sᶜ, Sᶜ) = 1`. -/
theorem cutWeight_add_edgeWeightWithin [DecidableEq V] (H : WGraph V) (S : Finset V) :
    cutWeight H S + H.edgeWeightWithin S + H.edgeWeightWithin Sᶜ = 1 := by
  have h := H.ew_total
  rw [← Finset.sum_add_sum_compl S] at h
  simp only [← Finset.sum_add_sum_compl S (fun b => H.ew _ b)] at h
  rw [cutWeight_eq]
  unfold WGraph.edgeWeightWithin
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  linarith

theorem cutWeight_le_one (H : WGraph V) (S : Finset V) : cutWeight H S ≤ 1 := by
  classical
  have h := cutWeight_add_edgeWeightWithin H S
  have h1 : 0 ≤ H.edgeWeightWithin S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.ew_nonneg _ _
  have h2 : 0 ≤ H.edgeWeightWithin Sᶜ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.ew_nonneg _ _
  linarith

end Cut

/-! ## The KKMO graph -/

section Graph

variable {A B Ed : Type*} {L : ℕ} (G : UGInstance A B Ed L)

/-- The edge distribution of the KKMO graph as a function of the ordered pair of endpoints:
`∑_{e₁, e₂, z} [edgeEnds e₁ e₂ z = q] · condWeight e₁ e₂ · ∏ᵢ rhoPairWeight ρ (zᵢ)`. -/
def kkmoEdgeWeight (ρ : ℝ) (q : (A × (Fin L → Bool)) × (A × (Fin L → Bool))) : ℝ :=
  ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
    if edgeEnds G e₁ e₂ z = q then condWeight G e₁ e₂ * rhoZWeight ρ z else 0

theorem kkmoEdgeWeight_nonneg {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1)
    (q : (A × (Fin L → Bool)) × (A × (Fin L → Bool))) : 0 ≤ kkmoEdgeWeight G ρ q := by
  refine Finset.sum_nonneg fun e₁ h₁ => Finset.sum_nonneg fun e₂ h₂ =>
    Finset.sum_nonneg fun z _ => ?_
  split_ifs
  · exact mul_nonneg (condWeight_nonneg G e₁ e₂ h₁ h₂) (rhoZWeight_nonneg h z)
  · exact le_rfl

variable [Fintype A]

theorem sum_kkmoEdgeWeight (ρ : ℝ) :
    ∑ q, kkmoEdgeWeight G ρ q
      = ∑ e₁ ∈ G.game.edges, ∑ e₂ ∈ G.game.edges, ∑ z : Fin L → Bool × Bool,
          condWeight G e₁ e₂ * rhoZWeight ρ z := by
  unfold kkmoEdgeWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **The KKMO graph** on `A × {0,1}^L`, for `ρ ∈ [-1, 1]`.  The vertex weight of `(v, x)` is
`leftMass v · 2^{-L}` (it plays no role for cuts). -/
def kkmoGraph (ρ : ℝ) (h : -1 ≤ ρ ∧ ρ ≤ 1) : WGraph (A × (Fin L → Bool)) where
  vw := aksVertexWeight G (1 / 2)
  ew a b := kkmoEdgeWeight G ρ (a, b)
  vw_nonneg a := mul_nonneg (leftMass_nonneg _ _) (muP_nonneg (by norm_num) le_rfl _)
  ew_nonneg a b := kkmoEdgeWeight_nonneg G h _
  vw_total := by
    rw [Fintype.sum_prod_type]
    simp only [aksVertexWeight, ← Finset.mul_sum, sum_muP, mul_one]
    exact sum_leftMass G.game
  ew_total := by
    rw [← Fintype.sum_prod_type' (f := fun a b => kkmoEdgeWeight G ρ (a, b)),
      sum_kkmoEdgeWeight]
    simp only [← Finset.mul_sum, sum_rhoZWeight, mul_one]
    exact sum_condWeight G

/-- **Edge mass between two vertex sets** as an expectation over `(e₁, e₂, z)`:
`∑_{a ∈ P, b ∈ Q} ew(a, b) = E[1_P(pull e₁ x) 1_Q(pull e₂ y)]`. -/
theorem sum_sum_kkmoEdgeWeight {ρ : ℝ} (h : -1 ≤ ρ ∧ ρ ≤ 1) (P Q : Finset (A × (Fin L → Bool))) :
    ∑ a ∈ P, ∑ b ∈ Q, (kkmoGraph G ρ h).ew a b
      = ∑ t ∈ aksTriples G, condWeight G t.1 t.2.1 * rhoZWeight ρ t.2.2 *
          (edgeInd G P t.1 (fun i => (t.2.2 i).1) * edgeInd G Q t.2.1 (fun i => (t.2.2 i).2)) := by
  have hew : ∀ a b, (kkmoGraph G ρ h).ew a b = ∑ t ∈ aksTriples G,
      if edgeEnds G t.1 t.2.1 t.2.2 = (a, b) then condWeight G t.1 t.2.1 * rhoZWeight ρ t.2.2
      else 0 := by
    intro a b
    show kkmoEdgeWeight G ρ (a, b) = _
    unfold kkmoEdgeWeight aksTriples
    simp only [Finset.sum_product]
  simp only [hew]
  rw [← Finset.sum_product' (s := P) (t := Q) (f := fun a b => ∑ t ∈ aksTriples G,
    if edgeEnds G t.1 t.2.1 t.2.2 = (a, b) then condWeight G t.1 t.2.1 * rhoZWeight ρ t.2.2
    else 0), Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  unfold edgeInd edgeEnds
  simp only [Finset.mem_product]
  split_ifs <;> simp_all

end Graph

end Gaussian.KindlerODonnell.MaxCut
