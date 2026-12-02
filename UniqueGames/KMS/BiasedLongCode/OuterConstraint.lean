import UniqueGames.KMS.BiasedLongCode.ConstraintAssembly
import UniqueGames.KMS.BiasedLongCode.OuterSelection
import Mathlib.Tactic

/-!
# KMS, Lemma B.13 on a finite family of 2-to-2 constraints

This file combines the choice of a common bias and of the set `X'` of good vertices
(`OuterSelection.exists_common_bias_friedgut_data`) with the consistency argument for one 2-to-2
constraint (`ConstraintAssembly.exists_consistent_pair_of_monotone_twoToTwo`), and applies them
to an explicit finite family of 2-to-2 constraints. This is Lemma B.13 of Khot–Minzer–Safra
(KMS), *On Independent Sets, 2-to-2 Games and Grassmann Graphs*: for every constraint with both
endpoints in `X'`, the extended juntas of the endpoints contain consistent colors. The edge
condition is stated in terms of the monotone cloud families `F x` themselves.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace OuterConstraint

open ConstraintAssembly
open OuterSelection
open FriedgutRounding
open Boolean.RussoMargulis

noncomputable section

/-- **KMS, Lemma B.13**, for every edge of a finite family of 2-to-2 constraints. Let each
`F x` be a monotone family of `p`-biased weight at least `ε/2`, with `1/4 ≤ p` and
`p + δ ≤ 1 - 1/√2`, and suppose that for each edge `e` the maps `π₁ e`, `π₂ e` are 2-to-1 and
any two members of `F e.1`, `F e.2` share a pair of elements identified by the constraint. Then
there are `k ≥ 2`, a bias `q ∈ (p, p + δ)`, a set `X'` of at least half the vertices and juntas
`J x` of size at most `k` such that every `x ∈ X'` has average sensitivity at most `2/δ` at bias
`q`, a nonempty `3/4`-threshold family and a small extended junta, and every edge with both
endpoints in `X'` has elements `s₁`, `s₂` of the two extended juntas with `π₁ e s₁ = π₂ e s₂`. -/
theorem exists_extendedJunta_consistency_on_edges
    {α : Type*} [Fintype α] [Nonempty α]
    {n t : ℕ} (p δ ε : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (edges : Finset (α × α))
    (π₁ π₂ : α × α → Fin n → Fin t)
    (hmono : ∀ x, monotoneFamily (F x))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hmass : ∀ x, ε / 2 ≤ biasedFamilyWeight n p (F x))
    (hπ₁ : ∀ e ∈ edges, ∀ g,
      (Finset.univ.filter (fun s => π₁ e s = g)).card = 2)
    (hπ₂ : ∀ e ∈ edges, ∀ g,
      (Finset.univ.filter (fun s => π₂ e s = g)).card = 2)
    (hcross : ∀ e ∈ edges, ∀ f₁ ∈ F e.1, ∀ f₂ ∈ F e.2,
      ∃ s₁, f₁ s₁ = true ∧ ∃ s₂, f₂ s₂ = true ∧
        π₁ e s₁ = π₂ e s₂) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ q ∈ Set.Ioo p (p + δ), ∃ X' : Finset α,
      ∃ J : α → Finset (Fin n),
        (X'.card : ℝ) ≥ (Fintype.card α : ℝ) / 2 ∧
        (∀ x ∈ X', averageSensitivity n q (F x) ≤ 2 / δ) ∧
        (∀ x ∈ X',
          (J x).card ≤ k ∧
          (cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)).Nonempty ∧
          ((extendedJunta n q (F x) (J x) ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
            (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ) ∧
        (∀ e ∈ edges, e.1 ∈ X' → e.2 ∈ X' →
          ∃ s₁ ∈ extendedJunta n q (F e.1) (J e.1)
              ((2 : ℝ) ^ (10 * k))⁻¹,
            ∃ s₂ ∈ extendedJunta n q (F e.2) (J e.2)
                ((2 : ℝ) ^ (10 * k))⁻¹,
              π₁ e s₁ = π₂ e s₂) := by
  classical
  obtain ⟨k, hk, q, hq, X', hX'card, hlow, _, hJ⟩ :=
    OuterSelection.exists_common_bias_friedgut_data p δ ε F hmono
      hp0 hpδ hδ hε hmass
  let J : α → Finset (Fin n) := fun x =>
    if hx : x ∈ X' then Classical.choose (hJ x hx) else ∅
  have hJspec : ∀ x ∈ X',
      (J x).card ≤ k ∧
        (cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)).Nonempty ∧
        ((extendedJunta n q (F x) (J x) ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
          (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ := by
    intro x hx
    dsimp [J]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (hJ x hx)
  refine ⟨k, hk, q, hq, X', J, hX'card, hlow, hJspec, ?_⟩
  intro e he hxe₁ hxe₂
  have hq_lower : (1 : ℝ) / 4 ≤ q :=
    le_trans hpquarter hq.1.le
  have hq_upper : q ≤ 1 - 1 / Real.sqrt 2 :=
    le_trans hq.2.le hpq_upper
  obtain ⟨hJ₁card, hthreshold₁, _⟩ := hJspec e.1 hxe₁
  obtain ⟨hJ₂card, hthreshold₂, _⟩ := hJspec e.2 hxe₂
  apply exists_consistent_pair_of_monotone_twoToTwo q (π₁ e) (π₂ e)
    (hπ₁ e he) (hπ₂ e he) (F e.1) (F e.2) (J e.1) (J e.2)
    hJ₁card hJ₂card hq_lower hq_upper hk (hmono e.1) (hmono e.2)
    hthreshold₁ hthreshold₂
  intro f₁ hf₁ f₂ hf₂
  exact hcross e he f₁ hf₁ f₂ hf₂

end
end OuterConstraint
end UniqueGames.KMS
