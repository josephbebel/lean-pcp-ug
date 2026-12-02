import UniqueGames.KMS.BiasedLongCode.OuterConstraint
import UniqueGames.KMS.Transitive.Family
import Mathlib.Tactic

/-!
# KMS: the global list colouring

This file assembles the list colouring of the soundness analysis of Khot–Minzer–Safra (the
reduction from 2-to-2 Games to Independent Set via the Biased Long Code). Given monotone cloud
families forming a maximal independent family, the extended juntas of the families form a
`(j, δ)` colouring (`AtMostJDeltaColoring`): the 2-to-2 clause comes from
`exists_consistent_pair_of_monotone_twoToTwo`, and the 1-to-1 clause from the fact that the
families and juntas are transported along 1-to-1 edges.
`exists_atMostJDeltaColoring_of_outer_selection_of_independentFamily` starts from an arbitrary
independent family, as the paper does, and extends it to a maximal one first.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace GlobalColoring

open ConstraintAssembly
open FriedgutRounding
open Boolean.RussoMargulis
open TransitiveColoring
open TransitiveFamily
open TransitiveGame

noncomputable section

/-- The at-most-`j` form of the paper's list-valued `(j,δ)` colouring: `X` contains at least a
`δ` fraction of the vertices, every list `A x` for `x ∈ X` has at most `j` elements, the lists
of the endpoints of every 2-to-2 edge inside `X` contain labels with the same projection, and
the lists are transported by the permutation of every 1-to-1 edge inside `X`. -/
def AtMostJDeltaColoring
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t : ℕ} (G : Game α n t) (X : Finset α)
    (A : α → Finset (Fin n)) (j : ℕ) (δ : ℝ) : Prop :=
  (δ * (Fintype.card α : ℝ) ≤ (X.card : ℝ)) ∧
    (∀ x ∈ X, (A x).card ≤ j) ∧
    (∀ u ∈ X, ∀ v ∈ X, ∀ π₁ π₂,
      G.edge u v = some (.twoToTwo π₁ π₂) →
        ∃ a ∈ A u, ∃ b ∈ A v, π₁ a = π₂ b) ∧
    (∀ u ∈ X, ∀ v ∈ X, ∀ σ,
      G.edge u v = some (.oneToOne σ) →
        ∀ a, a ∈ A u ↔ σ a ∈ A v)

/-- The exact form of the paper's `(j,δ)` colouring: as `AtMostJDeltaColoring`, but every list
`A x` for `x ∈ X` has exactly `j` elements. -/
def JDeltaColoring
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t : ℕ} (G : Game α n t) (X : Finset α)
    (A : α → Finset (Fin n)) (j : ℕ) (δ : ℝ) : Prop :=
  (δ * (Fintype.card α : ℝ) ≤ (X.card : ℝ)) ∧
    (∀ x ∈ X, (A x).card = j) ∧
    (∀ u ∈ X, ∀ v ∈ X, ∀ π₁ π₂,
      G.edge u v = some (.twoToTwo π₁ π₂) →
        ∃ a ∈ A u, ∃ b ∈ A v, π₁ a = π₂ b) ∧
    (∀ u ∈ X, ∀ v ∈ X, ∀ σ,
      G.edge u v = some (.oneToOne σ) →
        ∀ a, a ∈ A u ↔ σ a ∈ A v)

/-- The extended juntas form an at-most-`j` `(j,δ)` colouring, given juntas `J x` of size at most
`k` with nonempty `3/4`-threshold families that are transported along 1-to-1 edges, extended
juntas of size at most `j`, and a maximal independent family of monotone families. -/
theorem atMostJDeltaColoring_of_transported_juntas
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (X : Finset α) (F : α → Finset (Boolean.BooleanCube n))
    (J : α → Finset (Fin n)) (q : ℝ) (k j : ℕ) (δ : ℝ)
    (hdensity : δ * (Fintype.card α : ℝ) ≤ (X.card : ℝ))
    (hk : 2 ≤ k)
    (hJcard : ∀ x ∈ X, (J x).card ≤ k)
    (hthreshold : ∀ x ∈ X,
      (cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)).Nonempty)
    (hEJcard : ∀ x ∈ X,
      ((extendedJunta n q (F x) (J x) ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
        (j : ℝ))
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ 1 - 1 / Real.sqrt 2)
    (hmono : ∀ x, monotoneFamily (F x))
    (hmax : maximalIndependentFamily G F)
    (hJtransport : ∀ u ∈ X, ∀ v ∈ X, ∀ σ,
      G.edge u v = some (.oneToOne σ) →
        J v = (J u).image σ) :
    AtMostJDeltaColoring G X
      (fun x => extendedJunta n q (F x) (J x) ((2 : ℝ) ^ (10 * k))⁻¹)
      j δ := by
  classical
  have hcross : ∀ u v π₁ π₂,
      G.edge u v = some (.twoToTwo π₁ π₂) →
      ∀ f₁ ∈ F u, ∀ f₂ ∈ F v,
        ∃ s₁, f₁ s₁ = true ∧ ∃ s₂, f₂ s₂ = true ∧
          π₁ s₁ = π₂ s₂ := by
    intro u v π₁ π₂ hedge f₁ hf₁ f₂ hf₂
    simpa [cloudCompatible, accepts] using
      hmax.1 hedge f₁ hf₁ f₂ hf₂
  refine ⟨hdensity, ?_, ?_, ?_⟩
  · intro x hx
    exact_mod_cast hEJcard x hx
  · intro u hu v hv π₁ π₂ hedge
    have hvalid : isTwoToOne π₁ ∧ isTwoToOne π₂ := by
      simpa [validConstraint] using G.valid_edge hedge
    obtain ⟨hπ₁, hπ₂⟩ := hvalid
    have hJ₁card := hJcard u hu
    have hthreshold₁ := hthreshold u hu
    have hJ₂card := hJcard v hv
    have hthreshold₂ := hthreshold v hv
    obtain ⟨s₁, hs₁, s₂, hs₂, hproj⟩ :=
      exists_consistent_pair_of_monotone_twoToTwo q π₁ π₂
        hπ₁ hπ₂ (F u) (F v) (J u) (J v)
        hJ₁card hJ₂card hq_lower hq_upper hk
        (hmono u) (hmono v) hthreshold₁ hthreshold₂ (by
          intro f₁ hf₁ f₂ hf₂
          exact hcross u v π₁ π₂ hedge f₁ hf₁ f₂ hf₂)
    exact ⟨s₁, hs₁, s₂, hs₂, hproj⟩
  · intro u hu v hv σ hedge a
    have hF := family_eq_permute_of_oneToOne G F hmax hedge
    have hJ := hJtransport u hu v hv σ hedge
    change a ∈ extendedJunta n q (F u) (J u) ((2 : ℝ) ^ (10 * k))⁻¹ ↔
      σ a ∈ extendedJunta n q (F v) (J v) ((2 : ℝ) ^ (10 * k))⁻¹
    rw [hF, hJ, extendedJunta_perm_image_eq]
    constructor
    · intro ha
      exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    · intro ha
      obtain ⟨a', ha', haa'⟩ := Finset.mem_image.mp ha
      exact (σ.injective haa').symm ▸ ha'

/-- The colouring of `atMostJDeltaColoring_of_transported_juntas`, with the juntas chosen
classwise so that they are transported along 1-to-1 edges. -/
theorem exists_atMostJDeltaColoring_of_classwise_data
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (X : Finset α) (F : α → Finset (Boolean.BooleanCube n))
    (q : ℝ) (k j : ℕ) (δ : ℝ)
    (hdensity : δ * (Fintype.card α : ℝ) ≤ (X.card : ℝ))
    (hk : 2 ≤ k)
    (htrace : ∀ x ∈ X, ∃ J : Finset (Fin n), ∃ a : Boolean.BooleanCube n,
      J.card ≤ k ∧
      a ∈ cubeThresholdFamily n J q (F x) (3 / 4 : ℝ) ∧
      ((extendedJunta n q (F x) J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
        (j : ℝ))
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ 1 - 1 / Real.sqrt 2)
    (hmono : ∀ x, monotoneFamily (F x))
    (hmax : maximalIndependentFamily G F) :
    ∃ J : α → Finset (Fin n),
      AtMostJDeltaColoring G X
        (fun x => extendedJunta n q (F x) (J x)
          ((2 : ℝ) ^ (10 * k))⁻¹)
        j δ := by
  obtain ⟨J, hJdata, hJtransport⟩ :=
    exists_classwise_transported_focus G X F hmax q k j
      ((2 : ℝ) ^ (10 * k))⁻¹ htrace
  have hJcard : ∀ x ∈ X, (J x).card ≤ k := by
    intro x hx
    exact (hJdata x hx).1
  have hthreshold : ∀ x ∈ X,
      (cubeThresholdFamily n (J x) q (F x) (3 / 4 : ℝ)).Nonempty := by
    intro x hx
    exact (hJdata x hx).2.1
  have hEJcard : ∀ x ∈ X,
      ((extendedJunta n q (F x) (J x)
        ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤ (j : ℝ) := by
    intro x hx
    exact (hJdata x hx).2.2
  refine ⟨J, ?_⟩
  exact atMostJDeltaColoring_of_transported_juntas G X F J q k j δ
    hdensity hk hJcard hthreshold hEJcard hq_lower hq_upper hmono hmax
    hJtransport

/-- From a maximal independent family of monotone families of `p`-biased weight at least `ε / 2`,
there are `k ≥ 2`, a bias `q ∈ (p, p + δ)`, a set `X'`, a list size `j` and juntas `J` whose
extended juntas form an at-most-`j` `(j,δ)` colouring on `X'`. -/
theorem exists_atMostJDeltaColoring_of_outer_selection
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ)
    (F : α → Finset (Boolean.BooleanCube n))
    (hmono : ∀ x, monotoneFamily (F x))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hmass : ∀ x, ε / 2 ≤ biasedFamilyWeight n p (F x))
    (hδhalf : δ ≤ (1 : ℝ) / 2)
    (hmax : maximalIndependentFamily G F) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ q ∈ Set.Ioo p (p + δ), ∃ X' : Finset α,
      ∃ j : ℕ, ∃ J : α → Finset (Fin n),
        AtMostJDeltaColoring G X'
          (fun x => extendedJunta n q (F x) (J x)
            ((2 : ℝ) ^ (10 * k))⁻¹)
          j δ := by
  obtain ⟨k, hk, q, hq, X', hX'card, _, _, htrace⟩ :=
    OuterSelection.exists_common_bias_friedgut_data p δ ε F hmono
      hp0 hpδ hδ hε hmass
  have hdensity : δ * (Fintype.card α : ℝ) ≤ (X'.card : ℝ) := by
    calc
      δ * (Fintype.card α : ℝ) ≤
          (1 / 2 : ℝ) * (Fintype.card α : ℝ) := by
        exact mul_le_mul_of_nonneg_right hδhalf (by positivity)
      _ ≤ (X'.card : ℝ) := by
        simpa [div_eq_mul_inv, mul_comm] using hX'card
  let j : ℕ := Nat.ceil ((k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ)
  have htrace' : ∀ x ∈ X', ∃ J : Finset (Fin n), ∃ a : Boolean.BooleanCube n,
      J.card ≤ k ∧
      a ∈ cubeThresholdFamily n J q (F x) (3 / 4 : ℝ) ∧
      ((extendedJunta n q (F x) J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
        (j : ℝ) := by
    intro x hx
    obtain ⟨J, hJcard, hthreshold, hEJcard⟩ := htrace x hx
    obtain ⟨a, ha⟩ := hthreshold
    refine ⟨J, a, hJcard, ha, ?_⟩
    calc
      ((extendedJunta n q (F x) J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
          (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ := hEJcard
      _ ≤ (j : ℝ) := by
        dsimp [j]
        exact Nat.le_ceil _
  have hq_lower : (1 : ℝ) / 4 ≤ q :=
    le_trans hpquarter hq.1.le
  have hq_upper : q ≤ 1 - 1 / Real.sqrt 2 :=
    le_trans hq.2.le hpq_upper
  obtain ⟨J, hcolor⟩ :=
    exists_atMostJDeltaColoring_of_classwise_data G X' F q k j δ
      hdensity hk htrace' hq_lower hq_upper hmono hmax
  exact ⟨k, hk, q, hq, X', j, J, hcolor⟩

/-- The colouring theorem starting from an independent family, as in the paper: `F₀` is first
extended to a maximal independent family `F ⊇ F₀`, whose extended juntas then form an
at-most-`j` `(j,δ)` colouring as in `exists_atMostJDeltaColoring_of_outer_selection`. -/
theorem exists_atMostJDeltaColoring_of_outer_selection_of_independentFamily
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ)
    (F₀ : α → Finset (Boolean.BooleanCube n))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hmass : ∀ x, ε / 2 ≤ biasedFamilyWeight n p (F₀ x))
    (hδhalf : δ ≤ (1 : ℝ) / 2)
    (hF₀ : independentFamily G F₀) :
    ∃ F : α → Finset (Boolean.BooleanCube n),
      maximalIndependentFamily G F ∧
        (∀ x, F₀ x ⊆ F x) ∧
        ∃ k : ℕ, 2 ≤ k ∧ ∃ q ∈ Set.Ioo p (p + δ), ∃ X' : Finset α,
          ∃ j : ℕ, ∃ J : α → Finset (Fin n),
            AtMostJDeltaColoring G X'
              (fun x => extendedJunta n q (F x) (J x)
                ((2 : ℝ) ^ (10 * k))⁻¹)
              j δ := by
  obtain ⟨F, hmax, hF₀sub, hmono⟩ :=
    exists_maximalIndependentFamily_of_independentFamily G F₀ hF₀
  have hp1 : p ≤ 1 := by
    linarith
  have hmass' : ∀ x, ε / 2 ≤ biasedFamilyWeight n p (F x) := by
    intro x
    have hweight : biasedFamilyWeight n p (F₀ x) ≤ biasedFamilyWeight n p (F x) := by
      unfold biasedFamilyWeight
      apply Finset.sum_le_sum
      intro y _
      by_cases hy₀ : y ∈ F₀ x
      · have hyF : y ∈ F x := hF₀sub x hy₀
        simp [familyIndicator, hy₀, hyF]
      · by_cases hyF : y ∈ F x
        · have hnonneg : 0 ≤ Boolean.MultilinearPoly.cubeWeight n p y := by
            unfold Boolean.MultilinearPoly.cubeWeight
            apply Finset.prod_nonneg
            intro i _
            split_ifs
            · exact hp0
            · exact sub_nonneg.mpr hp1
          simp [familyIndicator, hy₀, hyF, hnonneg]
        · simp [familyIndicator, hy₀, hyF]
    exact (hmass x).trans hweight
  obtain ⟨k, hk, q, hq, X', j, J, hcolor⟩ :=
    exists_atMostJDeltaColoring_of_outer_selection G p δ ε F
      hmono hp0 hpδ hpquarter hpq_upper hδ hε hmass' (hδhalf) hmax
  exact ⟨F, hmax, hF₀sub, k, hk, q, hq, X', j, J, hcolor⟩

end
end GlobalColoring
end UniqueGames.KMS
