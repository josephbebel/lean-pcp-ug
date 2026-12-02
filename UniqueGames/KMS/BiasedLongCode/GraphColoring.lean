import UniqueGames.KMS.BiasedLongCode.Graph
import UniqueGames.KMS.BiasedLongCode.GlobalColoring
import Mathlib.Tactic

/-!
# KMS Appendix: Biased Long Code soundness and completeness for colourings

The paper applies the Biased Long Code (BLC) soundness argument to the set of retained clouds.
This file transports `AtMostJDeltaColoring` from the game restricted to those clouds back to the
original game, and derives the soundness statement of the appendix of Khot–Minzer–Safra: a
conflict-free BLC vertex set of weight at least `ε` yields a `(j, δ)` colouring
(`exists_atMostJDeltaColoring_of_bLCIndependentSet_paper`, and its contrapositive
`weightedIndependentSetMass_lt_of_noAtMostJDeltaColoring_of_bLC`). It also connects the
`(1, 1 - δ)` colouring predicate `JDeltaColoring` to the completeness construction.
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace BiasedLongCodeGraph
open Boolean

open GlobalColoring
open FriedgutRounding
open RussoMargulis
open TransitiveFamily
open TransitiveGame

noncomputable section

/-- Extend a coloring of the retained-cloud subtype by the empty list outside
the retained cloud set. -/
def liftColoring
    {α : Type*} [DecidableEq α] {n : ℕ}
    (X : Finset α)
    (A : (x : {x : α // x ∈ X}) → Finset (Fin n)) :
    α → Finset (Fin n) :=
  fun x => if hx : x ∈ X then A ⟨x, hx⟩ else ∅

/-- Transport an at-most-list coloring from the induced finite game back to the
original game.  The support-density premise is stated at the target scale;
the paper's parameter choice supplies it from the retained-cloud density. -/
theorem atMostJDeltaColoring_of_restrictGame
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t : ℕ} (G : Game α n t) (X : Finset α)
    (Y : Finset {x : α // x ∈ X})
    (A : (x : {x : α // x ∈ X}) → Finset (Fin n))
    (j : ℕ) (δ : ℝ)
    (hdensity : δ * (Fintype.card α : ℝ) ≤
      (Y.image Subtype.val).card)
    (hcolor :
      AtMostJDeltaColoring (restrictGame G X) Y A j δ) :
    AtMostJDeltaColoring G (Y.image Subtype.val) (liftColoring X A) j δ := by
  classical
  rcases hcolor with ⟨-, hcard, htwo, hone⟩
  refine ⟨hdensity, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa [liftColoring, y.property] using hcard y hy
  · intro u hu v hv π₁ π₂ hedge
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hedge' : (restrictGame G X).edge u' v' =
        some (.twoToTwo π₁ π₂) := by
      simpa [restrictGame] using hedge
    obtain ⟨a, ha, b, hb, hab⟩ :=
      htwo u' hu' v' hv' π₁ π₂ hedge'
    refine ⟨a, ?_, b, ?_, hab⟩
    · simpa [liftColoring, u'.property] using ha
    · simpa [liftColoring, v'.property] using hb
  · intro u hu v hv σ hedge a
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hedge' : (restrictGame G X).edge u' v' =
        some (.oneToOne σ) := by
      simpa [restrictGame] using hedge
    simpa [liftColoring, u'.property, v'.property] using
      hone u' hu' v' hv' σ hedge' a

/-- BLC soundness with an explicit density parameter on the retained clouds: a conflict-free set
of weight at least `ε` yields a `(j, δ)` colouring. The parameter `δX` is the density required
on the retained-cloud subtype; the inequality `δ ≤ δX * (ε / 2)` transports that density back to
the original game. -/
theorem exists_atMostJDeltaColoring_of_bLCIndependentSet
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε δX : ℝ)
    (I : Finset (α × Boolean.BooleanCube n))
    (hp0 : 0 ≤ p) (hpδX : p + δX ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upperX : p + δX ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hδX : 0 < δX) (hδXhalf : δX ≤ (1 : ℝ) / 2)
    (hscale : δ ≤ δX * (ε / 2))
    (hweight : ε ≤ weightedIndependentSetMass p I)
    (hI : independentSet G I) :
    ∃ Y : Finset α, ∃ j : ℕ, ∃ A : α → Finset (Fin n),
      AtMostJDeltaColoring G Y A j δ := by
  have hp1 : p ≤ 1 := by
    linarith
  obtain ⟨X, hXdensity, hXmass⟩ :=
    exists_large_cloud_subset_of_weight p ε I hp0 hp1 hε.le hweight
  have hX_nonempty : X.Nonempty := by
    by_contra hXempty
    have hXcard : X.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hXempty]
      simp
    rw [hXcard] at hXdensity
    have hαpos : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
    nlinarith
  let : Nonempty {x : α // x ∈ X} := by
    obtain ⟨x, hx⟩ := hX_nonempty
    exact ⟨⟨x, hx⟩⟩
  let F₀ : {x : α // x ∈ X} → Finset (Boolean.BooleanCube n) :=
    fun x => fiberFamily I x.1
  have hF₀ : independentFamily (restrictGame G X) F₀ := by
    simpa [F₀] using independentFamily_restrict_of_independentSet G X I hI
  have hmass₀ : ∀ x : {x : α // x ∈ X},
      ε / 2 ≤ RussoMargulis.biasedFamilyWeight n p (F₀ x) := by
    intro x
    simpa [F₀] using hXmass x.1 x.property
  obtain ⟨F, -, -, k, hk, q, hq, Y, j, J, hcolor⟩ :=
    GlobalColoring.exists_atMostJDeltaColoring_of_outer_selection_of_independentFamily
      (restrictGame G X) p δX ε F₀ hp0 hpδX hpquarter hpq_upperX
      hδX hε hmass₀ hδXhalf hF₀
  have hYcard : (Y.image Subtype.val).card = Y.card := by
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hYdensity : δ * (Fintype.card α : ℝ) ≤
      (Y.image Subtype.val).card := by
    rw [hYcard]
    calc
      δ * (Fintype.card α : ℝ) ≤
          δX * (ε / 2) * (Fintype.card α : ℝ) := by
            exact mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = δX * ((ε / 2) * (Fintype.card α : ℝ)) := by ring
      _ ≤ δX * (X.card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hXdensity hδX.le
      _ = δX * (Fintype.card {x : α // x ∈ X} : ℝ) := by
        simp
      _ ≤ Y.card := hcolor.1
  let A : α → Finset (Fin n) :=
    liftColoring X (fun x => extendedJunta n q (F x) (J x)
      ((2 : ℝ) ^ (10 * k))⁻¹)
  have hsubcardle :
      (Fintype.card {x : α // x ∈ X} : ℝ) ≤ (Fintype.card α : ℝ) := by
    have hcardnat : Fintype.card {x : α // x ∈ X} = X.card := by
      simp
    rw [hcardnat]
    exact_mod_cast Finset.card_le_univ X
  have hdensity_sub : δ * (Fintype.card {x : α // x ∈ X} : ℝ) ≤
      Y.card := by
    calc
      δ * (Fintype.card {x : α // x ∈ X} : ℝ) ≤
          δ * (Fintype.card α : ℝ) :=
        mul_le_mul_of_nonneg_left hsubcardle hδ.le
      _ ≤ (Y.image Subtype.val).card := hYdensity
      _ = Y.card := by exact_mod_cast hYcard
  have hcolor' :
      AtMostJDeltaColoring (restrictGame G X) Y
        (fun x => extendedJunta n q (F x) (J x)
          ((2 : ℝ) ^ (10 * k))⁻¹) j δ := by
    rcases hcolor with ⟨-, hcard, htwo, hone⟩
    exact ⟨hdensity_sub, hcard, htwo, hone⟩
  have hA := atMostJDeltaColoring_of_restrictGame G X Y
    (fun x => extendedJunta n q (F x) (J x)
      ((2 : ℝ) ^ (10 * k))⁻¹) j δ hYdensity hcolor'
  exact ⟨Y.image Subtype.val, j, A, by simpa [A] using hA⟩

/-! `exists_atMostJDeltaColoring_of_bLCIndependentSet` takes the density parameter on the retained
clouds as an input. The paper's soundness argument instead keeps the Russo–Margulis interval at
the original `δ` and uses the stronger bound that the selected clouds make up at least half of the
retained clouds. -/

/-- The BLC soundness step as in the paper: a conflict-free set of weight at least `ε` yields, for
some `2 ≤ k ≤ uniformFriedgutK δ ε`, a `(j, δ)` colouring with lists of size at most
`⌈k + 2 · 2^(10k) / δ⌉`. The hypothesis `δ ≤ ε / 4` accounts for the density loss from the
independent-set average to the retained cloud set and then to the low-sensitivity set. -/
theorem exists_atMostJDeltaColoring_of_bLCIndependentSet_paper
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ)
    (I : Finset (α × Boolean.BooleanCube n))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : δ ≤ ε / 4)
    (hweight : ε ≤ weightedIndependentSetMass p I)
    (hI : independentSet G I) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ OuterSelection.uniformFriedgutK δ ε ∧
      ∃ Y : Finset α, ∃ A : α → Finset (Fin n),
      AtMostJDeltaColoring G Y A
        (Nat.ceil ((k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ)) δ := by
  have hp1 : p ≤ 1 := by
    linarith
  obtain ⟨X, hXdensity, hXmass⟩ :=
    exists_large_cloud_subset_of_weight p ε I hp0 hp1 hε.le hweight
  have hX_nonempty : X.Nonempty := by
    by_contra hXempty
    have hXcard : X.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty.mp hXempty]
      simp
    rw [hXcard] at hXdensity
    have hαpos : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
    nlinarith
  let : Nonempty {x : α // x ∈ X} := by
    obtain ⟨x, hx⟩ := hX_nonempty
    exact ⟨⟨x, hx⟩⟩
  let F₀ : {x : α // x ∈ X} → Finset (Boolean.BooleanCube n) :=
    fun x => fiberFamily I x.1
  have hF₀ : independentFamily (restrictGame G X) F₀ := by
    simpa [F₀] using independentFamily_restrict_of_independentSet G X I hI
  obtain ⟨F, hmax, hFsub, hmono⟩ :=
    exists_maximalIndependentFamily_of_independentFamily
      (restrictGame G X) F₀ hF₀
  have hmass : ∀ x : {x : α // x ∈ X},
      ε / 2 ≤ RussoMargulis.biasedFamilyWeight n p (F x) := by
    intro x
    have hweight :
        RussoMargulis.biasedFamilyWeight n p (F₀ x) ≤
          RussoMargulis.biasedFamilyWeight n p (F x) := by
      unfold RussoMargulis.biasedFamilyWeight
      apply Finset.sum_le_sum
      intro y hy
      clear hy
      by_cases hy₀ : y ∈ F₀ x
      · have hyF : y ∈ F x := hFsub x hy₀
        simp [RussoMargulis.familyIndicator, hy₀, hyF]
      · by_cases hyF : y ∈ F x
        · have hnonneg : 0 ≤ Boolean.MultilinearPoly.cubeWeight n p y := by
            unfold Boolean.MultilinearPoly.cubeWeight
            apply Finset.prod_nonneg
            intro i hi
            clear hi
            split_ifs
            · exact hp0
            · exact sub_nonneg.mpr hp1
          simp [RussoMargulis.familyIndicator, hy₀, hyF, hnonneg]
        · simp [RussoMargulis.familyIndicator, hy₀, hyF]
    exact (hXmass x.1 x.property).trans hweight
  obtain ⟨k, hk, hkUniform, q, hq, X', hX'card, hlow, htrace⟩ :=
    OuterSelection.exists_common_bias_friedgut_data_uniform p δ ε F hmono
      hp0 hpδ hpquarter hpq_upper hδ hε hmass
  clear hlow
  have hcard_half :
      (ε / 4) * (Fintype.card α : ℝ) ≤ (X.card : ℝ) / 2 := by
    calc
      (ε / 4) * (Fintype.card α : ℝ) =
          (1 / 2 : ℝ) * (ε / 2 * (Fintype.card α : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (X.card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hXdensity (by norm_num)
      _ = (X.card : ℝ) / 2 := by ring
  have htarget : δ * (Fintype.card α : ℝ) ≤ (X'.card : ℝ) := by
    calc
      δ * (Fintype.card α : ℝ) ≤
          (ε / 4) * (Fintype.card α : ℝ) := by
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ (X.card : ℝ) / 2 := hcard_half
      _ = (Fintype.card {x : α // x ∈ X} : ℝ) / 2 := by simp
      _ ≤ (X'.card : ℝ) := hX'card
  have hsubcardle :
      (Fintype.card {x : α // x ∈ X} : ℝ) ≤ (Fintype.card α : ℝ) := by
    have hcardnat : Fintype.card {x : α // x ∈ X} = X.card := by
      simp
    rw [hcardnat]
    exact_mod_cast Finset.card_le_univ X
  have htarget_sub :
      δ * (Fintype.card {x : α // x ∈ X} : ℝ) ≤ (X'.card : ℝ) := by
    calc
      δ * (Fintype.card {x : α // x ∈ X} : ℝ) ≤
          δ * (Fintype.card α : ℝ) :=
        mul_le_mul_of_nonneg_left hsubcardle hδ.le
      _ ≤ (X'.card : ℝ) := htarget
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
    GlobalColoring.exists_atMostJDeltaColoring_of_classwise_data
      (restrictGame G X) X' F q k j δ htarget_sub hk htrace'
      hq_lower hq_upper hmono hmax
  have himage : (X'.image Subtype.val).card = X'.card := by
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have himage_density :
      δ * (Fintype.card α : ℝ) ≤ (X'.image Subtype.val).card := by
    rw [himage]
    exact htarget
  let A : α → Finset (Fin n) :=
    liftColoring X (fun x => extendedJunta n q (F x) (J x)
      ((2 : ℝ) ^ (10 * k))⁻¹)
  have hA := atMostJDeltaColoring_of_restrictGame G X X'
    (fun x => extendedJunta n q (F x) (J x)
      ((2 : ℝ) ^ (10 * k))⁻¹) j δ himage_density hcolor
  exact ⟨k, hk, hkUniform, X'.image Subtype.val, A, by simpa [A, j] using hA⟩

/-- BLC soundness with a list size that does not depend on `q`: the list bound is weakened to
`OuterSelection.uniformBLCListSize δ ε`, which is fixed before the independent set is given. The
colouring itself still uses the `q`-dependent Friedgut threshold; only the list-size bound
changes. -/
theorem exists_atMostJDeltaColoring_of_bLCIndependentSet_uniform
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ)
    (I : Finset (α × Boolean.BooleanCube n))
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : δ ≤ ε / 4)
    (hweight : ε ≤ weightedIndependentSetMass p I)
    (hI : independentSet G I) :
    ∃ Y : Finset α, ∃ A : α → Finset (Fin n),
      AtMostJDeltaColoring G Y A
        (OuterSelection.uniformBLCListSize δ ε) δ := by
  obtain ⟨k, hk, hkUniform, Y, A, hAtMost⟩ :=
    exists_atMostJDeltaColoring_of_bLCIndependentSet_paper G p δ ε I
      hp0 hpδ hpquarter hpq_upper hδ hε hsmall hweight hI
  clear hk
  have hk_real : (k : ℝ) ≤ (OuterSelection.uniformFriedgutK δ ε : ℝ) := by
    exact_mod_cast hkUniform
  have hpow :
      (2 : ℝ) ^ (10 * k) ≤
        (2 : ℝ) ^ (10 * OuterSelection.uniformFriedgutK δ ε) := by
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_left 10 hkUniform)
  have hdiv :
      2 * (2 : ℝ) ^ (10 * k) / δ ≤
        2 * (2 : ℝ) ^ (10 * OuterSelection.uniformFriedgutK δ ε) / δ := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) hδ.le
  have hlist_real :
      (k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ ≤
        (OuterSelection.uniformFriedgutK δ ε : ℝ) +
          2 * (2 : ℝ) ^ (10 * OuterSelection.uniformFriedgutK δ ε) / δ :=
    add_le_add hk_real hdiv
  have hlist :
      Nat.ceil ((k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ) ≤
        OuterSelection.uniformBLCListSize δ ε := by
    simpa [OuterSelection.uniformBLCListSize] using Nat.ceil_mono hlist_real
  rcases hAtMost with ⟨hdensity, hcard, htwo, hone⟩
  refine ⟨Y, A, ⟨hdensity, ?_, htwo, hone⟩⟩
  intro x hx
  exact (hcard x hx).trans hlist

/-- The paper's BLC soundness statement in contrapositive form: if the game has no `(j,δ)`
colouring for any list size `j`, every conflict-free BLC vertex set has weight below `ε`. -/
theorem weightedIndependentSetMass_lt_of_noAtMostJDeltaColoring_of_bLC
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ)
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : δ ≤ ε / 4)
    (hno : ¬ ∃ Y : Finset α, ∃ j : ℕ, ∃ A : α → Finset (Fin n),
      AtMostJDeltaColoring G Y A j δ) :
    ∀ I : Finset (α × Boolean.BooleanCube n), independentSet G I →
      weightedIndependentSetMass p I < ε := by
  intro I hI
  by_contra hnot
  have hweight : ε ≤ weightedIndependentSetMass p I :=
    le_of_not_gt hnot
  obtain ⟨k, hk, hkUniform, Y, A, hcolor⟩ :=
    exists_atMostJDeltaColoring_of_bLCIndependentSet_paper G p δ ε I
      hp0 hpδ hpquarter hpq_upper hδ hε hsmall hweight hI
  clear hkUniform
  exact hno ⟨Y, Nat.ceil ((k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ), A, hcolor⟩

/-- Completeness from a `(1, 1 - δ)` colouring: a `JDeltaColoring` with singleton lists gives a
conflict-free set of weight at least `(1 - δ) p`, by the single-valued completeness
construction. -/
theorem exists_weightedIndependentSet_of_JDeltaColoring_one
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t) (X : Finset α)
    (A : α → Finset (Fin n)) (p δ : ℝ)
    (hp0 : 0 ≤ p) (hδ_lt_one : δ < 1)
    (hcolor : JDeltaColoring G X A 1 (1 - δ)) :
    ∃ I : Finset (α × Boolean.BooleanCube n),
      independentSet G I ∧
        (1 - δ) * p ≤ weightedIndependentSetMass p I := by
  rcases hcolor with ⟨hdensity, hcard, htwo, hone⟩
  have hcardαpos : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hXpos : 0 < (X.card : ℝ) := by
    exact lt_of_lt_of_le
      (mul_pos (sub_pos.mpr hδ_lt_one) hcardαpos) hdensity
  have hXnatpos : 0 < X.card := by
    exact_mod_cast hXpos
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hXnatpos
  have hA₀pos : 0 < (A x₀).card := by
    rw [hcard x₀ hx₀]
    norm_num
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA₀pos
  let : Nonempty (Fin n) := ⟨a₀⟩
  let c₀ : Fin n := Classical.choice (inferInstance : Nonempty (Fin n))
  let C : α → Fin n := fun x =>
    if hx : x ∈ X then
      Classical.choose (Finset.card_eq_one.mp (hcard x hx))
    else c₀
  have hCeq : ∀ x ∈ X, A x = {C x} := by
    intro x hx
    dsimp [C]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (Finset.card_eq_one.mp (hcard x hx))
  have hCmem : ∀ x ∈ X, C x ∈ A x := by
    intro x hx
    rw [hCeq x hx]
    simp
  have hcompatible :
      ∀ ⦃u v : α⦄, u ∈ X → v ∈ X →
        ∀ ⦃c : Constraint n t⦄,
          G.edge u v = some c → accepts c (C u) (C v) := by
    intro u v hu hv c hedge
    cases c with
    | oneToOne σ =>
        have hσ : σ (C u) ∈ A v :=
          (hone u hu v hv σ hedge (C u)).mp (hCmem u hu)
        rw [hCeq v hv] at hσ
        simpa [accepts] using (Finset.mem_singleton.mp hσ)
    | twoToTwo π₁ π₂ =>
        obtain ⟨a, ha, b, hb, hab⟩ := htwo u hu v hv π₁ π₂ hedge
        rw [hCeq u hu] at ha
        rw [hCeq v hv] at hb
        have hae : a = C u := Finset.mem_singleton.mp ha
        have hbe : b = C v := Finset.mem_singleton.mp hb
        simpa [accepts, hae, hbe] using hab
  exact exists_weightedIndependentSet_of_oneColoring G X C p δ hp0
    hdensity hcompatible

/-- Completeness at the paper's bias `p = 1 - 1/√2 - δ`: a `(1, 1 - δ)` colouring gives a
conflict-free set of weight at least `1 - 1/√2 - 2δ`. -/
theorem exists_weightedIndependentSet_of_JDeltaColoring_one_at_bLCBias
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t) (X : Finset α)
    (A : α → Finset (Fin n)) (δ : ℝ)
    (hδ0 : 0 ≤ δ)
    (hδ_le_base : δ ≤ 1 - 1 / Real.sqrt 2)
    (hcolor : JDeltaColoring G X A 1 (1 - δ)) :
    ∃ I : Finset (α × Boolean.BooleanCube n),
      independentSet G I ∧
        1 - 1 / Real.sqrt 2 - 2 * δ ≤
          weightedIndependentSetMass (1 - 1 / Real.sqrt 2 - δ) I := by
  have hsqrtpos : 0 < Real.sqrt (2 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  have hsqrtge : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num),
      Real.sqrt_nonneg (2 : ℝ)]
  have hinv_le_one : 1 / Real.sqrt (2 : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hsqrtpos).2
    nlinarith
  have hbase0 : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    linarith
  have hbase_lt_one : 1 - 1 / Real.sqrt 2 < 1 := by
    have hinvpos : 0 < 1 / Real.sqrt (2 : ℝ) := by positivity
    linarith
  have hp0 : 0 ≤ 1 - 1 / Real.sqrt 2 - δ := by
    linarith
  have hδ_lt_one : δ < 1 :=
    lt_of_le_of_lt hδ_le_base hbase_lt_one
  obtain ⟨I, hI, hmass⟩ :=
    exists_weightedIndependentSet_of_JDeltaColoring_one G X A
      (1 - 1 / Real.sqrt 2 - δ) δ hp0 hδ_lt_one hcolor
  have hfactor : 0 ≤ 1 - (1 - 1 / Real.sqrt 2) + δ := by
    have hinvpos : 0 < 1 / Real.sqrt (2 : ℝ) := by positivity
    linarith
  have hprod : 0 ≤ δ * (1 - (1 - 1 / Real.sqrt 2) + δ) :=
    mul_nonneg hδ0 hfactor
  refine ⟨I, hI, ?_⟩
  calc
    1 - 1 / Real.sqrt 2 - 2 * δ ≤
        (1 - δ) * (1 - 1 / Real.sqrt 2 - δ) := by
      nlinarith [hprod]
    _ ≤ weightedIndependentSetMass (1 - 1 / Real.sqrt 2 - δ) I := hmass

end
end BiasedLongCodeGraph
end UniqueGames.KMS
