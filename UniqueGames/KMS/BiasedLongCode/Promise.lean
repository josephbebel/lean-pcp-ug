import UniqueGames.KMS.BiasedLongCode.GraphColoring
import UniqueGames.KMS.Transitive.Family
import Mathlib.Tactic

/-!
# KMS Appendix: BLC soundness with exact list size

The Biased Long Code (BLC) soundness argument constructs lists of size at most `j`, while the
paper's `(j, δ)` colouring uses lists of size exactly `j`. On a transitive game the 1-to-1 edges
split the vertices into classes; padding one representative list per class and transporting the
padding through the class gives an exact-size colouring
(`exists_exactJDeltaColoring_of_atMostJDeltaColoring`). The file ends with the soundness
statement for exact lists (`weightedIndependentSetMass_lt_of_noUniformJDeltaColoring_of_bLC`).
-/

open scoped BigOperators
open BigOperators Finset

namespace UniqueGames.KMS
namespace BiasedLongCodePromise

open BiasedLongCodeGraph
open GlobalColoring
open TransitiveFamily
open TransitiveGame

noncomputable section

/-! ### Finite padding -/

lemma exists_superset_card_eq_finset_univ
    {n j : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ j) (hj : j ≤ n) :
    ∃ T : Finset (Fin n), S ⊆ T ∧ T.card = j := by
  obtain ⟨T, hST, _, hTcard⟩ :=
    Finset.exists_subsuperset_card_eq (s := S)
      (t := (Finset.univ : Finset (Fin n))) (Finset.subset_univ S) hS (by
        simpa using hj)
  exact ⟨T, hST, hTcard⟩

/-! ### Padding an at-most colouring along 1-to-1 classes -/

/-- An at-most-`j` `(j, δ)` colouring can be padded to a colouring with lists of size exactly `j`,
provided `j ≤ n`. -/
theorem exists_exactJDeltaColoring_of_atMostJDeltaColoring
    {α : Type*} [DecidableEq α] [Fintype α]
    {n t : ℕ} (G : Game α n t)
    (X : Finset α) (A : α → Finset (Fin n)) (j : ℕ) (δ : ℝ)
    (hj : j ≤ n)
    (hAtMost : AtMostJDeltaColoring G X A j δ) :
    ∃ A' : α → Finset (Fin n), JDeltaColoring G X A' j δ := by
  classical
  rcases hAtMost with ⟨hdensity, hcard, htwo, hone⟩
  let β := {x : α // x ∈ X}
  let : Setoid β := oneToOneSetoidOn G X
  let : DecidableRel ((· ≈ ·) : β → β → Prop) :=
    fun x y => Classical.propDecidable _
  let Q := Quotient (inferInstance : Setoid β)
  let : Fintype Q :=
    Fintype.ofSurjective Quotient.mk'' Quotient.mk''_surjective
  have hbase (r : Q) :
      ∃ T : Finset (Fin n),
        A (Quotient.out r).val ⊆ T ∧ T.card = j := by
    exact exists_superset_card_eq_finset_univ
      (A (Quotient.out r).val) (hcard _ (Quotient.out r).property) hj
  let T : Q → Finset (Fin n) := fun r => Classical.choose (hbase r)
  have hTspec (r : Q) :
      A (Quotient.out r).val ⊆ T r ∧ (T r).card = j := by
    dsimp [T]
    exact Classical.choose_spec (hbase r)
  have hclass (r : Q) (x : β)
      (hr : Quotient.mk' x = r) :
      oneToOneRelated G (Quotient.out r).val x.val := by
    have hrel : (Quotient.out r : β) ≈ x := by
      apply Quotient.exact
      exact (Quotient.out_eq r).trans hr.symm
    exact hrel
  let σ : Q → β → Equiv.Perm (Fin n) := fun r x =>
    if x.val = (Quotient.out r).val then 1
    else if h : ∃ τ : Equiv.Perm (Fin n),
        G.edge (Quotient.out r).val x.val = some (.oneToOne τ) then
      Classical.choose h
    else 1
  have hσedge (r : Q) (x : β)
      (hr : Quotient.mk' x = r) :
      G.edge (Quotient.out r).val x.val = some (.oneToOne (σ r x)) := by
    by_cases hEq : x.val = (Quotient.out r).val
    · simp [σ, hEq, G.diagonal]
    · have hEdge : ∃ τ : Equiv.Perm (Fin n),
          G.edge (Quotient.out r).val x.val = some (.oneToOne τ) := by
        rcases hclass r x hr with hSame | ⟨τ, hτ⟩
        · exact (hEq hSame.symm).elim
        · exact ⟨τ, hτ⟩
      unfold σ
      simp only [hEq, ↓reduceIte, dite_eq_left hEdge]
      exact Classical.choose_spec hEdge
  let A' : α → Finset (Fin n) := fun x =>
    if hx : x ∈ X then
      let r : Q := Quotient.mk' ⟨x, hx⟩
      (T r).image (σ r ⟨x, hx⟩)
    else ∅
  have hA'_eq (x : α) (hx : x ∈ X) :
      A' x =
        (T (Quotient.mk' ⟨x, hx⟩)).image
          (σ (Quotient.mk' ⟨x, hx⟩) ⟨x, hx⟩) := by
    simp [A', hx]
  have hA'_card (x : α) (hx : x ∈ X) : (A' x).card = j := by
    rw [hA'_eq x hx]
    rw [Finset.card_image_of_injective _ (σ _ _).injective]
    exact (hTspec _).2
  have hA_subset (x : α) (hx : x ∈ X) : A x ⊆ A' x := by
    intro a ha
    let r : Q := Quotient.mk' ⟨x, hx⟩
    let xr : β := ⟨x, hx⟩
    let rep : β := Quotient.out r
    have hxr : Quotient.mk' xr = r := rfl
    have hedge : G.edge rep.val x = some (.oneToOne (σ r xr)) := by
      simpa [rep, xr] using hσedge r xr hxr
    let a₀ := (σ r xr).symm a
    have ha₀ : a₀ ∈ A rep.val := by
      apply (hone rep.val rep.property x hx (σ r xr) hedge a₀).2
      dsimp [a₀]
      simp [ha]
    have haT : a₀ ∈ T r := (hTspec r).1 ha₀
    rw [hA'_eq x hx]
    exact Finset.mem_image.mpr ⟨a₀, haT, by
      dsimp [a₀]
      exact (σ r xr).apply_symm_apply a⟩
  have hA'_oneToOne
      {u v : α} (hu : u ∈ X) (hv : v ∈ X)
      {ρ : Equiv.Perm (Fin n)}
      (hedge : G.edge u v = some (.oneToOne ρ)) :
      ∀ a, a ∈ A' u ↔ ρ a ∈ A' v := by
    intro a
    let ru : Q := Quotient.mk' ⟨u, hu⟩
    let rv : Q := Quotient.mk' ⟨v, hv⟩
    have hqeq : ru = rv := by
      apply Quotient.sound
      exact Or.inr ⟨ρ, hedge⟩
    have huEdge : G.edge (Quotient.out ru).val u =
        some (.oneToOne (σ ru ⟨u, hu⟩)) := by
      exact hσedge ru ⟨u, hu⟩ rfl
    have hvRu : Quotient.mk' ⟨v, hv⟩ = ru := by
      simpa [rv] using hqeq.symm
    have hvEdge : G.edge (Quotient.out ru).val v =
        some (.oneToOne (σ ru ⟨v, hv⟩)) := by
      exact hσedge ru ⟨v, hv⟩ hvRu
    obtain ⟨τ, hcomp, hτ⟩ := transitive_oneToOne G huEdge hedge
    have hcomp' : G.edge (Quotient.out ru).val v =
        some (.oneToOne ((σ ru ⟨u, hu⟩).trans ρ)) := by
      simpa [hτ] using hcomp
    have hσeq : σ ru ⟨v, hv⟩ = (σ ru ⟨u, hu⟩).trans ρ := by
      have hconstraint := Option.some.inj (hvEdge.symm.trans hcomp')
      simpa using hconstraint
    rw [hA'_eq u hu, hA'_eq v hv]
    change a ∈ (T ru).image (σ ru ⟨u, hu⟩) ↔
      ρ a ∈ (T rv).image (σ rv ⟨v, hv⟩)
    rw [← hqeq]
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
      simp [hσeq, Equiv.trans_apply, hba]
    · intro ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha
      refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
      have hba' :
          ((σ ru ⟨u, hu⟩).trans ρ) b = ρ a := by
        simpa [hσeq] using hba
      have hba'' := congrArg ρ.symm hba'
      simpa [Equiv.trans_apply] using hba''
  refine ⟨A', ?_⟩
  refine ⟨hdensity, hA'_card, ?_, ?_⟩
  · intro u hu v hv π₁ π₂ hedge
    obtain ⟨a, ha, b, hb, hab⟩ := htwo u hu v hv π₁ π₂ hedge
    exact ⟨a, hA_subset u hu ha, b, hA_subset v hv hb, hab⟩
  · intro u hu v hv ρ hedge a
    exact hA'_oneToOne hu hv hedge a

/-! ### BLC soundness for a fixed list size -/

/-- BLC soundness for a fixed list size `j ≤ n` that dominates `⌈k + 2 · 2^(10k) / δ⌉` for every
`k ≥ 2`: if the game has no exact-size `(j, δ)` colouring, every conflict-free BLC vertex set has
weight below `ε`. -/
theorem weightedIndependentSetMass_lt_of_noJDeltaColoring_of_bLC
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ) (j : ℕ)
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : δ ≤ ε / 4)
    (hjn : j ≤ n)
    (hceil : ∀ k : ℕ, 2 ≤ k →
      Nat.ceil ((k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ) ≤ j)
    (hno : ¬ ∃ Y : Finset α, ∃ A : α → Finset (Fin n),
      JDeltaColoring G Y A j δ) :
    ∀ I : Finset (α × Boolean.BooleanCube n), independentSet G I →
      weightedIndependentSetMass p I < ε := by
  intro I hI
  by_contra hnot
  have hweight : ε ≤ weightedIndependentSetMass p I :=
    le_of_not_gt hnot
  obtain ⟨k, hk, hkUniform, Y, A, hAtMost⟩ :=
    exists_atMostJDeltaColoring_of_bLCIndependentSet_paper G p δ ε I
      hp0 hpδ hpquarter hpq_upper hδ hε hsmall hweight hI
  clear hkUniform
  have hj₀ : Nat.ceil ((k : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ) ≤ j :=
    hceil k hk
  rcases hAtMost with ⟨hdensity, hcard, htwo, hone⟩
  have hAtMostJ : AtMostJDeltaColoring G Y A j δ := by
    refine ⟨hdensity, ?_, htwo, hone⟩
    intro x hx
    exact (hcard x hx).trans hj₀
  obtain ⟨A', hExact⟩ :=
    exists_exactJDeltaColoring_of_atMostJDeltaColoring G Y A j δ hjn hAtMostJ
  exact hno ⟨Y, A', hExact⟩

/-- BLC soundness with the list size `OuterSelection.uniformBLCListSize δ ε`, chosen from `δ` and
`ε` before the independent set: if the game has no exact-size `(j, δ)` colouring with this `j`,
every conflict-free BLC vertex set has weight below `ε`. -/
theorem weightedIndependentSetMass_lt_of_noUniformJDeltaColoring_of_bLC
    {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    {n t : ℕ} (G : Game α n t)
    (p δ ε : ℝ)
    (hp0 : 0 ≤ p) (hpδ : p + δ ≤ 1)
    (hpquarter : (1 : ℝ) / 4 ≤ p)
    (hpq_upper : p + δ ≤ 1 - 1 / Real.sqrt 2)
    (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : δ ≤ ε / 4)
    (hjn : OuterSelection.uniformBLCListSize δ ε ≤ n)
    (hno : ¬ ∃ Y : Finset α, ∃ A : α → Finset (Fin n),
      JDeltaColoring G Y A (OuterSelection.uniformBLCListSize δ ε) δ) :
    ∀ I : Finset (α × Boolean.BooleanCube n), independentSet G I →
      weightedIndependentSetMass p I < ε := by
  intro I hI
  by_contra hnot
  have hweight : ε ≤ weightedIndependentSetMass p I :=
    le_of_not_gt hnot
  obtain ⟨Y, A, hAtMost⟩ :=
    BiasedLongCodeGraph.exists_atMostJDeltaColoring_of_bLCIndependentSet_uniform
      G p δ ε I hp0 hpδ hpquarter hpq_upper hδ hε hsmall hweight hI
  obtain ⟨A', hExact⟩ :=
    exists_exactJDeltaColoring_of_atMostJDeltaColoring G Y A
      (OuterSelection.uniformBLCListSize δ ε) δ hjn hAtMost
  exact hno ⟨Y, A', hExact⟩

end
end BiasedLongCodePromise
end UniqueGames.KMS
