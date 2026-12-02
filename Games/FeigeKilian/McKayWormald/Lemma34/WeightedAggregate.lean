import Games.FeigeKilian.McKayWormald.Lemma34.EndpointProbability
import Games.FeigeKilian.McKayWormald.Lemma34.WeightedIncidence

/-!
# McKay--Wormald: the fixed-`D` weighted Lemma 3.4 aggregate

The endpoint probability estimate is inserted into the exact ordered-incidence identity.
Forbidden diagonal and `D`-edge endpoints are removed by their empty residual carriers; all
remaining endpoints retain their individual signed relative errors until the aggregate is formed.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- A finite signed weighted average preserves a uniform relative-error bound.  This is the final
aggregation step of the Lemma 3.4 argument; the case of a zero main term is handled explicitly, so
no positivity hypothesis is needed. -/
theorem mckayWormald_finite_weighted_relativeError_exists
    {α : Type*} (s : Finset α) (a r : α → ℝ) (B : ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x)
    (hr : ∀ x ∈ s, |r x| ≤ B)
    (hB : 0 ≤ B) :
    ∃ R : ℝ,
      (∑ x ∈ s, a x * (1 + r x)) =
        (∑ x ∈ s, a x) * (1 + R) ∧
      |R| ≤ B := by
  let A : ℝ := ∑ x ∈ s, a x
  let N : ℝ := ∑ x ∈ s, a x * r x
  have hsum :
      (∑ x ∈ s, a x * (1 + r x)) = A + N := by
    dsimp [A, N]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hupper : N ≤ B * A := by
    dsimp [N, A]
    calc
      (∑ x ∈ s, a x * r x) ≤ ∑ x ∈ s, a x * B := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (le_trans (le_abs_self (r x)) (hr x hx)) (ha x hx)
      _ = B * ∑ x ∈ s, a x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  have hlower : -B * A ≤ N := by
    dsimp [N, A]
    calc
      -B * ∑ x ∈ s, a x = ∑ x ∈ s, a x * (-B) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ ≤ ∑ x ∈ s, a x * r x := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          (neg_le_of_abs_le (hr x hx)) (ha x hx)
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg ha
  have habs : |N| ≤ B * A := by
    apply (abs_le).2
    constructor
    · nlinarith [hlower]
    · exact hupper
  by_cases hAz : A = 0
  · have hAz' : (∑ x ∈ s, a x) = 0 := by
      simpa [A] using hAz
    have ha_zero : ∀ x ∈ s, a x = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg ha).1 hAz'
    have hNzero : N = 0 := by
      dsimp [N]
      apply Finset.sum_eq_zero
      intro x hx
      rw [ha_zero x hx]
      simp
    refine ⟨0, ?_, ?_⟩
    · calc
        (∑ x ∈ s, a x * (1 + r x)) = A + N := hsum
        _ = 0 := by rw [hAz, hNzero]; simp
        _ = (∑ x ∈ s, a x) * (1 + 0) := by rw [hAz']; simp
    · simpa using hB
  · have hApos : 0 < A := lt_of_le_of_ne hAnonneg (Ne.symm hAz)
    have hratio : A + N = A * (1 + N / A) := by
      field_simp [ne_of_gt hApos]
    refine ⟨N / A, ?_, ?_⟩
    · calc
        (∑ x ∈ s, a x * (1 + r x)) = A + N := hsum
        _ = (∑ x ∈ s, a x) * (1 + N / A) := by
          simpa [A] using hratio
    · rw [abs_div, abs_of_pos hApos]
      exact (div_le_iff₀ hApos).2 habs

/-- A pointwise error budget can be averaged without replacing it by its maximum.

This is the weighted form needed when the Lemma 3.4 error is the collision scale of the
individual prescribed carrier.  The bound is stated in product form, which keeps the
zero-main-term case and avoids division by the aggregate main term. -/
theorem mckayWormald_finite_weighted_relativeError_exists_of_pointwise_bound
    {α : Type*} (s : Finset α) (a r b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x)
    (hb : ∀ x ∈ s, 0 ≤ b x)
    (hr : ∀ x ∈ s, |r x| ≤ b x) :
    ∃ R : ℝ,
      (∑ x ∈ s, a x * (1 + r x)) =
        (∑ x ∈ s, a x) * (1 + R) ∧
      ((∑ x ∈ s, a x) = 0 → R = 0) ∧
      |R| * (∑ x ∈ s, a x) ≤ ∑ x ∈ s, a x * b x := by
  let A : ℝ := ∑ x ∈ s, a x
  let N : ℝ := ∑ x ∈ s, a x * r x
  let E : ℝ := ∑ x ∈ s, a x * b x
  have hsum :
      (∑ x ∈ s, a x * (1 + r x)) = A + N := by
    dsimp [A, N]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have hupper : N ≤ E := by
    dsimp [N, E]
    apply Finset.sum_le_sum
    intro x hx
    exact (mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self (r x)) (hr x hx)) (ha x hx)).trans_eq
      (by ring)
  have hlower : -E ≤ N := by
    dsimp [N, E]
    calc
      -∑ x ∈ s, a x * b x = ∑ x ∈ s, a x * (-b x) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ ≤ ∑ x ∈ s, a x * r x := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left
          ((neg_le_of_abs_le (hr x hx))) (ha x hx)
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact Finset.sum_nonneg ha
  have hEnonneg : 0 ≤ E := by
    dsimp [E]
    exact Finset.sum_nonneg (fun x hx => mul_nonneg (ha x hx) (hb x hx))
  have habs : |N| ≤ E := by
    apply (abs_le).2
    constructor
    · linarith [hlower]
    · exact hupper
  by_cases hAz : A = 0
  · have ha_zero : ∀ x ∈ s, a x = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg ha).1 hAz
    have hAz' : (∑ x ∈ s, a x) = 0 := by
      simpa [A] using hAz
    have hNzero : N = 0 := by
      dsimp [N]
      apply Finset.sum_eq_zero
      intro x hx
      rw [ha_zero x hx]
      simp
    refine ⟨0, ?_, ?_, ?_⟩
    · calc
        (∑ x ∈ s, a x * (1 + r x)) = A + N := hsum
        _ = 0 := by rw [hAz, hNzero]; simp
        _ = (∑ x ∈ s, a x) * (1 + 0) := by rw [hAz']; simp
    · intro _
      rfl
    · simpa [hAz] using hEnonneg
  · have hApos : 0 < A := lt_of_le_of_ne hAnonneg (Ne.symm hAz)
    have hratio : A + N = A * (1 + N / A) := by
      field_simp [ne_of_gt hApos]
    refine ⟨N / A, ?_, ?_, ?_⟩
    · calc
        (∑ x ∈ s, a x * (1 + r x)) = A + N := hsum
        _ = (∑ x ∈ s, a x) * (1 + N / A) := by
          simpa [A] using hratio
    · intro hzero
      exact False.elim (hAz hzero)
    · have hratio_abs : |N / A| * A = |N| := by
        rw [abs_div, abs_of_pos hApos]
        field_simp
      rw [hratio_abs]
      exact habs

theorem mckayWormald_eventually_fixedD_weightedOrderedEdge_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ r : (Fin (n i) × Fin (n i)) → ℝ,
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ e : {e : Fin (n i) × Fin (n i) // S.1.Adj e.1 e.2},
          (D i).degree e.1.1 * (D i).degree e.1.2 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 * (D i).degree e.2 : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d) * (1 + r e)) ∧
      ∀ e : Fin (n i) × Fin (n i), e.1 ≠ e.2 → ¬ (D i).Adj e.1 e.2 →
        |r e| ≤ 10 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge e.1 e.2))
          (fun _ : Fin (n i) => d) : ℝ)) /
          ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  have hclean : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) := by
    filter_upwards [hnonempty] with i hfull
    exact mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
      (mckayWormaldFixedDClassIndex (d := d) (D i)) (D i)
      (mckayWormaldFixedDClassIndex_loopCount (d := d) (D i))
      (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) (D i))
      (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) (D i)) hfull
  have hprob :=
    mckayWormald_eventually_fixedD_residualEdgeProbability_exists_relativeError
      l n d D hM hHsmall hJsmall hnonempty
  filter_upwards [hclean, hprob] with i hcleani hprobi
  let valid : (Fin (n i) × Fin (n i)) → Prop := fun e =>
    e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2
  let r : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    if h : valid e then
      Classical.choose (hprobi e.1 e.2 h.1 h.2)
    else 0
  have hrspec (e : Fin (n i) × Fin (n i)) (he : valid e) :
      (Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) (D i) e.1 e.2) : ℝ) /
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph (D i))
          (mckayWormaldSingleEdgeMultigraph e.1 e.2)
          (fun _ : Fin (n i) => d) * (1 + r e) ∧
      |r e| ≤ 10 * ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          ((D i) ⊔ SimpleGraph.edge e.1 e.2))
        (fun _ : Fin (n i) => d) : ℝ)) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
    dsimp [r]
    rw [dite_eq_left he]
    exact Classical.choose_spec (hprobi e.1 e.2 he.1 he.2)
  have hratioZero (e : Fin (n i) × Fin (n i)) (he : ¬ valid e) :
      (Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) (D i) e.1 e.2) : ℝ) /
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) = 0 := by
    have hbad : e.1 = e.2 ∨ (D i).Adj e.1 e.2 := by
      by_cases heq : e.1 = e.2
      · exact Or.inl heq
      · by_cases hD : (D i).Adj e.1 e.2
        · exact Or.inr hD
        · exact False.elim (he ⟨heq, hD⟩)
    have hzero :=
      mckayWormaldCleanResidualGraphWithEdge_card_eq_zero_of_forbiddenEndpoint
        (d := d) (D i) e.1 e.2 hbad
    simp [hzero]
  have hcond :=
    mckayWormaldCleanResidualGraph_weightedOrderedEdge_conditionalExpectation
      (d := d) (D i) hcleani
  refine ⟨r, ?_, ?_⟩
  · calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ e : {e : Fin (n i) × Fin (n i) // S.1.Adj e.1 e.2},
          (D i).degree e.1.1 * (D i).degree e.1.2 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e : Fin (n i) × Fin (n i),
          (((D i).degree e.1 * (D i).degree e.2 : ℕ) : ℝ) *
            ((Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) (D i) e.1 e.2) : ℝ) /
              Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i))) := hcond
      _ = ∑ e ∈ Finset.univ.filter valid,
          (((D i).degree e.1 * (D i).degree e.2 : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d) * (1 + r e)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hev : valid e
        · rw [ite_eq_left hev]
          rw [(hrspec e hev).1]
        · rw [ite_eq_right hev]
          simp [hratioZero e hev]
  · intro e hne hDx
    exact (hrspec e ⟨hne, hDx⟩).2

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- The fixed-`D` Lemma 3.4 estimate with the one-sided `deg_D(v)` weight used by the `P₁`
residual-degree aggregate.  Endpoint relative errors are kept until the ordered endpoint sum is
formed. -/
theorem mckayWormald_eventually_fixedD_weightedResidualDegree_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ r : (Fin (n i) × Fin (n i)) → ℝ,
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ v : Fin (n i), (D i).degree v * S.1.degree v : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d) * (1 + r e)) ∧
      ∀ e : Fin (n i) × Fin (n i), e.1 ≠ e.2 → ¬ (D i).Adj e.1 e.2 →
        |r e| ≤ 10 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge e.1 e.2))
          (fun _ : Fin (n i) => d) : ℝ)) /
          ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  have hclean : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) := by
    filter_upwards [hnonempty] with i hfull
    exact mckayWormaldFixedD_clean_carrier_card_pos_of_fullGraphClass
      (mckayWormaldFixedDClassIndex (d := d) (D i)) (D i)
      (mckayWormaldFixedDClassIndex_loopCount (d := d) (D i))
      (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) (D i))
      (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) (D i)) hfull
  have hprob :=
    mckayWormald_eventually_fixedD_residualEdgeProbability_exists_relativeError
      l n d D hM hHsmall hJsmall hnonempty
  filter_upwards [hclean, hprob] with i hcleani hprobi
  let valid : (Fin (n i) × Fin (n i)) → Prop := fun e =>
    e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2
  let r : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    if h : valid e then
      Classical.choose (hprobi e.1 e.2 h.1 h.2)
    else 0
  have hrspec (e : Fin (n i) × Fin (n i)) (he : valid e) :
      (Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) (D i) e.1 e.2) : ℝ) /
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph (D i))
          (mckayWormaldSingleEdgeMultigraph e.1 e.2)
          (fun _ : Fin (n i) => d) * (1 + r e) ∧
      |r e| ≤ 10 * ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          ((D i) ⊔ SimpleGraph.edge e.1 e.2))
        (fun _ : Fin (n i) => d) : ℝ)) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
    dsimp [r]
    rw [dite_eq_left he]
    exact Classical.choose_spec (hprobi e.1 e.2 he.1 he.2)
  have hratioZero (e : Fin (n i) × Fin (n i)) (he : ¬ valid e) :
      (Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) (D i) e.1 e.2) : ℝ) /
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) = 0 := by
    have hbad : e.1 = e.2 ∨ (D i).Adj e.1 e.2 := by
      by_cases heq : e.1 = e.2
      · exact Or.inl heq
      · by_cases hD : (D i).Adj e.1 e.2
        · exact Or.inr hD
        · exact False.elim (he ⟨heq, hD⟩)
    have hzero :=
      mckayWormaldCleanResidualGraphWithEdge_card_eq_zero_of_forbiddenEndpoint
        (d := d) (D i) e.1 e.2 hbad
    simp [hzero]
  have hcond :=
    mckayWormaldCleanResidualGraph_weightedResidualDegree_conditionalExpectation
      (d := d) (D i) hcleani
  refine ⟨r, ?_, ?_⟩
  · calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ v : Fin (n i), (D i).degree v * S.1.degree v : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e : Fin (n i) × Fin (n i),
          (((D i).degree e.1 : ℕ) : ℝ) *
            ((Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) (D i) e.1 e.2) : ℝ) /
              Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i))) := hcond
      _ = ∑ e ∈ Finset.univ.filter valid,
          (((D i).degree e.1 : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d) * (1 + r e)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hev : valid e
        · rw [ite_eq_left hev]
          rw [(hrspec e hev).1]
        · rw [ite_eq_right hev]
          simp [hratioZero e hev]
  · intro e hne hDx
    exact (hrspec e ⟨hne, hDx⟩).2

/-- The signed endpoint errors collapse to one relative error at the aggregate level. -/
theorem mckayWormald_eventually_fixedD_weightedOrderedEdge_aggregate_exists_relativeError
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ) (d : ℕ)
    (D : ∀ i, SimpleGraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ _v : Fin (n i), d) : ℝ)) l atTop)
    (hHsmall :
      (fun i =>
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) : ℝ)) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ _v : Fin (n i), d) : ℝ)))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i))
          (fun _ : Fin (n i) => d))) :
    ∀ᶠ i in l, ∃ R : ℝ,
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ e : {e : Fin (n i) × Fin (n i) // S.1.Adj e.1 e.2},
          (D i).degree e.1.1 * (D i).degree e.1.2 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 * (D i).degree e.2 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d)) * (1 + R) ∧
      |R| ≤ 40 *
        ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) /
        ((∑ _v : Fin (n i), d) / 2 : ℕ) := by
  let k : ∀ i, Fin (n i) → ℕ := fun _ _ => d
  have hM' : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop := by
    simpa [k] using hM
  have hJsmall' :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldLoopedSimpleGraphSupport (D i)) : ℝ))) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) := by
    simpa [k] using hJsmall
  have hnonempty' : ∀ᶠ i in l,
      0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport (D i))
          (mckayWormaldDoubleProfileMultigraph (D i)) (k i)) := by
    simpa [k] using hnonempty
  have hside := mckayWormald_eventually_fixedD_endpoint_sideConditions
    l n k D (fun i => mckayWormaldDoubleProfileMultigraph (D i))
    hM' hHsmall hJsmall' hnonempty'
  have hside' : ∀ᶠ i in l,
      0 < (∑ v : Fin (n i), d) / 2 ∧
      1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d) ∧
      ∀ x x' : Fin (n i),
        2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph (D i)) +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔ SimpleGraph.edge x x')) (fun _ : Fin (n i) => d) + 1) ≤
            (∑ v : Fin (n i), d) / 2 ∧
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((D i) ⊔ SimpleGraph.edge x x')) (fun _ : Fin (n i) => d) ≤
          (∑ v : Fin (n i), d) / 2 := by
    simpa [k] using hside
  have hweighted :=
    mckayWormald_eventually_fixedD_weightedOrderedEdge_exists_relativeError
      l n d D hM hHsmall hJsmall hnonempty
  filter_upwards [hside', hweighted] with i hsidei hweightedi
  rcases hsidei with ⟨hMpos, hg, hendpoint⟩
  rcases hweightedi with ⟨r, hsum, hr⟩
  let valid : (Fin (n i) × Fin (n i)) → Prop := fun e =>
    e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2
  let w : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    (((D i).degree e.1 * (D i).degree e.2 : ℕ) : ℝ)
  let A : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph (D i))
      (mckayWormaldSingleEdgeMultigraph e.1 e.2)
      (fun _ : Fin (n i) => d)
  let M : ℕ := (∑ _v : Fin (n i), d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin (n i) => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport (D i))
  let q : ℕ := g * (g + ell)
  let B : ℝ := 40 * (q : ℝ) / (M : ℝ)
  have hMreal : (0 : ℝ) < M := by
    exact_mod_cast hMpos
  have hden : 0 < (∑ _v : Fin (n i), d) / 2 -
      2 * (D i).edgeFinset.card := by
    have hsumpos : 0 < ∑ _v : Fin (n i), d := by omega
    have hnpos : 0 < n i := by
      by_contra hn
      have hnzero : n i = 0 := by omega
      simp [hnzero] at hsumpos
    let v₀ : Fin (n i) := ⟨0, hnpos⟩
    have hmass := (hendpoint v₀ v₀).1
    have hdouble := mckayWormaldDoubleProfileMultigraph_edgeCount_eq (D i)
    rw [hdouble] at hmass
    omega
  have hA_nonneg (e : Fin (n i) × Fin (n i)) (he : valid e) :
      0 ≤ A e := by
    have hdenReal : (0 : ℝ) <
        (((∑ _v : Fin (n i), d) / 2 -
          2 * (D i).edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hden
    dsimp [A]
    rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge
      (d := d) (D i) e.1 e.2 he.1 he.2]
    positivity
  have hw_nonneg (e : Fin (n i) × Fin (n i)) : 0 ≤ w e := by
    dsimp [w]
    positivity
  have hgammaEndpoint (e : Fin (n i) × Fin (n i)) :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge e.1 e.2))
          (fun _ : Fin (n i) => d) ≤ 4 * q := by
    have hgamma :=
      mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
        (D i) e.1 e.2 (fun _ : Fin (n i) => d)
    have hbase :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport (D i))
            (fun _ : Fin (n i) => d) = 1 + g + q := by
      simp [mckayWormaldLoopUpperCollisionScale, q, g, ell]
      ring
    have hqg : g ≤ q := by
      dsimp [q]
      nlinarith
    have hqone : 1 ≤ q := le_trans hg hqg
    rw [hbase] at hgamma
    omega
  have hrB (e : Fin (n i) × Fin (n i)) (he : valid e) :
      |r e| ≤ B := by
    have hscale := hgammaEndpoint e
    have hscaleReal :
        (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge e.1 e.2))
          (fun _ : Fin (n i) => d) : ℝ) ≤ (4 * q : ℝ) := by
      exact_mod_cast hscale
    have hpoint := hr e he.1 he.2
    calc
      |r e| ≤ 10 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((D i) ⊔ SimpleGraph.edge e.1 e.2))
          (fun _ : Fin (n i) => d) : ℝ)) / (M : ℝ) := by
        simpa [M] using hpoint
      _ ≤ 10 * (4 * q : ℝ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hscaleReal (by norm_num)
        · exact le_of_lt hMreal
      _ = B := by
        dsimp [B]
        ring
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have ha : ∀ e ∈ Finset.univ.filter valid, 0 ≤ w e * A e := by
    intro e he
    have hevalid := (Finset.mem_filter.mp he).2
    exact mul_nonneg (hw_nonneg e) (hA_nonneg e hevalid)
  have hr' : ∀ e ∈ Finset.univ.filter valid, |r e| ≤ B := by
    intro e he
    exact hrB e (Finset.mem_filter.mp he).2
  rcases mckayWormald_finite_weighted_relativeError_exists
      (s := Finset.univ.filter valid) (a := fun e => w e * A e)
      (r := r) (B := B) ha hr' hB with ⟨R, hRsum, hRbound⟩
  refine ⟨R, ?_, ?_⟩
  · calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ e : {e : Fin (n i) × Fin (n i) // S.1.Adj e.1 e.2},
          (D i).degree e.1.1 * (D i).degree e.1.2 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e ∈ Finset.univ.filter valid, w e * (A e * (1 + r e)) := by
          simpa [valid, w, A] using hsum
      _ = ∑ e ∈ Finset.univ.filter valid, (w e * A e) * (1 + r e) := by
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = (∑ e ∈ Finset.univ.filter valid, w e * A e) * (1 + R) := hRsum
      _ = (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 * (D i).degree e.2 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d)) * (1 + R) := by
        simp [valid, w, A]
  · simpa [B, M, q, g, ell] using hRbound

end
end
end Games.FeigeKilian
