import UniqueGames.ConstantRegime.CompressedQary.Incidence.Sampler

/-!
# Soundness composition for the affine-projection incidence sampler

This file proves the soundness-composition layer for the corrected incidence sampler.  The local
quotient-table decoder remains an explicit pointwise hypothesis; the rest is finite averaging,
dense-fiber cover, incidence marginal transfer, and ordinary outer soundness.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

open scoped BigOperators

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/--
An edge explained by root lists is list-satisfied by the induced affine-projection outer lists.
-/
theorem explainedByRootLists_implies_outer_list_satisfied
    (LU : G.U → Finset (AffineLabelSpace q G.a))
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {e : AffineProjectionIncidenceCompressedEdge G r}
    (hexpl :
      CompatibleEdgeMass.explainedCompatibleByRootLists
        (fun e : AffineProjectionIncidenceCompressedEdge G r => e.u)
        Compatible
        (fun e => e.compatibleFiber (decoded e))
        LU e) :
    G.listSatisfied LU (G.rightListsFromLeft LU) e.u e.k := by
  classical
  rcases hexpl with ⟨_hcompat, hnotdisj⟩
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨lam, hlamLU, hlamFiber⟩
  exact compatibleFiber_hit_implies_outer_list_satisfied LU hlamLU hlamFiber

/--
Incidence-sampler soundness after the local decoder and before applying ordinary outer soundness.

The theorem returns the bounded left lists extracted from compatible decoded mass.
-/
theorem exists_leftLists_value_le_tau_eta_outerListValue
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {τ η : ℝ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (hmass_le_one : CompatibleEdgeMass.weightedMass w Compatible ≤ 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedValue w localValue ≤
          τ + (1 - τ) * (η + G.listValue LU (G.rightListsFromLeft LU)) := by
  classical
  rcases exists_leftLists_with_compatibleMass_le_eta_add_explainedMass
      (G := G) (r := r) w Compatible decoded hη0 hmass_le_one with
    ⟨LU, hLUcard, hmass⟩
  let Explained : AffineProjectionIncidenceCompressedEdge G r → Prop :=
    CompatibleEdgeMass.explainedCompatibleByRootLists
      (fun e : AffineProjectionIncidenceCompressedEdge G r => e.u)
      Compatible
      (fun e => e.compatibleFiber (decoded e))
      LU
  have hpoint :
      ∀ e : AffineProjectionIncidenceCompressedEdge G r,
        Explained e → G.listSatisfied LU (G.rightListsFromLeft LU) e.u e.k := by
    intro e hexpl
    exact explainedByRootLists_implies_outer_list_satisfied LU Compatible decoded hexpl
  have hexpl_le :
      CompatibleEdgeMass.weightedMass w Explained ≤
        G.listValue LU (G.rightListsFromLeft LU) :=
    explainedCompatibleMass_le_outerListValue_incidence
      (G := G) (r := r) w LU Explained hmarg hpoint
  have htransfer :
      CompatibleEdgeMass.weightedMass w Compatible ≤
        η + G.listValue LU (G.rightListsFromLeft LU) := by
    nlinarith
  refine ⟨LU, hLUcard, ?_⟩
  exact CompatibleEdgeMass.compressedValue_le_tau_add_outerListValue
    w localValue Compatible hsum hτ1 hlocal htransfer

/--
Incidence-sampler soundness after applying ordinary affine-projection outer soundness.

The right lists are induced from the extracted left lists, so the right-list size is
`B * quotientFiberCoverListSize q r η`.
-/
theorem exists_leftLists_value_le_tau_eta_outerSound
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {τ η s : ℝ} {B : ℕ}
    (hη0 : 0 < η)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (hmass_le_one : CompatibleEdgeMass.weightedMass w Compatible ≤ 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedValue w localValue ≤
          τ + (1 - τ) *
            (η + (quotientFiberCoverListSize q r η : ℝ) *
              ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s) := by
  classical
  rcases exists_leftLists_value_le_tau_eta_outerListValue
      (G := G) (r := r) w localValue Compatible decoded hη0 hsum hτ1 hlocal
      hmass_le_one hmarg with
    ⟨LU, hLUcard, hvalue⟩
  have hLUcardNat : ∀ u : G.U, (LU u).card ≤ quotientFiberCoverListSize q r η := by
    intro u
    exact_mod_cast hLUcard u
  have hlist :
      G.listValue LU (G.rightListsFromLeft LU) ≤
        (quotientFiberCoverListSize q r η : ℝ) *
          ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s := by
    exact G.listValue_rightListsFromLeft_le_of_ordinarySound
      LU hLUcardNat hright hSound le_rfl
  have hcoef : 0 ≤ 1 - τ := by linarith
  have hinside :
      η + G.listValue LU (G.rightListsFromLeft LU) ≤
        η + (quotientFiberCoverListSize q r η : ℝ) *
          ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hinside hcoef
  refine ⟨LU, hLUcard, ?_⟩
  nlinarith

/-- The `δ/4, δ/4, δ/4` budget closes the final soundness expression. -/
theorem tau_add_one_sub_tau_mul_eta_outer_le_delta
    {τ η A δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ δ / 4)
    (hη0 : 0 ≤ η) (hη : η ≤ δ / 4)
    (hA0 : 0 ≤ A) (hA : A ≤ δ / 4) :
    τ + (1 - τ) * (η + A) ≤ δ := by
  have hx0 : 0 ≤ η + A := by nlinarith
  have hcoef_le_one : 1 - τ ≤ 1 := by linarith
  have hmul_le : (1 - τ) * (η + A) ≤ η + A := by
    exact mul_le_of_le_one_left hx0 hcoef_le_one
  nlinarith

/--
Incidence soundness with the final `δ/4` parameter budget.

If local error, fiber-cover loss, and the outer list-soundness contribution are each at most
`δ / 4`, then every labeling has value at most `δ`.
-/
theorem exists_leftLists_value_le_delta_of_outerSound_budget
    (w : AffineProjectionIncidenceCompressedEdge G r → NNReal)
    (localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {τ η s δ : ℝ} {B : ℕ}
    (hδ0 : 0 ≤ δ)
    (hτ0 : 0 ≤ τ) (hτδ : τ ≤ δ / 4)
    (hη0 : 0 < η) (hηδ : η ≤ δ / 4)
    (hs0 : 0 ≤ s)
    (houterBudget :
      (quotientFiberCoverListSize q r η : ℝ) *
          ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s ≤ δ / 4)
    (hsum : (∑ e : AffineProjectionIncidenceCompressedEdge G r, (w e : ℝ)) = 1)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (hmass_le_one : CompatibleEdgeMass.weightedMass w Compatible ≤ 1)
    (hmarg : IncidenceMarginalDominated (G := G) (r := r) w)
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedValue w localValue ≤ δ := by
  classical
  rcases exists_leftLists_value_le_tau_eta_outerSound
      (G := G) (r := r) w localValue Compatible decoded hη0 hsum hτ1 hlocal
      hmass_le_one hmarg hright hSound with
    ⟨LU, hLUcard, hvalue⟩
  have hA0 :
      0 ≤ (quotientFiberCoverListSize q r η : ℝ) *
          ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s := by
    positivity
  have hbudgetClosed :
      τ + (1 - τ) *
          (η + (quotientFiberCoverListSize q r η : ℝ) *
            ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s) ≤ δ := by
    exact tau_add_one_sub_tau_mul_eta_outer_le_delta hδ0 hτ0 hτδ
      (le_of_lt hη0) hηδ hA0 houterBudget
  refine ⟨LU, hLUcard, ?_⟩
  exact le_trans hvalue hbudgetClosed

/-- Canonical uniform incidence weights have total mass one when the edge type is nonempty. -/
theorem uniformWeight_sum_eq_one
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)] :
    (∑ e : AffineProjectionIncidenceCompressedEdge G r,
      (uniformWeight (G := G) (r := r) e : ℝ)) = 1 := by
  unfold uniformWeight
  simp [Finset.sum_const, nsmul_eq_mul]
  change (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ) *
      (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ)⁻¹ = 1
  field_simp [Fintype.card_ne_zero]

/-- Canonical uniform incidence weighted mass is at most one. -/
theorem uniformWeight_weightedMass_le_one
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    (P : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred P] :
    CompatibleEdgeMass.weightedMass (uniformWeight (G := G) (r := r)) P ≤ 1 := by
  classical
  rw [uniformWeight_weightedMass_eq_avg]
  unfold Probability.avg
  have hsum_le :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r, if P e then (1 : ℝ) else 0) ≤
        ∑ _e : AffineProjectionIncidenceCompressedEdge G r, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro e _
    by_cases h : P e <;> simp [h]
  have hcard_pos : (0 : ℝ) < Fintype.card (AffineProjectionIncidenceCompressedEdge G r) := by
    exact_mod_cast Fintype.card_pos
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hcard_pos)
  have hone :
      (∑ _e : AffineProjectionIncidenceCompressedEdge G r, (1 : ℝ)) /
        (Fintype.card (AffineProjectionIncidenceCompressedEdge G r) : ℝ) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith

/-- Uniform-weight specialization of incidence soundness before ordinary outer soundness. -/
theorem exists_leftLists_uniformValue_le_tau_eta_outerListValue
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    [Nonempty (QuotientPatch q G.b r)]
    (localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {τ η : ℝ}
    (hη0 : 0 < η)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0)) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedValue (uniformWeight (G := G) (r := r)) localValue ≤
          τ + (1 - τ) * (η + G.listValue LU (G.rightListsFromLeft LU)) := by
  exact exists_leftLists_value_le_tau_eta_outerListValue
    (G := G) (r := r) (uniformWeight (G := G) (r := r)) localValue Compatible decoded
    hη0 uniformWeight_sum_eq_one hτ1 hlocal
    (uniformWeight_weightedMass_le_one Compatible)
    uniformWeight_incidenceMarginalDominated

/-- Uniform-weight specialization of incidence soundness after ordinary outer soundness. -/
theorem exists_leftLists_uniformValue_le_tau_eta_outerSound
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    [Nonempty (QuotientPatch q G.b r)]
    (localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {τ η s : ℝ} {B : ℕ}
    (hη0 : 0 < η)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedValue (uniformWeight (G := G) (r := r)) localValue ≤
          τ + (1 - τ) *
            (η + (quotientFiberCoverListSize q r η : ℝ) *
              ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s) := by
  exact exists_leftLists_value_le_tau_eta_outerSound
    (G := G) (r := r) (uniformWeight (G := G) (r := r)) localValue Compatible decoded
    hη0 uniformWeight_sum_eq_one hτ1 hlocal
    (uniformWeight_weightedMass_le_one Compatible)
    uniformWeight_incidenceMarginalDominated hright hSound

/-- Uniform-weight specialization with the final `δ/4` soundness budget. -/
theorem exists_leftLists_uniformValue_le_delta_of_outerSound_budget
    [Nonempty (AffineProjectionIncidenceCompressedEdge G r)]
    [Nonempty (QuotientPatch q G.b r)]
    (localValue : AffineProjectionIncidenceCompressedEdge G r → ℝ)
    (Compatible : AffineProjectionIncidenceCompressedEdge G r → Prop) [DecidablePred Compatible]
    (decoded : AffineProjectionIncidenceCompressedEdge G r → SmallLabelSpace q r)
    {τ η s δ : ℝ} {B : ℕ}
    (hδ0 : 0 ≤ δ)
    (hτ0 : 0 ≤ τ) (hτδ : τ ≤ δ / 4)
    (hη0 : 0 < η) (hηδ : η ≤ δ / 4)
    (hs0 : 0 ≤ s)
    (houterBudget :
      (quotientFiberCoverListSize q r η : ℝ) *
          ((B * quotientFiberCoverListSize q r η : ℕ) : ℝ) * s ≤ δ / 4)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (hright : G.RightDegreeBound B)
    (hSound :
      ∀ labU : G.LeftLabeling, ∀ labV : G.RightLabeling, G.value labU labV ≤ s) :
    ∃ LU : G.U → Finset (AffineLabelSpace q G.a),
      (∀ u : G.U, ((LU u).card : ℝ) ≤ (quotientFiberCoverListSize q r η : ℝ)) ∧
        CompatibleEdgeMass.weightedValue (uniformWeight (G := G) (r := r)) localValue ≤ δ := by
  exact exists_leftLists_value_le_delta_of_outerSound_budget
    (G := G) (r := r) (uniformWeight (G := G) (r := r)) localValue Compatible decoded
    hδ0 hτ0 hτδ hη0 hηδ hs0 houterBudget uniformWeight_sum_eq_one hτ1 hlocal
    (uniformWeight_weightedMass_le_one Compatible)
    uniformWeight_incidenceMarginalDominated hright hSound

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
