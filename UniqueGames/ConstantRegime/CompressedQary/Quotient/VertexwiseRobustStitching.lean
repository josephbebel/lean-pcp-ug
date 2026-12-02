import UniqueGames.ConstantRegime.CompressedQary.Quotient.VertexwiseStitching

/-!
# Robust vertexwise quotient stitching frontier

This file formalizes the robust vertexwise decoding interface and the sampler-facing
bookkeeping for the mixed-Grassmann route.  The weak dense-hitting decoder is also recorded as
insufficient for the final constant soundness budget.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/--
The weak dense-hitting vertexwise decoder cannot close the quotient-collision budget.

If the list size is at least `Q / η` and the collision probability is `1 / Q`, then the
list-pair collision budget is already at least `1` for `0 < η ≤ 1`.
-/
theorem weakVertexwiseListCollisionBudget_obstruction
    {Q η χ L : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hQ1 : 1 ≤ Q)
    (hχ : χ = 1 / Q)
    (hL : Q / η ≤ L) :
    1 ≤ L ^ 2 * χ := by
  subst χ
  have hQ0 : 0 < Q := by linarith
  have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη0
  have hη2_le_one : η ^ 2 ≤ 1 := by nlinarith
  have hL_nonneg : 0 ≤ L := by
    have hQ_divη_pos : 0 < Q / η := div_pos hQ0 hη0
    linarith
  have hsq : (Q / η) ^ 2 ≤ L ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hL hL (le_of_lt (div_pos hQ0 hη0)) hL_nonneg
  have hbase : 1 ≤ (Q / η) ^ 2 * (1 / Q) := by
    have hdiv : 1 ≤ Q / (η ^ 2) := by
      rw [le_div_iff₀ hη2_pos]
      nlinarith
    have heq : (Q / η) ^ 2 * (1 / Q) = Q / (η ^ 2) := by
      field_simp [hQ0.ne', hη0.ne']
    rw [heq]
    exact hdiv
  have hχ_nonneg : 0 ≤ 1 / Q := div_nonneg (by norm_num) (le_of_lt hQ0)
  have hbudget := mul_le_mul_of_nonneg_right hsq hχ_nonneg
  exact le_trans hbase hbudget

/--
Robust high-consistency quotient-Grassmann decoder at a single outer vertex.

The important difference from the weak list decoder is that the miss bound is explicit and small,
while the intended `listSize` is independent of the quotient fiber size.  The concrete robust
Grassmann agreement theorem should instantiate this structure.
-/
structure VertexwiseQuotientGrassmannRobustDecoding
    (q r : ℕ) [NeZero q] where
  listSize : ℝ → ℝ → ℕ
  miss : ℝ → ℝ → ℝ
  decode :
    ∀ {dim : ℕ}
      (Obs : QuotientObservationSystem q dim r)
      {ξ η : ℝ},
      0 < η →
      0 ≤ ξ →
      1 - ξ ≤ Obs.consistencyValue →
        ∃ L : Finset (AffineLabelSpace q dim),
          L.card ≤ listSize ξ η ∧
          Obs.missedMassBy L ≤ miss ξ η
  miss_small :
    ∀ {ξ η : ℝ}, 0 ≤ ξ → 0 < η → miss ξ η ≤ η

namespace VertexwiseQuotientGrassmannRobustDecoding

variable {q dim r : ℕ} [NeZero q]

/-- The robust interface immediately supplies the small-miss list used by stitching. -/
theorem exists_list_missedMass_le_eta
    (D : VertexwiseQuotientGrassmannRobustDecoding q r)
    (Obs : QuotientObservationSystem q dim r)
    {ξ η : ℝ}
    (hη0 : 0 < η)
    (hξ0 : 0 ≤ ξ)
    (hcons : 1 - ξ ≤ Obs.consistencyValue) :
    ∃ L : Finset (AffineLabelSpace q dim),
      L.card ≤ D.listSize ξ η ∧ Obs.missedMassBy L ≤ η := by
  rcases D.decode Obs hη0 hξ0 hcons with ⟨L, hLcard, hmiss⟩
  exact ⟨L, hLcard, le_trans hmiss (D.miss_small hξ0 hη0)⟩

end VertexwiseQuotientGrassmannRobustDecoding

/--
Robust vertexwise decoding closes the abstract projection stitching step once the collision and
outer-list terms are supplied.

This is the formal sampler-facing consequence of the robust vertexwise theorem:
compatible projection mass is bounded by two robust miss terms, the list-pair quotient collision
loss, and the outer list value.
-/
theorem projectionCompatibleMass_le_outerListValue_of_robustVertexwiseDecoding
    {q r : ℕ} [NeZero q]
    (D : VertexwiseQuotientGrassmannRobustDecoding q r)
    {E : Type*} [Fintype E] (w : E → NNReal)
    (Compatible LeftMiss RightMiss FalseCollision OuterListSat : E → Prop)
    [DecidablePred Compatible] [DecidablePred LeftMiss] [DecidablePred RightMiss]
    [DecidablePred FalseCollision] [DecidablePred OuterListSat]
    {ξ η χ outerListValue : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hη0 : 0 < η)
    (hpoint :
      ∀ e, Compatible e →
        LeftMiss e ∨ RightMiss e ∨ FalseCollision e ∨ OuterListSat e)
    (hleft : CompatibleEdgeMass.weightedMass w LeftMiss ≤ D.miss ξ η)
    (hright : CompatibleEdgeMass.weightedMass w RightMiss ≤ D.miss ξ η)
    (hcollision :
      CompatibleEdgeMass.weightedMass w FalseCollision ≤
        ((D.listSize ξ η : ℝ) ^ 2) * χ)
    (houter :
      CompatibleEdgeMass.weightedMass w OuterListSat ≤ outerListValue) :
    CompatibleEdgeMass.weightedMass w Compatible ≤
      2 * η + ((D.listSize ξ η : ℝ) ^ 2) * χ + outerListValue := by
  have hmiss_small : D.miss ξ η ≤ η := D.miss_small hξ0 hη0
  have hleft_eta : CompatibleEdgeMass.weightedMass w LeftMiss ≤ η :=
    le_trans hleft hmiss_small
  have hright_eta : CompatibleEdgeMass.weightedMass w RightMiss ≤ η :=
    le_trans hright hmiss_small
  have hstitch :=
    projectionCompatibleMass_le_outerListValue_of_vertexwiseStitching
      w Compatible LeftMiss RightMiss FalseCollision OuterListSat
      hpoint hleft_eta hright_eta hcollision houter
  nlinarith

end

end UniqueGames.ConstantRegime
