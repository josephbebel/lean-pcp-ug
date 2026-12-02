import Games.FeigeKilian.McKayWormald.Lemma34.WeightedAggregate

/-!
# McKay--Wormald: two prescribed support edges in a fixed-`D` fiber

The overlap term of the reverse-switching count `Y₃` has two simultaneous conditions that given
pairs are links.  For a fixed double-link graph `D`, each condition holds either in `D` or in the
residual simple graph `S`.  This file proves the exact double-counting identity that rewrites the
weighted count as a sum over pairs of the residual class containing both support edges.  The
asymptotic estimate for this class is
`mckayWormald_eventually_fixedD_twoSupport_probability_exists_relativeError`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Clean residual graphs `S` in which both prescribed ordered pairs are edges of the support
`D ⊔ S`.  The ordered pairs may coincide; the reverse-switching statements that use this class
impose their own distinctness conditions. -/
def mckayWormaldCleanResidualGraphWithTwoSupportEdges {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (e f : Fin n × Fin n) :=
  {S : mckayWormaldCleanResidualGraph (d := d) D //
    (D.Adj e.1 e.2 ∨ S.1.Adj e.1 e.2) ∧
      (D.Adj f.1 f.2 ∨ S.1.Adj f.1 f.2)}

noncomputable instance mckayWormaldCleanResidualGraphWithTwoSupportEdgesFintype
    {n d : ℕ} (D : SimpleGraph (Fin n)) (e f : Fin n × Fin n) :
    Fintype (mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e f) := by
  classical
  unfold mckayWormaldCleanResidualGraphWithTwoSupportEdges
  infer_instance

/-- Double counting for two simultaneous support edges: summing `w` over pairs (residual graph `S`,
ordered pair of pairs supported by `D ⊔ S`) equals summing `w` over all pairs of pairs, each times
the number of residual graphs supporting both. -/
theorem mckayWormaldCleanResidualGraph_weightedTwoSupportEdge_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ e : {e : (Fin n × Fin n) × (Fin n × Fin n) //
          (D.Adj e.1.1 e.1.2 ∨ S.1.Adj e.1.1 e.1.2) ∧
            (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)},
        w e.1) =
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        w e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithTwoSupportEdges
              (d := d) D e.1 e.2) := by
  let E := (Fin n × Fin n) × (Fin n × Fin n)
  let A :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      {e : E //
        (D.Adj e.1.1 e.1.2 ∨ S.1.Adj e.1.1 e.1.2) ∧
          (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)}
  let B :=
    Σ e : E,
      mckayWormaldCleanResidualGraphWithTwoSupportEdges (d := d) D e.1 e.2
  let e : A ≃ B :=
    { toFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      invFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      left_inv := by
        rintro ⟨S, e⟩
        rfl
      right_inv := by
        rintro ⟨e, S⟩
        rfl }
  let f : A → ℕ := fun z => w z.2.1
  let g : B → ℕ := fun z => w z.1
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ e : {e : E //
          (D.Adj e.1.1 e.1.2 ∨ S.1.Adj e.1.1 e.1.2) ∧
            (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)},
          w e.1) =
        ∑ z : A, f z := by
      rw [Fintype.sum_sigma]
    _ = ∑ z : B, g z := by
      exact Fintype.sum_equiv e f g (by intro z; rfl)
    _ = ∑ e : E,
        w e *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithTwoSupportEdges
              (d := d) D e.1 e.2) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      have hsum :
          (∑ _ : mckayWormaldCleanResidualGraphWithTwoSupportEdges
              (d := d) D e.1 e.2,
            w e) =
          Fintype.card
              (mckayWormaldCleanResidualGraphWithTwoSupportEdges
                (d := d) D e.1 e.2) * w e := by
        simp
      rw [hsum]
      ring

/-- The double-counting identity divided by the number of clean residual graphs: the conditional
average of the weighted two-support count is the `w`-weighted sum of the two-support
probabilities. -/
theorem mckayWormaldCleanResidualGraph_weightedTwoSupportEdge_conditionalExpectation
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (w : ((Fin n × Fin n) × (Fin n × Fin n)) → ℕ)
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ e : {e : (Fin n × Fin n) × (Fin n × Fin n) //
          (D.Adj e.1.1 e.1.2 ∨ S.1.Adj e.1.1 e.1.2) ∧
            (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)},
        w e.1 : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
        (w e : ℝ) *
          ((Fintype.card
              (mckayWormaldCleanResidualGraphWithTwoSupportEdges
                (d := d) D e.1 e.2) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
  have hcardR :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hsum := mckayWormaldCleanResidualGraph_weightedTwoSupportEdge_incidence (d := d) D w
  have hsumR :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ e : {e : (Fin n × Fin n) × (Fin n × Fin n) //
            (D.Adj e.1.1 e.1.2 ∨ S.1.Adj e.1.1 e.1.2) ∧
              (D.Adj e.2.1 e.2.2 ∨ S.1.Adj e.2.1 e.2.2)},
          w e.1 : ℕ) : ℝ) =
        ∑ e : (Fin n × Fin n) × (Fin n × Fin n),
          ((w e * Fintype.card
            (mckayWormaldCleanResidualGraphWithTwoSupportEdges
              (d := d) D e.1 e.2) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  field_simp [hcardR]

end
end
end Games.FeigeKilian
