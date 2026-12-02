import Games.FeigeKilian.McKayWormald.Lemma34.ResidualProbability

/-!
# McKay--Wormald: weighted fixed-`D` edge incidence

The residual graph remains averaged over the full clean fixed-`D` carrier while
the prescribed ordered edge is exposed.  This is the exact sum-level reindexing
that retains the `deg_D(v) deg_D(w)` weight in the McKay--Wormald Lemma 3.4
aggregate.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Reindexes the weighted residual edge-incidence aggregate by its ordered endpoints.  The
left side is the sum over residual graphs and their edges; the right side exposes the number of
clean residual graphs containing each prescribed ordered edge. -/
theorem mckayWormaldCleanResidualGraph_weightedOrderedEdge_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ e : {e : Fin n × Fin n // S.1.Adj e.1 e.2},
        D.degree e.1.1 * D.degree e.1.2) =
      ∑ e : Fin n × Fin n,
        D.degree e.1 * D.degree e.2 *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) := by
  let A :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      {e : Fin n × Fin n // S.1.Adj e.1 e.2}
  let B :=
    Σ e : Fin n × Fin n,
      mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2
  let e : A ≃ B :=
    { toFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      invFun := fun z => ⟨z.2.1, ⟨z.1, z.2.2⟩⟩
      left_inv := by
        rintro ⟨S, e⟩
        rfl
      right_inv := by
        rintro ⟨e, S⟩
        rfl }
  let f : A → ℕ := fun z =>
    D.degree z.2.1.1 * D.degree z.2.1.2
  let g : B → ℕ := fun z => D.degree z.1.1 * D.degree z.1.2
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ e : {e : Fin n × Fin n // S.1.Adj e.1 e.2},
          D.degree e.1.1 * D.degree e.1.2) =
        ∑ z : A, f z := by
      rw [Fintype.sum_sigma]
    _ = ∑ z : B, g z := by
      exact Fintype.sum_equiv e f g (by intro z; rfl)
    _ = ∑ e : Fin n × Fin n,
        D.degree e.1 * D.degree e.2 *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      have hsum :
          (∑ _ : mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2,
            D.degree e.1 * D.degree e.2) =
          Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2) *
            (D.degree e.1 * D.degree e.2) := by
        simp
      rw [hsum]
      ring

/-- The `P₁` residual-degree aggregate, reindexed by its ordered residual edge.  The left side
keeps the fixed-`D` clean residual graph and its vertex degree; the right side exposes the
prescribed-edge carrier needed for the Lemma 3.4 probability estimate. -/
theorem mckayWormaldCleanResidualGraph_weightedResidualDegree_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ v : Fin n, D.degree v * S.1.degree v) =
      ∑ e : Fin n × Fin n,
        D.degree e.1 *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) := by
  have hdegree (S : mckayWormaldCleanResidualGraph (d := d) D) (v : Fin n) :
      S.1.degree v =
        Fintype.card {w : Fin n // S.1.Adj v w} := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    rw [← Fintype.card_subtype]
  have hweight (S : mckayWormaldCleanResidualGraph (d := d) D) (v : Fin n) :
      D.degree v * S.1.degree v =
        ∑ w : {w : Fin n // S.1.Adj v w}, D.degree v := by
    rw [hdegree]
    simp
    ring
  let A :=
    Σ S : mckayWormaldCleanResidualGraph (d := d) D,
      Σ v : Fin n, {w : Fin n // S.1.Adj v w}
  let B :=
    Σ e : Fin n × Fin n,
      mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2
  let e : A ≃ B :=
    { toFun := fun z =>
        ⟨⟨z.2.1, z.2.2.1⟩, ⟨z.1, z.2.2.2⟩⟩
      invFun := fun z =>
        ⟨z.2.1, z.1.1, ⟨z.1.2, z.2.2⟩⟩
      left_inv := by
        rintro ⟨S, v, w⟩
        rfl
      right_inv := by
        rintro ⟨⟨v, w⟩, S⟩
        rfl }
  let f : A → ℕ := fun z => D.degree z.2.1
  let g : B → ℕ := fun z => D.degree z.1.1
  have houter :
      (∑ z : A, f z) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ z : (Σ v : Fin n, {w : Fin n // S.1.Adj v w}),
            f ⟨S, z⟩ := by
    exact Fintype.sum_sigma f
  have hinner (S : mckayWormaldCleanResidualGraph (d := d) D) :
      (∑ z : (Σ v : Fin n, {w : Fin n // S.1.Adj v w}),
          f ⟨S, z⟩) =
        ∑ v : Fin n,
          ∑ w : {w : Fin n // S.1.Adj v w}, D.degree v := by
    change
      (∑ z : (Σ v : Fin n, {w : Fin n // S.1.Adj v w}), D.degree z.1) =
        ∑ v : Fin n,
          ∑ w : {w : Fin n // S.1.Adj v w}, D.degree v
    rw [Fintype.sum_sigma]
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v * S.1.degree v) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ v : Fin n,
            ∑ w : {w : Fin n // S.1.Adj v w}, D.degree v := by
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro v hv
      exact hweight S v
    _ = ∑ z : A, f z := by
      symm
      calc
        (∑ z : A, f z) =
            ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
              ∑ z : (Σ v : Fin n, {w : Fin n // S.1.Adj v w}),
                f ⟨S, z⟩ := houter
        _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ v : Fin n,
              ∑ w : {w : Fin n // S.1.Adj v w}, D.degree v := by
          apply Finset.sum_congr rfl
          intro S hS
          exact hinner S
    _ = ∑ z : B, g z := by
      exact Fintype.sum_equiv e f g (by intro z; rfl)
    _ = ∑ e : Fin n × Fin n,
        D.degree e.1 *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      have hsum :
          (∑ _ : mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2,
            D.degree e.1) =
          Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2) *
            D.degree e.1 := by
        simp
      rw [hsum]
      ring

/-- Dividing the residual-degree incidence by the clean fixed-`D` carrier gives the
conditional endpoint average used in the `P₁` row of Lemma 3.5. -/
theorem mckayWormaldCleanResidualGraph_weightedResidualDegree_conditionalExpectation
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ v : Fin n, D.degree v * S.1.degree v : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      ∑ e : Fin n × Fin n,
        ((D.degree e.1 : ℕ) : ℝ) *
          ((Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
  have hcardR :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hsum :=
    mckayWormaldCleanResidualGraph_weightedResidualDegree_incidence (d := d) D
  have hsumR :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v * S.1.degree v : ℕ) : ℝ) =
        ∑ e : Fin n × Fin n,
          ((D.degree e.1 : ℕ) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2) : ℕ) := by
    exact_mod_cast hsum
  rw [hsumR]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  field_simp [hcardR]

/-- The weighted residual incidence becomes a conditional endpoint average after dividing by the
full clean fixed-`D` carrier; this is the normalized aggregate used in the McKay--Wormald Lemma
3.4/3.5 estimate. -/
theorem mckayWormaldCleanResidualGraph_weightedOrderedEdge_conditionalExpectation
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ e : {e : Fin n × Fin n // S.1.Adj e.1 e.2},
        D.degree e.1.1 * D.degree e.1.2 : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      ∑ e : Fin n × Fin n,
        ((D.degree e.1 * D.degree e.2 : ℕ) : ℝ) *
          ((Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
  have hcardR :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hsum :=
    mckayWormaldCleanResidualGraph_weightedOrderedEdge_incidence (d := d) D
  have hsumR :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ e : {e : Fin n × Fin n // S.1.Adj e.1 e.2},
          D.degree e.1.1 * D.degree e.1.2 : ℕ) : ℝ) =
        ∑ e : Fin n × Fin n,
          ((D.degree e.1 * D.degree e.2 : ℕ) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2) : ℕ) := by
    exact_mod_cast hsum
  rw [hsumR]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e he
  field_simp [hcardR]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- The fixed-`D` aggregate used in the `P₁` row of McKay--Wormald Lemma 3.5.  The left side keeps
the pairing in the fixed double-link fibre and weights a vertex by `deg_D(v)` times its residual
degree.  The clean profile identity then exposes the term `r (k_v - 2 r)` without replacing the
class average by a pointwise regular value. -/
theorem mckayWormaldDoubleLinkFiber_weightedResidualDegree_eq_profile_correction
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldDoubleLinkFiber i D,
      ∑ v : Fin n,
        D.degree v *
          (mckayWormaldSingleLinkGraph p.1.1.1).degree v) =
      Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        (∑ v : Fin n, D.degree v * (d - 2 * D.degree v)) := by
  calc
    (∑ p : mckayWormaldDoubleLinkFiber i D,
        ∑ v : Fin n,
          D.degree v *
            (mckayWormaldSingleLinkGraph p.1.1.1).degree v) =
        ∑ p : mckayWormaldDoubleLinkFiber i D,
          ∑ v : Fin n, D.degree v * (d - 2 * D.degree v) := by
      apply Finset.sum_congr rfl
      intro p hp
      let S : SimpleGraph (Fin n) :=
        mckayWormaldSingleLinkGraph p.1.1.1
      let p' : mckayWormaldDoubleLinkSingleLinkFiber i D S :=
        ⟨p, rfl⟩
      apply Finset.sum_congr rfl
      intro v hv
      have hprofile : S.degree v + 2 * D.degree v = d :=
        mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
          i D S hloop htriple p' v
      have hdegreeS : S.degree v = d - 2 * D.degree v := by
        omega
      have hdegree :
          (mckayWormaldSingleLinkGraph p.1.1.1).degree v =
            d - 2 * D.degree v := by
        change S.degree v = d - 2 * D.degree v
        exact hdegreeS
      rw [hdegree]
    _ = Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        (∑ v : Fin n, D.degree v * (d - 2 * D.degree v)) := by
      simp

end
end
end Games.FeigeKilian
