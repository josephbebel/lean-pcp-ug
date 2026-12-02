import Games.FeigeKilian.McKayWormald.P1.ClassAggregate

/-!
# McKay--Wormald: one relative error for the class-level `P₁` sum

In Lemma 4.4 of McKay--Wormald, the class-level `P₁` count is a sum over double-link graphs `D`,
and for each `D` the fixed-`D` count equals its main term times `1 + R_D` with `|R_D| ≤ B`. This
file applies the finite weighted relative-error estimate to the `D` sum, producing a single
relative error `R` with `|R| ≤ B` for the whole class, while keeping the ordered cross-edge
weight `deg_D(x) * (d - 2 deg_D(x'))` explicit.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The graph-class ratio main term for one extra edge `x-x'` over the double profile of `D` is
nonnegative, with no denominator hypothesis. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_nonneg
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    0 ≤ mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSingleEdgeMultigraph x x')
      (fun _ : Fin n => d) := by
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge
    (d := d) D x x' hne hDx]
  positivity

theorem mckayWormaldDSwitchingForwardP1_crossWeight_nonneg
    {n d : ℕ} (D : SimpleGraph (Fin n)) (e : Fin n × Fin n) :
    0 ≤ (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ)) := by
  positivity

theorem mckayWormaldDSwitchingForwardP1_fiberCard_nonneg
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n)) :
    0 ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
  exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i D)))

theorem mckayWormaldDSwitchingForwardP1_classScale_nonneg
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    0 ≤ (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) := by
  positivity

set_option linter.constructorNameAsVariable false in
/-- The class-level `P₁` relative error. For a class with no loops and no triple links, if for
every double-link graph `D` with the right edge count (and a nonempty clean residual set) the
fixed-`D` `P₁` average equals its weighted main term times `1 + R_D` with `|R_D| ≤ B`, then the
class-level `P₁` count equals the `D`-sum of those main terms, weighted by fibre sizes, times a
single factor `1 + R` with `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingForwardP1_classAggregate_exists_relativeError
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (B : ℝ)
    (hB : 0 ≤ B)
    (hfixed :
      ∀ D : SimpleGraph (Fin n),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) →
        ∃ R : ℝ,
          ((∑ S : SimpleGraph (Fin n),
            mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
              i D S : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
            (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  (mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d) * (1 + R)))) ∧
          |R| ≤ B) :
    ∃ R : ℝ,
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d))))) *
          (1 + R) ∧
      |R| ≤ B := by
  rcases mckayWormaldDSwitchingForwardP1_classAggregate_eq_weightedFixedD_conditionalAverage
      i hiell hit B hB hfixed with ⟨r, hclass, hr⟩
  let valid : SimpleGraph (Fin n) → (Fin n × Fin n) → Prop := fun D e =>
    e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2
  let w : SimpleGraph (Fin n) → (Fin n × Fin n) → ℝ := fun D e =>
    (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ))
  let A : SimpleGraph (Fin n) → (Fin n × Fin n) → ℝ := fun D e =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSingleEdgeMultigraph e.1 e.2)
      (fun _ : Fin n => d)
  let a : SimpleGraph (Fin n) → ℝ := fun D =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
      ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
        (∑ e ∈ Finset.univ.filter (valid D), w D e * A D e))
  have hA_nonneg (D : SimpleGraph (Fin n)) (e : Fin n × Fin n)
      (he : valid D e) : 0 ≤ A D e := by
    have he' : e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2 := by
      simpa [valid] using he
    exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_nonneg
      D e.1 e.2 he'.1 he'.2
  have hw_nonneg (D : SimpleGraph (Fin n)) (e : Fin n × Fin n) :
      0 ≤ w D e := by
    exact mckayWormaldDSwitchingForwardP1_crossWeight_nonneg D e
  have hsum_nonneg (D : SimpleGraph (Fin n)) :
      0 ≤ ∑ e ∈ Finset.univ.filter (valid D), w D e * A D e := by
    apply Finset.sum_nonneg
    intro e he
    exact mul_nonneg (hw_nonneg D e)
      (hA_nonneg D e (Finset.mem_filter.mp he).2)
  have ha : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), 0 ≤ a D := by
    intro D _
    dsimp [a]
    exact mul_nonneg
      (mckayWormaldDSwitchingForwardP1_fiberCard_nonneg i D)
      (mul_nonneg
        (mckayWormaldDSwitchingForwardP1_classScale_nonneg i)
        (hsum_nonneg D))
  have hr' : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), |r D| ≤ B := by
    intro D _
    exact hr D
  rcases mckayWormald_finite_weighted_relativeError_exists
      (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
      (a := a) (r := r) (B := B) ha hr' hB with ⟨R, hRsum, hRbound⟩
  have hsum_factor (D : SimpleGraph (Fin n)) :
      (∑ e ∈ Finset.univ.filter (valid D),
        w D e * (A D e * (1 + r D))) =
        (∑ e ∈ Finset.univ.filter (valid D), w D e * A D e) *
          (1 + r D) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    ring
  have hclass' :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n), a D * (1 + r D) := by
    calc
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
          ∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
              ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
                (∑ e ∈ Finset.univ.filter (valid D),
                  w D e * (A D e * (1 + r D)))) := by
        simpa only [valid, w, A] using hclass
      _ = ∑ D : SimpleGraph (Fin n), a D * (1 + r D) := by
        apply Finset.sum_congr rfl
        intro D _
        dsimp [a]
        rw [hsum_factor D]
        ring
  have hbase :
      ∑ D : SimpleGraph (Fin n), a D =
        ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d)))) := by
    apply Finset.sum_congr rfl
    intro D _
    simp only [a, valid, w, A]
  refine ⟨R, ?_, hRbound⟩
  calc
    ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n), a D * (1 + r D) := hclass'
    _ = (∑ D : SimpleGraph (Fin n), a D) * (1 + R) := hRsum
    _ =
        (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d))))) *
          (1 + R) := by rw [hbase]

end
end
end Games.FeigeKilian
