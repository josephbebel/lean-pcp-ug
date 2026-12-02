import Games.FeigeKilian.McKayWormald.Lemma34.WeightedAggregate

/-!
# McKay--Wormald: local error mass for the fixed-`D` `P₁` aggregate

The pointwise fixed-`D` Lemma 3.4 estimate gives an error for each ordered residual edge.  This
file keeps those endpoint-dependent errors under the residual-degree weight, and collapses them
only with the finite weighted relative-error lemma.  In particular, the conclusion does not
replace the local collision scale by its maximum.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- The weighted residual-degree aggregate with its local McKay--Wormald error mass. -/
theorem mckayWormald_eventually_fixedD_weightedResidualDegree_exists_localErrorMass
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
        ∑ v : Fin (n i), (D i).degree v * S.1.degree v : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d)) * (1 + R) ∧
      |R| *
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin (n i) × Fin (n i) =>
              e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
            (((D i).degree e.1 : ℕ) : ℝ) *
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph (D i))
                (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                (fun _ : Fin (n i) => d)) ≤
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d) *
            (10 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                ((D i) ⊔ SimpleGraph.edge e.1 e.2))
              (fun _ : Fin (n i) => d) : ℝ)) /
              ((∑ _v : Fin (n i), d) / 2 : ℕ)) := by
  have hweighted :=
    mckayWormald_eventually_fixedD_weightedResidualDegree_exists_relativeError
      l n d D hM hHsmall hJsmall hnonempty
  filter_upwards [hweighted] with i hweightedi
  rcases hweightedi with ⟨r, hsum, hr⟩
  let valid : (Fin (n i) × Fin (n i)) → Prop := fun e =>
    e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2
  let w : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    (((D i).degree e.1 : ℕ) : ℝ)
  let A : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph (D i))
      (mckayWormaldSingleEdgeMultigraph e.1 e.2)
      (fun _ : Fin (n i) => d)
  let b : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    (10 * ((mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport
        ((D i) ⊔ SimpleGraph.edge e.1 e.2))
      (fun _ : Fin (n i) => d) : ℝ)) /
      ((∑ _v : Fin (n i), d) / 2 : ℕ))
  have hA_nonneg (e : Fin (n i) × Fin (n i)) :
      0 ≤ A e := by
    dsimp [A]
    unfold mckayWormaldGraphClassRatioMainTerm mckayWormaldAddedMultiplicityFactor
    positivity
  have hw_nonneg (e : Fin (n i) × Fin (n i)) : 0 ≤ w e := by
    dsimp [w]
    positivity
  have ha : ∀ e ∈ Finset.univ.filter valid, 0 ≤ w e * A e := by
    intro e he
    exact mul_nonneg (hw_nonneg e) (hA_nonneg e)
  have hb : ∀ e ∈ Finset.univ.filter valid, 0 ≤ b e := by
    intro e he
    dsimp [b]
    positivity
  have hr' : ∀ e ∈ Finset.univ.filter valid, |r e| ≤ b e := by
    intro e he
    have hev := Finset.mem_filter.mp he |>.2
    have hpoint := hr e hev.1 hev.2
    simpa [b] using hpoint
  rcases mckayWormald_finite_weighted_relativeError_exists_of_pointwise_bound
      (s := Finset.univ.filter valid) (a := fun e => w e * A e)
      (r := r) (b := b) ha hb hr' with ⟨R, hRsum, _, hRmass⟩
  refine ⟨R, ?_, ?_⟩
  · calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ v : Fin (n i), (D i).degree v * S.1.degree v : ℕ) : ℝ) /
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
          (((D i).degree e.1 : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d)) * (1 + R) := by
        simp [valid, w, A]
  · simpa [valid, w, A, b] using hRmass

end
end
end Games.FeigeKilian
