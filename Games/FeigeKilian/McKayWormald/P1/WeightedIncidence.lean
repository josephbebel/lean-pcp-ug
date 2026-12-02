import Games.FeigeKilian.McKayWormald.P1.FixedD
import Games.FeigeKilian.McKayWormald.Lemma34.WeightedIncidence
import Games.FeigeKilian.McKayWormald.Lemma34.WeightedAggregate

/-!
# McKay--Wormald: the cross-edge `P₁` residual incidence

The `P₁` count in Lemma 4.4 of McKay--Wormald involves the profile
`∑_v deg_D(v) ∑_{w ∈ N_S(v)} deg_S(w)`, which weights each residual edge `v-w` by the residual
degree at the endpoint `w` opposite the double-link endpoint `v`.  (This differs from the
same-vertex residual-degree aggregate used elsewhere in the fixed-`D` estimates.)  This file
reindexes the profile by ordered residual edges, inserts the single-edge form of Lemma 3.4 to get
one relative error for its average over clean residual graphs, and expresses the fixed-`D` average
of the four `P₁` events in terms of it.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical Filter
open scoped BigOperators

/-- Reindexing the `P₁` profile by ordered residual edges: summed over the clean residual graphs of
`D`, `∑_v deg_D(v) ∑_{w ∈ N_S(v)} deg_S(w)` equals `∑_{(v,w)} deg_D(v) (d - 2 deg_D(w))` times the
number of clean residual graphs containing the edge `v-w`. -/
theorem mckayWormaldCleanResidualGraph_weightedNeighborResidualDegree_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ v : Fin n, D.degree v *
        (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) =
      ∑ e : Fin n × Fin n,
        D.degree e.1 * (d - 2 * D.degree e.2) *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) := by
  have hweight (S : mckayWormaldCleanResidualGraph (d := d) D) (v : Fin n) :
      D.degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) =
        ∑ w : {w : Fin n // S.1.Adj v w},
          D.degree v * S.1.degree w := by
    rw [Finset.mul_sum]
    exact Finset.sum_subtype (S.1.neighborFinset v)
      (fun w => S.1.mem_neighborFinset v w)
      (fun w => D.degree v * S.1.degree w)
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
  let f : A → ℕ := fun z =>
    D.degree z.2.1 * z.1.1.degree z.2.2.1
  let g : B → ℕ := fun z =>
    D.degree z.1.1 * (d - 2 * D.degree z.1.2)
  have hsource :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) =
        ∑ z : A, f z := by
    symm
    calc
      (∑ z : A, f z) =
          ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ z : (Σ v : Fin n, {w : Fin n // S.1.Adj v w}), f ⟨S, z⟩ := by
        rw [Fintype.sum_sigma]
      _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ v : Fin n,
            ∑ w : {w : Fin n // S.1.Adj v w},
              D.degree v * S.1.degree w := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Fintype.sum_sigma]
      _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          ∑ v : Fin n, D.degree v *
            (∑ w ∈ S.1.neighborFinset v, S.1.degree w) := by
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_congr rfl
        intro v hv
        exact (hweight S v).symm
  have heq :
      (∑ z : A, f z) = ∑ z : B, g z := by
    apply Fintype.sum_equiv e f g
    intro z
    dsimp [f, g, e]
    have hprofile := z.1.2.2 z.2.2.1
    rw [Nat.eq_sub_of_add_eq hprofile]
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) =
        ∑ z : A, f z := hsource
    _ = ∑ z : B, g z := heq
    _ = ∑ e : Fin n × Fin n,
        D.degree e.1 * (d - 2 * D.degree e.2) *
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e he
      change
        (∑ _ : mckayWormaldCleanResidualGraphWithEdge
            (d := d) D e.1 e.2,
          D.degree e.1 * (d - 2 * D.degree e.2)) =
          D.degree e.1 * (d - 2 * D.degree e.2) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2)
      simp
      ring

/-- The previous identity divided by the number of clean residual graphs of `D`. -/
theorem mckayWormaldCleanResidualGraph_weightedNeighborResidualDegree_conditionalExpectation
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hcard : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      ∑ v : Fin n, D.degree v *
        (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
      ∑ e : Fin n × Fin n,
        (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
          ((Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1 e.2) : ℕ) : ℝ)) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
  have hcardR :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard)
  have hsum :=
    mckayWormaldCleanResidualGraph_weightedNeighborResidualDegree_incidence (d := d) D
  have hsumR :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) =
        ∑ e : Fin n × Fin n,
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [hsumR]
  push_cast
  rw [Finset.sum_div]

/-- Pointwise Lemma 3.4 in the `P₁` profile: along a filter on which `nd → ∞` and the smallness
conditions `hHsmall`, `hJsmall` hold, eventually the average `P₁` profile equals
`∑_e deg_D(e₁) (d - 2 deg_D(e₂)) Mₑ (1 + r(e))`, the sum over non-loop pairs `e` that are not
`D`-edges, with `Mₑ` the single-edge main term and `|r(e)| ≤ 10 Cₑ / (nd/2)`. -/
theorem mckayWormald_eventually_fixedD_weightedNeighborResidualDegree_exists_relativeError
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
        ∑ v : Fin (n i), (D i).degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 *
              (d - 2 * (D i).degree e.2) : ℕ) : ℝ) *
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
    mckayWormaldCleanResidualGraph_weightedNeighborResidualDegree_conditionalExpectation
      (d := d) (D i) hcleani
  refine ⟨r, ?_, ?_⟩
  · calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) (D i),
        ∑ v : Fin (n i), (D i).degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        ∑ e : Fin (n i) × Fin (n i),
          (((D i).degree e.1 *
              (d - 2 * (D i).degree e.2) : ℕ) : ℝ) *
            ((Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) (D i) e.1 e.2) : ℝ) /
              Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i))) := by
        rw [hcond]
        apply Finset.sum_congr rfl
        intro e he
        ring
    _ = ∑ e ∈ Finset.univ.filter valid,
          (((D i).degree e.1 *
              (d - 2 * (D i).degree e.2) : ℕ) : ℝ) *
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

/-- Aggregate form of the previous theorem: eventually the average `P₁` profile equals
`(∑_e deg_D(e₁) (d - 2 deg_D(e₂)) Mₑ) (1 + R)` with one relative error
`|R| ≤ 40 g (g + Δ(D)) / (nd/2)`, where `g = d` is the maximum degree and `Δ(D)` the maximum
degree of the looped support of `D`. -/
theorem mckayWormald_eventually_fixedD_weightedNeighborResidualDegree_aggregate_exists_relativeError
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
        ∑ v : Fin (n i), (D i).degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) (D i)) : ℝ) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin (n i) × Fin (n i) =>
            e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2),
          (((D i).degree e.1 *
              (d - 2 * (D i).degree e.2) : ℕ) : ℝ) *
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
    mckayWormald_eventually_fixedD_weightedNeighborResidualDegree_exists_relativeError
      l n d D hM hHsmall hJsmall hnonempty
  filter_upwards [hside', hweighted] with i hsidei hweightedi
  rcases hsidei with ⟨hMpos, hg, hendpoint⟩
  rcases hweightedi with ⟨r, hsum, hr⟩
  let valid : (Fin (n i) × Fin (n i)) → Prop := fun e =>
    e.1 ≠ e.2 ∧ ¬ (D i).Adj e.1 e.2
  let w : (Fin (n i) × Fin (n i)) → ℝ := fun e =>
    (((D i).degree e.1 * (d - 2 * (D i).degree e.2) : ℕ) : ℝ)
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
        ∑ v : Fin (n i), (D i).degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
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
          (((D i).degree e.1 *
              (d - 2 * (D i).degree e.2) : ℕ) : ℝ) *
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph (D i))
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin (n i) => d)) * (1 + R) := by
        simp [valid, w, A]
  · simpa [B, M, q, g, ell] using hRbound

/-- Completion of the fixed-`D` four-event `P₁` aggregate: for a loop-free, triple-free class with
`|E(D)|` double links, the aggregate summed over all `S`, times `2^|E(D)|`, equals the sum over
clean residual graphs `S` of `(d!)ⁿ · 8 ∑_v deg_D(v) ∑_{w ∈ N_S(v)} deg_S(w) · (nd - 4m)`. -/
theorem mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberSum_mul_colorFactor_eq_residualGraph_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : i.1.1 = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : i.2.2.1 = 0) :
    (∑ S : SimpleGraph (Fin n),
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S) *
        2 ^ D.edgeFinset.card =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (Nat.factorial d) ^ n *
          (8 * ∑ v : Fin n, D.degree v *
            (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) *
          (n * d - 4 * i.2.1.1) := by
  let colorFactor := 2 ^ D.edgeFinset.card
  let endpointFactor := n * d - 4 * i.2.1.1
  let profile : SimpleGraph (Fin n) → ℕ := fun S =>
    8 * ∑ v : Fin n, D.degree v *
      (∑ w ∈ S.neighborFinset v, S.degree w)
  let weight : SimpleGraph (Fin n) → ℕ := fun S =>
    profile S * endpointFactor
  have hfixed (S : SimpleGraph (Fin n)) :
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S =
        weight S * Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
    exact mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate_eq_profile_mul_fixedCard
      hiell hit
  have hcolor :
      (∑ S : SimpleGraph (Fin n),
        weight S *
          Fintype.card (mckayWormaldDSColoredFiber i D S)) =
        ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S), weight z.1 := by
    symm
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    simp [weight]
    ring
  have hres :
      (∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S), weight z.1) =
        ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1), weight z.1.1 := by
    apply Fintype.sum_equiv
      (mckayWormaldDSColoredFiberResidualEquiv i D hiell hit)
    intro z
    rfl
  have haggregate :
      (∑ S : SimpleGraph (Fin n),
        mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S) =
        ∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) := by
    apply Finset.sum_congr rfl
    intro S hS
    exact hfixed S
  have hcolorFactor :
      (∑ S : SimpleGraph (Fin n),
          weight S *
            (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S))) *
          colorFactor =
        ∑ S : SimpleGraph (Fin n),
          weight S *
            (Fintype.card (mckayWormaldDSColoredFiber i D S)) := by
    calc
      (∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S)) *
          colorFactor =
          ∑ S : SimpleGraph (Fin n),
            weight S *
              (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
                colorFactor) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro S hS
        ring
      _ = ∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDSColoredFiber i D S) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [mckayWormaldDSColoredFiber_card_eq]
  have hresFactor :
      (∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDSColoredFiber i D S)) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n * weight S.1 := by
    calc
      (∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDSColoredFiber i D S)) =
          ∑ z : (Σ S : SimpleGraph (Fin n),
            mckayWormaldDSColoredFiber i D S), weight z.1 := hcolor
      _ = ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSColoredFiber i D S.1), weight z.1.1 := hres
      _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n * weight S.1 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro S hS
        have hsumS :
            (∑ _y : mckayWormaldDSColoredFiber i D S.1,
              weight S.1) =
              Fintype.card (mckayWormaldDSColoredFiber i D S.1) *
                weight S.1 := by
          simp
        rw [hsumS]
        rw [mckayWormaldDSColoredFiber_card_eq_factorial_pow
          i D S.1 hiell hidouble hit S.2.1 S.2.2]
  calc
    (∑ S : SimpleGraph (Fin n),
        mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S) *
        2 ^ D.edgeFinset.card =
        (∑ S : SimpleGraph (Fin n),
          mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S) *
          colorFactor := by rfl
    _ = (∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S)) *
          colorFactor := by rw [haggregate]
    _ = ∑ S : SimpleGraph (Fin n),
          weight S *
            Fintype.card (mckayWormaldDSColoredFiber i D S) := hcolorFactor
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n * weight S.1 := hresFactor
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n *
            (8 * ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) *
            (n * d - 4 * i.2.1.1) := by
      apply Finset.sum_congr rfl
      intro S hS
      dsimp [weight, profile, endpointFactor]
      ring

/-- The completed sum of the previous theorem, rewritten with the ordered-edge incidence. -/
theorem mckayWormaldDSwitchingForwardP1_cleanResidualProfile_sum_eq_weightedNeighborResidualDegree_incidence
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      (Nat.factorial d) ^ n *
        (8 * ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) *
        (n * d - 4 * i.2.1.1)) =
      8 * (Nat.factorial d) ^ n * (n * d - 4 * i.2.1.1) *
        (∑ e : Fin n × Fin n,
          D.degree e.1 * (d - 2 * D.degree e.2) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2)) := by
  let profile :
      mckayWormaldCleanResidualGraph (d := d) D → ℕ := fun S =>
    ∑ v : Fin n, D.degree v *
      (∑ w ∈ S.1.neighborFinset v, S.1.degree w)
  let coefficient : ℕ :=
    8 * (Nat.factorial d) ^ n * (n * d - 4 * i.2.1.1)
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (Nat.factorial d) ^ n *
          (8 * ∑ v : Fin n, D.degree v *
            (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) *
          (n * d - 4 * i.2.1.1)) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          coefficient * profile S := by
      apply Finset.sum_congr rfl
      intro S hS
      dsimp [coefficient, profile]
      ring
    _ = coefficient *
        (∑ S : mckayWormaldCleanResidualGraph (d := d) D, profile S) := by
      rw [Finset.mul_sum]
    _ = coefficient *
        (∑ e : Fin n × Fin n,
          D.degree e.1 * (d - 2 * D.degree e.2) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2)) := by
      rw [mckayWormaldCleanResidualGraph_weightedNeighborResidualDegree_incidence]
    _ = 8 * (Nat.factorial d) ^ n * (n * d - 4 * i.2.1.1) *
        (∑ e : Fin n × Fin n,
          D.degree e.1 * (d - 2 * D.degree e.2) *
            Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge
                (d := d) D e.1 e.2)) := by
      rfl

/-- If the average `P₁` profile has relative error `R` as above, then the fixed-`D` four-event
aggregate divided by `|fibre(i, D)|` equals `8 (nd - 4m)` times
`∑_e deg_D(e₁) (d - 2 deg_D(e₂)) Mₑ (1 + R)`. -/
theorem mckayWormaldDSwitchingForwardP1_fixedD_conditionalAverage_eq_crossWeightedMainTerm
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : i.1.1 = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : i.2.2.1 = 0)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D))
    {R : ℝ}
    (haggregate :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        ∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n =>
            e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin n => d) * (1 + R)))) :
    ((∑ S : SimpleGraph (Fin n),
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
      (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n =>
            e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph e.1 e.2)
              (fun _ : Fin n => d) * (1 + R)))) := by
  have hcompletion :=
    mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberSum_mul_colorFactor_eq_residualGraph_sum
      i D hiell hidouble hit
  have hcompletionR := congrArg (fun x : ℕ => (x : ℝ)) hcompletion
  have hfactor :=
    mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
      i D hiell hidouble hit
  have hfactorR :
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ((2 ^ D.edgeFinset.card : ℕ) : ℝ) =
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) *
          (((Nat.factorial d) ^ n : ℕ) : ℝ) := by
    exact_mod_cast hfactor
  have hcleanR :
      (0 : ℝ) < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
    exact_mod_cast hclean
  have hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
    have hprod : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        2 ^ D.edgeFinset.card := by
      rw [hfactor]
      exact Nat.mul_pos hclean (by positivity)
    exact Nat.pos_of_mul_pos_right hprod
  have hfiberR :
      (0 : ℝ) < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
    exact_mod_cast hfiber
  have hcolorR :
      (0 : ℝ) < ((2 ^ D.edgeFinset.card : ℕ) : ℝ) := by
    positivity
  have hfactorialR :
      (0 : ℝ) < (((Nat.factorial d) ^ n : ℕ) : ℝ) := by
    positivity
  have hprofileFactor :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (Nat.factorial d) ^ n *
          (8 * ∑ v : Fin n, D.degree v *
            (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) *
          (n * d - 4 * i.2.1.1) : ℕ) =
        8 * (Nat.factorial d) ^ n * (n * d - 4 * i.2.1.1) *
          (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    ring
  have hsourceFactor :
      (((∑ S : SimpleGraph (Fin n),
        mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S : ℕ) *
          2 ^ D.edgeFinset.card : ℕ) : ℝ) =
        (8 : ℝ) * ((Nat.factorial d : ℝ) ^ n) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) := by
    calc
      (((∑ S : SimpleGraph (Fin n),
          mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S : ℕ) *
            2 ^ D.edgeFinset.card : ℕ) : ℝ) =
          ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            (Nat.factorial d) ^ n *
              (8 * ∑ v : Fin n, D.degree v *
                (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) *
              (n * d - 4 * i.2.1.1) : ℕ) : ℝ) := hcompletionR
      _ =
          ((8 * (Nat.factorial d) ^ n * (n * d - 4 * i.2.1.1) *
            (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
              ∑ v : Fin n, D.degree v *
                (∑ w ∈ S.1.neighborFinset v, S.1.degree w)) : ℕ) : ℝ) := by
        rw [hprofileFactor]
      _ = (8 : ℝ) * ((Nat.factorial d : ℝ) ^ n) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) := by
        push_cast
        ring
  have hcolorCancel (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
      a / b = (a * c) / (b * c) := by
    apply (div_eq_div_iff hb (mul_ne_zero hb hc)).2
    ring
  have hfactorCancel (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
      (a * b) / (c * b) = a / c := by
    field_simp [hb, hc]
  have hpowCast :
      ((Nat.factorial d : ℝ) ^ n) = (((Nat.factorial d) ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
  calc
    ((∑ S : SimpleGraph (Fin n),
      mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
      (((∑ S : SimpleGraph (Fin n),
        mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S : ℕ) *
          2 ^ D.edgeFinset.card : ℕ) : ℝ) /
        ((Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ((2 ^ D.edgeFinset.card : ℕ) : ℝ)) := by
            push_cast
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcolorCancel
              (∑ S : SimpleGraph (Fin n),
                (mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate i D S : ℝ))
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)
              ((2 ^ D.edgeFinset.card : ℕ) : ℝ)
              (ne_of_gt hfiberR) (ne_of_gt hcolorR)
    _ =
        ((8 : ℝ) * ((Nat.factorial d : ℝ) ^ n) *
            (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ)) /
        ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) *
          (((Nat.factorial d) ^ n : ℕ) : ℝ)) := by
      rw [hsourceFactor, hfactorR]
    _ =
        (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          (((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            ∑ v : Fin n, D.degree v *
              (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ) /
            (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) := by
      rw [hpowCast]
      calc
        _ =
            (((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                ∑ v : Fin n, D.degree v *
                  (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ)) *
              (((Nat.factorial d) ^ n : ℕ) : ℝ)) /
            ((Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) *
              (((Nat.factorial d) ^ n : ℕ) : ℝ)) := by
          ring
        _ =
            ((8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
                ∑ v : Fin n, D.degree v *
                  (∑ w ∈ S.1.neighborFinset v, S.1.degree w) : ℕ) : ℝ)) /
              (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) :=
          hfactorCancel _ _ _ (ne_of_gt hfactorialR) (ne_of_gt hcleanR)
        _ = _ := by ring
    _ =
        (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin n × Fin n =>
              e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
            (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
              (mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                (fun _ : Fin n => d) * (1 + R)))) := by
      rw [haggregate]

end
end
end Games.FeigeKilian
