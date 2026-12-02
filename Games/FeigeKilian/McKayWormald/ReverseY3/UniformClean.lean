import Games.FeigeKilian.McKayWormald.ReverseY3.CleanAggregate

/-!
# McKay--Wormald: uniform fixed-`D` clean reverse `Y₃` estimate

This file proves the finite uniformity statement needed for the clean class aggregate.  The
conditional estimate of Lemma 3.4 of McKay and Wormald is instantiated separately for every
double-link graph `D` matching the class and every six-link carrier; the errors are then bounded
by one global scale before the endpoint source-moment estimate is applied.  The last results
collapse the `D`-weighted endpoint moment to the class size times a single scalar.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- If some clean residual graph exists for `D`, then the number of ports is `2 * (∑ d / 2)`, i.e.
the degree sum is even. -/
theorem mckayWormaldCleanResidualGraph_port_card_eq_twice_half_sum_of_card_pos
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hclean : 0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) :
    Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
      2 * ((∑ _v : Fin n, d) / 2) := by
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp hclean
  have hprofile :
      (∑ v : Fin n, S.1.degree v) + 2 * (∑ v : Fin n, D.degree v) =
        ∑ _v : Fin n, d := by
    calc
      (∑ v : Fin n, S.1.degree v) + 2 * (∑ v : Fin n, D.degree v) =
          ∑ v : Fin n, (S.1.degree v + 2 * D.degree v) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ _v : Fin n, d := by
        apply Finset.sum_congr rfl
        intro v hv
        exact S.2.2 v
  have hS := S.1.sum_degrees_eq_twice_card_edges
  have hD := D.sum_degrees_eq_twice_card_edges
  have hdiv : 2 ∣ ∑ _v : Fin n, d := by
    refine ⟨S.1.edgeFinset.card + 2 * D.edgeFinset.card, ?_⟩
    omega
  have hcard : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
      ∑ _v : Fin n, d := by
    simp [mckayWormaldPort, Fintype.card_sigma]
  rw [hcard]
  obtain ⟨k, hk⟩ := hdiv
  omega

/-- If a clean residual graph exists for `D`, every vertex has `D`-degree at most `d`. -/
theorem mckayWormaldCleanResidualGraph_degree_le_profile
    {n d : ℕ} {D : SimpleGraph (Fin n)}
    (S : mckayWormaldCleanResidualGraph (d := d) D) :
    ∀ v : Fin n, D.degree v ≤ d := by
  intro v
  have hprofile := S.2.2 v
  omega

/-- If a clean residual graph exists for `D`, the looped support of `D` has maximum degree at
most `d + 2`. -/
theorem mckayWormaldCleanResidualGraph_loopedSupportDegreeMaximum_le_degree
    {n d : ℕ} {D : SimpleGraph (Fin n)}
    (S : mckayWormaldCleanResidualGraph (d := d) D) :
    mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D) ≤ d + 2 := by
  have hdeg := mckayWormaldCleanResidualGraph_degree_le_profile S
  refine Finset.sup_le ?_
  intro v hv
  rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
  exact Nat.add_le_add_right (hdeg v) 2

/-- The six-cell residual carrier has at most six edges, including when some of the six
potential edges are already present in `D`. -/
theorem mckayWormaldDSwitchingReverseY3CellResidualCarrier_edgeFinset_card_le_six
    {n : ℕ} (D : SimpleGraph (Fin n)) (a b : Fin n)
    (e : (Fin n × Fin n) × (Fin n × Fin n))
    (hcells : mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e) :
    (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card ≤ 6 := by
  have hcard :=
    mckayWormaldDSwitchingReverseY3CellResidualCarrier_edgeFinset_card_eq_six_sub_endpoint_and_sourceDoubleLinkCount
      D a b e hcells
  omega

/-- Lemma 3.4 of McKay and Wormald, applied uniformly to every fixed-`D` clean fiber.

For a class with no loops and no triple links satisfying the combined finite scale `hscale`, and
for every `D` with the class's double-link count and a nonempty clean residual set, the
color-weighted clean fiber count `mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor`
divided by the number of clean residual graphs is at most `(d-2)!² (d!)^(n-2) Q (1 + R)` with `|R| ≤ B`, where `Q`
is the endpoint-source moment and `B = 1920 q / M`.  The scale `hscale` is used to verify the mass
conditions and to bound the relative errors of the finite conditional probability theorem. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_endpointSourceMoments_of_global_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2)) :
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let q : ℕ := g * (g + (d + 2))
    let Gamma : ℕ := 8 * q
    let B : ℝ := 1920 * (q : ℝ) /
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)
    ∀ (D : SimpleGraph (Fin n)),
      (i.2.1.1 : ℕ) = D.edgeFinset.card →
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
      let Q : ℝ :=
        ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
          ((((Gamma : ℝ) /
                (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ^ 2 *
              ((n : ℝ) *
                ((n : ℝ) * ((Gamma : ℝ) /
                    (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                  2 * (g : ℝ)) ^ 2) ^ 2) +
            (4 * (D.edgeFinset.card : ℝ) *
                ((Gamma : ℝ) /
                  (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) *
                ((n : ℝ) * ((Gamma : ℝ) /
                    (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                  2 * (g : ℝ)) ^ 4 +
              2 * (D.edgeFinset.card : ℝ) *
                ((n : ℝ) * ((Gamma : ℝ) /
                    (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) +
                  2 * (g : ℝ)) ^ 4))
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) * Q *
            (1 + R) ∧
        |R| ≤ B := by
  dsimp only
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let q : ℕ := g * (g + (d + 2))
  let Gamma : ℕ := 8 * q
  let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
  have hMpos : 0 < M := by
    simpa [M] using hM
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hg : 1 ≤ g := by
    dsimp [g]
    by_contra h
    have hz : mckayWormaldDegreeMaximum (fun _ : Fin n => d) = 0 := by
      omega
    have hzero : ∑ _v : Fin n, d = 0 := Finset.sum_eq_zero (fun v hv => by
      have hvmax := mckayWormaldDegree_le_maximum
        (fun _ : Fin n => d) v
      omega)
    have hsumpos : 0 < ∑ _v : Fin n, d := by
      dsimp [M] at hMpos
      omega
    omega
  have hqone : 1 ≤ q := by
    dsimp [q]
    nlinarith
  have hscale' : 512 * (i.2.1.1 : ℕ) + 4096 * q + 24 ≤ 2 * M := by
    simpa [M, q, g] using hscale
  have hHglobal : 512 * (i.2.1.1 : ℕ) ≤ 2 * M := by
    omega
  have hqglobal : 4096 * q ≤ 2 * M := by
    omega
  have hGamma : g ^ 2 ≤ Gamma := by
    dsimp [Gamma, q]
    nlinarith
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  intro D hmatch hclean
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp hclean
  have hdeg : ∀ v : Fin n, D.degree v ≤ d :=
    mckayWormaldCleanResidualGraph_degree_le_profile S
  have hdeg_g : ∀ v : Fin n, D.degree v ≤ g := by
    intro v
    have hmax := mckayWormaldDegree_le_maximum
      (fun _ : Fin n => d) v
    have hmax' : d ≤ g := by
      simpa [g] using hmax
    exact (hdeg v).trans hmax'
  have hsupport :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D) ≤ d + 2 :=
    mckayWormaldCleanResidualGraph_loopedSupportDegreeMaximum_le_degree S
  have hH_D : 256 * mckayWormaldMultigraphEdgeCount
      (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M := by
    have hH_i : 512 * (i.2.1.1 : ℕ) ≤ 2 * M := hHglobal
    calc
      256 * mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) = 512 * D.edgeFinset.card := by
            rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
            ring
      _ ≤ 2 * M := by simpa [hmatch] using hH_i
  have hq_D : 4096 *
      (g * (g + mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M := by
    have hadd := Nat.add_le_add_left hsupport g
    have hmul := Nat.mul_le_mul_left g hadd
    have hmul' := Nat.mul_le_mul_left 4096 hmul
    simpa [q] using hmul'.trans hqglobal
  have hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M := by
    simpa [M] using
      (mckayWormaldCleanResidualGraph_port_card_eq_twice_half_sum_of_card_pos D hclean)
  have hmass :
      ∀ (a b : Fin n) (e : (Fin n × Fin n) × (Fin n × Fin n)),
        mckayWormaldDSwitchingReverseY3CellSixCellsDistinct a b e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY3CellResidualCarrier D a b e).edgeFinset.card) ≤ M := by
    intro a b e hcells
    have hcarrier :=
      mckayWormaldDSwitchingReverseY3CellResidualCarrier_edgeFinset_card_le_six
        D a b e hcells
    have hscaleD : 256 * D.edgeFinset.card + 4096 * q + 24 ≤ 2 * M := by
      omega
    dsimp [Gamma]
    omega
  have hprob (z : mckayWormaldDSwitchingReverseInitialChoice n d)
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      ∃ r : ℝ,
        ((Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
          (if 0 < Fintype.card
            (mckayWormaldCleanResidualGraphWithPrescribedGraph
              (d := d) D
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e)) then
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
              (fun _ : Fin n => d) * (1 + r)
          else 0) ∧
        |r| ≤ 40 *
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e))
            (fun _ : Fin n => d) : ℝ) *
            ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z e).edgeFinset.card : ℝ)) /
            (M : ℝ) := by
    have hside :=
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_sideConditions_of_global_scales
        (M := M) D z e hg (by simpa using hH_D) (by simpa [g] using hq_D)
    rcases hside with ⟨hmass', hproduct', hsmall'⟩
    exact
      mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_probability_exists_relativeError_or_zero
        D z e (by simpa [M] using hmass') (by simpa [M] using hproduct')
          (by simpa [M] using hsmall') (by simpa [M] using hport) hg
  let r : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1} →
      ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ := fun z e =>
    Classical.choose (hprob z.1 e)
  have hr (z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1})
      (e : (Fin n × Fin n) × (Fin n × Fin n)) :
      ((Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
          (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) : ℝ) /
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
        (if 0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
            (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e)) then
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
            (fun _ : Fin n => d) * (1 + r z e)
        else 0) ∧
      |r z e| ≤ 40 *
        ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e))
          (fun _ : Fin n => d) : ℝ) *
          ((mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e).edgeFinset.card : ℝ)) /
          (M : ℝ) := by
    dsimp [r]
    exact Classical.choose_spec (hprob z.1 e)
  have hrBound (z : {z : mckayWormaldDSwitchingReverseInitialChoice n d // z.1.1 ≠ z.2.1})
      (e : (Fin n × Fin n) × (Fin n × Fin n)) : |r z e| ≤ B := by
    let G := mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier D z.1 e
    let gamma := mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
      (fun _ : Fin n => d)
    have hG : G.edgeFinset.card ≤ 6 := by
      simpa [G] using
        mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_edgeFinset_card_le_six
          D z.1 e
    have hgamma_local : gamma ≤ 8 * (g * (g +
        mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D))) := by
      simpa [G, gamma, g, Nat.mul_assoc] using
        (mckayWormaldDSwitchingReverseY3NonDiagonalResidualCarrier_collisionScale_le_eight_mul
          D z.1 e hg)
    have hlocal : g * (g + mckayWormaldSupportDegreeMaximum
        (mckayWormaldLoopedSimpleGraphSupport D)) ≤ q := by
      dsimp [q]
      exact Nat.mul_le_mul_left g (Nat.add_le_add_left hsupport g)
    have hgamma : gamma ≤ 8 * q := by
      calc
        gamma ≤ 8 * (g * (g + mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D))) := hgamma_local
        _ ≤ 8 * q := Nat.mul_le_mul_left 8 hlocal
    have hgammaR : (gamma : ℝ) ≤ 8 * (q : ℝ) := by
      exact_mod_cast hgamma
    have hprod : (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤ 48 * (q : ℝ) := by
      calc
        (gamma : ℝ) * (G.edgeFinset.card : ℝ) ≤
            (8 * (q : ℝ)) * (G.edgeFinset.card : ℝ) := by
          exact mul_le_mul_of_nonneg_right hgammaR (by positivity)
        _ ≤ (8 * (q : ℝ)) * 6 := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hG) (by positivity)
        _ = 48 * (q : ℝ) := by ring
    calc
      |r z e| ≤ 40 * ((gamma : ℝ) * (G.edgeFinset.card : ℝ)) / (M : ℝ) := by
        simpa [G, gamma] using (hr z e).2
      _ ≤ 1920 * (q : ℝ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right
        · nlinarith [hprod]
        · exact le_of_lt hMreal
      _ = B := by rfl
  have hendpoint :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_classFiber_conditional_le_endpointSourceMoments_of_relativeError
      (Gamma := Gamma) (g := g) D hiell hmatch hit hclean r
        (fun z e => (hr z e).1) B hrBound hB hM
        hGamma hmass hdeg_g
  simpa [g, q, Gamma, B, M] using hendpoint

/-- The endpoint-source moment, as a function of the double-link edge count `delta`:
`(d (d - 1))² (x² (n L²)² + 4 δ x L⁴ + 2 δ L⁴)` with `x = Gamma / M` and `L = n x + 2 g`.

The fixed-`D` calculation depends on `D` only through its double-link edge count.  Keeping that
count as an explicit argument lets the class/fiber collapse below expose the scalar moment before
the numerical endpoint bound is applied. -/
def mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
    {n d Gamma g M : ℕ} (delta : ℕ) : ℝ :=
  ((d * (d - 1) : ℕ) : ℝ) ^ 2 *
    ((((Gamma : ℝ) / (M : ℝ)) ^ 2 *
        ((n : ℝ) * ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) +
          2 * (g : ℝ)) ^ 2) ^ 2) +
      (4 * (delta : ℝ) * ((Gamma : ℝ) / (M : ℝ)) *
          ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 4 +
        2 * (delta : ℝ) *
          ((n : ℝ) * ((Gamma : ℝ) / (M : ℝ)) + 2 * (g : ℝ)) ^ 4))

/-- The endpoint-source moment of `D`: `mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt`
at the edge count of `D`. -/
def mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
    {n d Gamma g M : ℕ} (D : SimpleGraph (Fin n)) : ℝ :=
  mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
    (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D.edgeFinset.card

/-- The class-level form of
`mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_endpointSourceMoments_of_global_scale`: the
clean reverse `Y₃` overlap summed over the class is at most the factorial normalization times the
fiber-weighted sum of endpoint moments, times `1 + R` with `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_exists_relativeError_of_global_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2)) :
    let M : ℕ := (∑ _v : Fin n, d) / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let q : ℕ := g * (g + (d + 2))
    let Gamma : ℕ := 8 * q
    let B : ℝ := 1920 * (q : ℝ) /
      (M : ℝ)
    let Q : SimpleGraph (Fin n) → ℝ := fun D =>
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
        (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
    ∃ R : ℝ,
      ((∑ q' : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q'.1.1 z}) : ℝ) ≤
        ((((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) /
          ((Nat.factorial d) ^ n : ℕ) : ℝ) *
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * Q D) *
          (1 + R) ∧
      |R| ≤ B := by
  dsimp only
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let q : ℕ := g * (g + (d + 2))
  let Gamma : ℕ := 8 * q
  let B : ℝ := 1920 * (q : ℝ) / (M : ℝ)
  let Q : SimpleGraph (Fin n) → ℝ := fun D =>
    mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
      (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
  have hMpos : 0 < M := by
    simpa [M] using hM
  have hMreal : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hMpos
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hQ : ∀ D, 0 ≤ Q D := by
    intro D
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMreal
    dsimp [Q, mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ,
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt]
    positivity
  have hfixed : ∀ (D : SimpleGraph (Fin n)),
      (i.2.1.1 : ℕ) = D.edgeFinset.card →
      0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingReverseY3CleanClassFiberCardMulColorFactor i D : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) ≤
          (((d - 2).factorial ^ 2 * (Nat.factorial d) ^ (n - 2) : ℕ) : ℝ) *
            Q D * (1 + R) ∧
        |R| ≤ B := by
    intro D hmatch hclean
    have h :=
      mckayWormaldDSwitchingReverseY3CleanOverlap_fixedD_endpointSourceMoments_of_global_scale
        hiell hit hM hscale D hmatch hclean
    simpa [Q, B, g, q, Gamma, M,
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ,
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt] using h
  have hresult :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_lift_fixedD
      hiell hit Q hQ B hB hfixed
  exact hresult

/-- On a double-link graph whose edge count matches the class index, the endpoint moment equals
its value at the class's double-link count. -/
theorem mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ_eq_at_doubleLinkCount
    {n d Gamma g M : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card) :
    mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
        (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D =
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
        (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
  simp [mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ,
    hmatch]

/-- The fiber-weighted sum of endpoint moments is the class size times the moment at the class's
double-link count.  A fiber whose graph has the wrong edge count is empty, so the remaining fiber
sum is the class cardinality. -/
theorem mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ_weightedFiber_sum_eq_classCard_mul
    {n d Gamma g M : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ D : SimpleGraph (Fin n),
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
        mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D) =
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
  have hFiberZero_of_not_match (D : SimpleGraph (Fin n))
      (hmatch : ¬ ((i.2.1.1 : ℕ) = D.edgeFinset.card)) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    refine Fintype.card_eq_zero_iff.mpr ⟨?_⟩
    intro p
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    exact hmatch (hcountClass.symm.trans hcountGraph.symm)
  have hQmatch (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card) :
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D =
        mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
          (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 :=
    mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ_eq_at_doubleLinkCount
      i D hmatch
  calc
    (∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) D) =
        ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
              (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
      apply Finset.sum_congr rfl
      intro D hD
      by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
      · rw [hQmatch D hmatch]
      · have hzero := hFiberZero_of_not_match D hmatch
        simp [hzero]
    _ = (∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) *
          mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
      rw [Finset.sum_mul]
    _ = (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
            (n := n) (d := d) (Gamma := Gamma) (g := g) (M := M) i.2.1.1 := by
      have hcard := mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers i
      have hcardR :
          (∑ D : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) =
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
        exact_mod_cast hcard.symm
      rw [hcardR]

end
end
end Games.FeigeKilian
