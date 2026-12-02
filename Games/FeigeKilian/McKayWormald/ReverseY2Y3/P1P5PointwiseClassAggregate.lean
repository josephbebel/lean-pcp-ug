import Games.FeigeKilian.McKayWormald.ReverseY2Y3.P1P5PointwiseClassGlobal

/-!
# McKay--Wormald: the class bound on `Y₂ ∩ Y₃(P₁P₅)` at the global scale

In Lemma 4.4 of McKay--Wormald, the reverse d-switching choices lying in `Y₂` and in the
`{p1, p5}` case of `Y₃` are counted over a configuration class. This file proves the additive
class bound `mckayWormaldDSwitchingReverseY2Y3P1P5ClassAggregateAdditiveBound` with main term
the three-stratum source moment `Q(D)` and error term the pointwise error mass
`mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass` of the relative-error weight
`mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget`, under a single global
hypothesis bounding the double-link count and the maximum degree by the edge count `M`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

set_option linter.constructorNameAsVariable false in
/-- For a `d`-regular class with no loops and no triple links, `M = nd/2 > 0`, and
`512 δ + 4096 g (g + d + 2) + 24 ≤ 2M` (`δ` the double-link count, `g` the maximum degree), the
class aggregate of `Y₂ ∩ Y₃(P₁P₅)` choices satisfies the additive bound with main term the
source moment `Q(D)` at `Γ = 8 g (g + d + 2)` and error the pointwise collision error mass. -/
theorem mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_additive_of_global_scale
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
    let Q : SimpleGraph (Fin n) → ℝ := fun D =>
      mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQ
        (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
    let E : SimpleGraph (Fin n) → ℝ := fun D =>
      mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass (n := n) (d := d) D
        (mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget
          (n := n) (d := d) (M := M) D)
    mckayWormaldDSwitchingReverseY2Y3P1P5ClassAggregateAdditiveBound i Q E := by
  dsimp only
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let q : ℕ := g * (g + (d + 2))
  let Gamma : ℕ := 8 * q
  let Q : SimpleGraph (Fin n) → ℝ := fun D =>
    mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQ
      (n := n) (d := d) (M := M) (Gamma := Gamma) (g := g) D
  let E : SimpleGraph (Fin n) → ℝ := fun D =>
    mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseErrorMass (n := n) (d := d) D
      (mckayWormaldDSwitchingReverseY2Y3P1P5PointwiseCollisionBudget
        (n := n) (d := d) (M := M) D)
  have hMpos : 0 < M := by
    simpa [M] using hM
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
  have hqglobal : 4096 * q ≤ 2 * M := by
    have hscale' : 512 * (i.2.1.1 : ℕ) + 4096 * q + 24 ≤ 2 * M := by
      simpa [M, q, g] using hscale
    omega
  have hHglobal : 512 * (i.2.1.1 : ℕ) ≤ 2 * M := by
    have hscale' : 512 * (i.2.1.1 : ℕ) + 4096 * q + 24 ≤ 2 * M := by
      simpa [M, q, g] using hscale
    omega
  have hH :
      ∀ (D : SimpleGraph (Fin n)),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        256 * mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph D) ≤ 2 * M := by
    intro D hmatch
    have hH_i : 512 * (i.2.1.1 : ℕ) ≤ 2 * M := hHglobal
    calc
      256 * mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) = 512 * D.edgeFinset.card := by
            rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
            ring
      _ ≤ 2 * M := by simpa [hmatch] using hH_i
  have hq :
      ∀ (D : SimpleGraph (Fin n)),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
        4096 *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
                mckayWormaldSupportDegreeMaximum
                  (mckayWormaldLoopedSimpleGraphSupport D))) ≤ 2 * M := by
    intro D _hmatch hclean
    obtain ⟨S⟩ := Fintype.card_pos_iff.mp hclean
    have hsupport :
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) ≤ d + 2 :=
      mckayWormaldCleanResidualGraph_loopedSupportDegreeMaximum_le_degree S
    have hadd := Nat.add_le_add_left hsupport g
    have hmul := Nat.mul_le_mul_left g hadd
    have hmul' := Nat.mul_le_mul_left 4096 hmul
    have hqglobal' : 4096 * q ≤ 2 * M := hqglobal
    simpa [q, g] using hmul'.trans hqglobal'
  have hGamma : g ^ 2 ≤ Gamma := by
    dsimp [Gamma, q]
    nlinarith
  have hsource :
      ∀ (D : SimpleGraph (Fin n)),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) →
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate
            (d := d) D ≤ Q D := by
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
    have hmass :
        ∀ (z : mckayWormaldDSwitchingReverseInitialChoice n d)
          (e : (Fin n × Fin n) × (Fin n × Fin n)),
          mckayWormaldDSwitchingReverseY3CellSixCellsDistinct z.1.1 z.2.1 e →
          2 * (2 * D.edgeFinset.card + Gamma +
            (mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier
              D z e).edgeFinset.card) ≤ M := by
      intro z e hcells
      have hcarrier' :=
        mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalResidualCarrier_edgeFinset_card_le_six
          D z e
      dsimp [Gamma]
      omega
    have hmain :=
      mckayWormaldDSwitchingReverseY2Y3P1P5NonDiagonalCellMainTermAggregate_le_sourceMoments
        (d := d) D hM hGamma hmass hdeg_g
    simpa [Q, M, Gamma, g, q,
      mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQ,
      mckayWormaldDSwitchingReverseY2Y3P1P5SourceMomentQAt] using hmain
  have hfixed :=
    mckayWormaldDSwitchingReverseY2Y3P1P5ClassFiberAdditiveBound_of_global_scales
      (i := i) hiell hit (by rfl) hMpos hg hH hq Q hsource
  exact
    mckayWormaldDSwitchingReverseY2Y3P1P5_classAggregate_lift_fixedD_pointwiseError
      hiell hit Q E hfixed

end
end
end Games.FeigeKilian
