import Games.FeigeKilian.McKayWormald.SparseRatio
import Games.FeigeKilian.McKayWormald.FixedD.Completion
import Games.FeigeKilian.McKayWormald.FixedD.Edge

/-!
# McKay--Wormald: fixed-`D` residual probability normalization

For a fixed clean double-link graph `D`, the residual simple graphs are partitioned according to a
prescribed non-diagonal edge.  This file proves the exact finite carrier identity behind the
conditional probability in McKay--Wormald Lemma 3.4: the source and target fiber sums have the same
completion factor, and their sum is the full clean residual carrier.

The asymptotic estimate for the ratio is in `Games.FeigeKilian.McKayWormald.SparseRatio`; this
file supplies the finite normalization that turns that ratio into the one-edge conditional
probability.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

lemma mckayWormaldFixedD_residual_disjointSupport_of_disjointSupportSup
    {n : ℕ} (D R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hR : Disjoint (D ⊔ SimpleGraph.edge x x') R) :
    Disjoint D R := by
  have hDREdge : Disjoint (D ⊔ SimpleGraph.edge x x').edgeSet R.edgeSet :=
    SimpleGraph.disjoint_edgeSet.mpr hR
  rw [← SimpleGraph.disjoint_edgeSet]
  refine Set.disjoint_left.2 ?_
  intro e heD heR
  rcases e with ⟨u, v⟩
  have hD : D.Adj u v := (SimpleGraph.mem_edgeSet D).mp heD
  have hRuv : R.Adj u v := (SimpleGraph.mem_edgeSet R).mp heR
  have hG : (D ⊔ SimpleGraph.edge x x').Adj u v := by
    rw [SimpleGraph.sup_adj]
    exact Or.inl hD
  exact (Set.disjoint_left.mp hDREdge)
    ((SimpleGraph.mem_edgeSet (D ⊔ SimpleGraph.edge x x')).mpr hG)
    ((SimpleGraph.mem_edgeSet R).mpr hRuv)

lemma mckayWormaldFixedD_residual_avoidsPrescribedEdge
    {n : ℕ} (D R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x')
    (hR : Disjoint (D ⊔ SimpleGraph.edge x x') R) :
    ¬ R.Adj x x' := by
  have hDREdge : Disjoint (D ⊔ SimpleGraph.edge x x').edgeSet R.edgeSet :=
    SimpleGraph.disjoint_edgeSet.mpr hR
  intro hRxx
  have hEdge : (D ⊔ SimpleGraph.edge x x').Adj x x' := by
    rw [SimpleGraph.sup_adj]
    exact Or.inr ((SimpleGraph.edge_adj x x' x x').mpr
      ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  exact (Set.disjoint_left.mp hDREdge)
    ((SimpleGraph.mem_edgeSet (D ⊔ SimpleGraph.edge x x')).mpr hEdge)
    ((SimpleGraph.mem_edgeSet R).mpr hRxx)

lemma mckayWormaldFixedD_disjointSupportSup_of_cleanResidual
    {n : ℕ} (D R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hDR : Disjoint D R) (hRedge : ¬ R.Adj x x') :
    Disjoint (D ⊔ SimpleGraph.edge x x') R := by
  have hDREdge : Disjoint D.edgeSet R.edgeSet :=
    SimpleGraph.disjoint_edgeSet.mpr hDR
  rw [← SimpleGraph.disjoint_edgeSet]
  refine Set.disjoint_left.2 ?_
  intro e heSup heR
  rcases e with ⟨u, v⟩
  have hRuv : R.Adj u v := (SimpleGraph.mem_edgeSet R).mp heR
  have hSup : (D ⊔ SimpleGraph.edge x x').Adj u v :=
    (SimpleGraph.mem_edgeSet (D ⊔ SimpleGraph.edge x x')).mp heSup
  rw [SimpleGraph.sup_adj] at hSup
  rcases hSup with hD | hEdge
  · exact (Set.disjoint_left.mp hDREdge)
      ((SimpleGraph.mem_edgeSet D).mpr hD)
      ((SimpleGraph.mem_edgeSet R).mpr hRuv)
  · have hEdge' := (SimpleGraph.edge_adj x x' u v).mp hEdge
    rcases hEdge'.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst u
      subst v
      exact hRedge hRuv
    · subst u
      subst v
      exact hRedge ((R.adj_comm x x').mpr hRuv)

/-- The source residual fiber sum, with the prescribed edge excluded, is
equivalent to the corresponding clean residual carrier. -/
noncomputable def mckayWormaldFixedD_withoutEdgeFiberSigmaEquiv {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') :
    (Σ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      mckayWormaldDoubleLinkSingleLinkFiber i D R.1) ≃
    (Σ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
      mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) := by
  let toFun :
      (Σ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        mckayWormaldDoubleLinkSingleLinkFiber i D R.1) →
      (Σ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) :=
    fun z =>
      ⟨⟨⟨z.1.1,
          mckayWormaldFixedD_residual_disjointSupport_of_disjointSupportSup
            D z.1.1 x x' z.1.2,
          fun v =>
            mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
              i D z.1.1 hiell hit z.2 v⟩,
        mckayWormaldFixedD_residual_avoidsPrescribedEdge
          D z.1.1 x x' hne z.1.2⟩,
        z.2⟩
  let invFun :
      (Σ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) →
      (Σ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        mckayWormaldDoubleLinkSingleLinkFiber i D R.1) :=
    fun z =>
      ⟨⟨z.1.1.1,
          mckayWormaldFixedD_disjointSupportSup_of_cleanResidual
            D z.1.1.1 x x' z.1.1.2.1 z.1.2⟩,
        z.2⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    cases z
    rfl
  · intro z
    cases z
    rfl

/-- The target residual fiber sum, with the prescribed edge restored, is
equivalent to the profiled clean residual carrier. -/
noncomputable def mckayWormaldFixedD_withEdgeFiberSigmaEquiv {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    (Σ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      mckayWormaldDoubleLinkSingleLinkFiber i D
        (R.1 ⊔ SimpleGraph.edge x x')) ≃
    (Σ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
      mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) := by
  let e := edgeFiberSigmaCongrEquiv i D x x' hne hDx
  let upgrade :
      (Σ S : {S : SimpleGraph (Fin n) //
          Disjoint D S ∧ S.Adj x x'},
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1) ≃
      (Σ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
        mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) :=
    { toFun := fun z =>
        ⟨⟨⟨z.1.1, z.1.2.1,
            fun v =>
              mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
                i D z.1.1 hiell hit z.2 v⟩,
          z.1.2.2⟩,
          z.2⟩
      invFun := fun z =>
        ⟨⟨z.1.1.1, z.1.1.2.1, z.1.2⟩, z.2⟩
      left_inv := by
        intro z
        cases z
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  exact e.symm.trans upgrade

theorem mckayWormaldFixedD_withoutEdgeFiber_card_mul_colorFactor_eq_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') :
    (∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1)) *
        2 ^ D.edgeFinset.card =
      Fintype.card
          (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') *
        (Nat.factorial d) ^ n := by
  have hcard := Fintype.card_congr
    (mckayWormaldFixedD_withoutEdgeFiberSigmaEquiv i D x x'
      hiell hit hne)
  have hcard' :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1)) =
      Fintype.card
        (Σ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) := by
    simpa only [Fintype.card_sigma] using hcard
  rw [hcard']
  calc
    Fintype.card
          (Σ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
        2 ^ D.edgeFinset.card =
      ∑ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
          2 ^ D.edgeFinset.card := by
      rw [Fintype.card_sigma, Finset.sum_mul]
    _ = ∑ S : mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x',
        (Nat.factorial d) ^ n := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
        i D S.1.1 hiell hidouble hit S.1.2.1 S.1.2.2
    _ = Fintype.card
          (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') *
        (Nat.factorial d) ^ n := by
      simp

theorem mckayWormaldFixedD_withEdgeFiber_card_mul_colorFactor_eq_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    (∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D
          (R.1 ⊔ SimpleGraph.edge x x'))) *
        2 ^ D.edgeFinset.card =
      Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') *
        (Nat.factorial d) ^ n := by
  have hcard := Fintype.card_congr
    (mckayWormaldFixedD_withEdgeFiberSigmaEquiv i D x x'
      hiell hit hne hDx)
  have hcard' :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x'))) =
      Fintype.card
        (Σ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) := by
    simpa only [Fintype.card_sigma] using hcard
  rw [hcard']
  exact mckayWormaldDoubleLinkSingleLinkFiber_withEdge_card_mul_colorFactor_eq_factorial_pow
    i D x x' hiell hidouble hit

/-- Exact fixed-`D` completion normalization.  The first sum is the target
sum with the prescribed edge restored; the second is the source sum with it
excluded.  Their sum is the full clean residual carrier. -/
theorem mckayWormaldFixedD_residualSigma_card_add_mul_colorFactor_eq_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    ((∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D
          (R.1 ⊔ SimpleGraph.edge x x'))) +
      (∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D R.1))) *
        2 ^ D.edgeFinset.card =
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (Nat.factorial d) ^ n := by
  have hA := mckayWormaldFixedD_withEdgeFiber_card_mul_colorFactor_eq_factorial_pow
    i D x x' hiell hidouble hit hne hDx
  have hB := mckayWormaldFixedD_withoutEdgeFiber_card_mul_colorFactor_eq_factorial_pow
    i D x x' hiell hidouble hit hne
  calc
    ((∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D
          (R.1 ⊔ SimpleGraph.edge x x'))) +
      (∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D R.1))) *
        2 ^ D.edgeFinset.card =
      (∑ R : {R : SimpleGraph (Fin n) //
        Disjoint (D ⊔ SimpleGraph.edge x x') R},
      Fintype.card
        (mckayWormaldDoubleLinkSingleLinkFiber i D
          (R.1 ⊔ SimpleGraph.edge x x'))) *
          2 ^ D.edgeFinset.card +
        (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D R.1)) *
          2 ^ D.edgeFinset.card := by
      rw [add_mul]
    _ = Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') *
          (Nat.factorial d) ^ n +
        Fintype.card
          (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') *
          (Nat.factorial d) ^ n := by
      rw [hA, hB]
    _ = (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') +
        Fintype.card
          (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x')) *
          (Nat.factorial d) ^ n := by ring
    _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (Nat.factorial d) ^ n := by
      rw [mckayWormaldCleanResidualGraph_card_eq_withEdge_add_withoutEdge]

/-- The aggregate McKay ratio is an odds ratio.  Once the source class is known to be nonempty,
the same residual sum is converted to the conditional probability used in Lemma 3.4. -/
theorem mckayWormaldFixedD_residualEdgeProbability_exists_relativeError
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hsource : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x'))
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d)))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x')) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') ≤ M) :
    ∃ r : ℝ,
      let A : ℝ :=
        ∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D
              (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)
      let B : ℝ :=
        ∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)
      A / (A + B) =
          (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSingleEdgeMultigraph x x')
            (fun _ : Fin n => d) * (1 + r)) /
            (1 + mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')
              (fun _ : Fin n => d) * (1 + r)) ∧
        |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) : ℝ) *
          (mckayWormaldMultigraphEdgeCount
            (mckayWormaldSingleEdgeMultigraph x x') : ℝ)) / M := by
  have hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v →
      (D ⊔ SimpleGraph.edge x x').Adj u v := by
    intro u v hD
    rw [SimpleGraph.sup_adj]
    exact Or.inl hD
  rcases mckayWormaldSparseFiberRatio_exists_relativeError
      i D x x' hiell hidouble hit hne hDx hport hg hsource hM hmass hproduct with
    ⟨r, hratio, herr⟩
  have hsource_card :=
    mckayWormaldGraphClass_doubleProfile_card_eq_sum_fiber_card
      i (D ⊔ SimpleGraph.edge x x') D hDG hiell hidouble hit
  have hBnat : 0 <
      ∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) := by
    rw [← hsource_card]
    exact hsource
  have hB :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hBnat)
  refine ⟨r, ?_⟩
  dsimp only
  constructor
  · have hA' := (div_eq_iff hB).mp hratio
    have hA :
        (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D
              (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) =
          (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) *
            (mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')
              (fun _ : Fin n => d) * (1 + r)) := by
      calc
        _ = mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')
              (fun _ : Fin n => d) * (1 + r) *
            (∑ R : {R : SimpleGraph (Fin n) //
                Disjoint (D ⊔ SimpleGraph.edge x x') R},
              (Fintype.card
                (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) := hA'
        _ = _ := by ring
    rw [hA]
    field_simp
    ring
  · exact herr

/-- The completion factors identify the same conditional probability with the clean residual
carrier ratio; this is the exact finite conditioning form used before the weighted estimate. -/
theorem mckayWormaldFixedD_residualEdgeProbability_eq_cleanCarrierRatio
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (hsource : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x'))
        (mckayWormaldDoubleProfileMultigraph D)
        (fun _ : Fin n => d))) :
    let A : ℝ :=
      ∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)
    let B : ℝ :=
      ∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)
    A / (A + B) =
      (Fintype.card
        (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) /
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  have hDG : ∀ ⦃u v : Fin n⦄, D.Adj u v →
      (D ⊔ SimpleGraph.edge x x').Adj u v := by
    intro u v hD
    rw [SimpleGraph.sup_adj]
    exact Or.inl hD
  have hsource_card :=
    mckayWormaldGraphClass_doubleProfile_card_eq_sum_fiber_card
      i (D ⊔ SimpleGraph.edge x x') D hDG hiell hidouble hit
  have hBnat : 0 <
      ∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) := by
    rw [← hsource_card]
    exact hsource
  have hWith := mckayWormaldFixedD_withEdgeFiber_card_mul_colorFactor_eq_factorial_pow
    i D x x' hiell hidouble hit hne hDx
  have hWithout := mckayWormaldFixedD_withoutEdgeFiber_card_mul_colorFactor_eq_factorial_pow
    i D x x' hiell hidouble hit hne
  have hWithoutPos : 0 <
      Fintype.card (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') := by
    have hleft : 0 <
        (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1)) *
          2 ^ D.edgeFinset.card := by
      exact Nat.mul_pos hBnat (pow_pos (by decide) _)
    have hright : 0 <
        Fintype.card
            (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') *
          (Nat.factorial d) ^ n := by
      rw [← hWithout]
      exact hleft
    by_contra hzero
    have hzero' :
        Fintype.card
            (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') = 0 := by
      omega
    rw [hzero', zero_mul] at hright
    exact (Nat.not_lt_zero _ hright)
  have hCleanPos : 0 <
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
    have hpartition := mckayWormaldCleanResidualGraph_card_eq_withEdge_add_withoutEdge
      (d := d) D x x'
    have hwith_nonneg : 0 ≤
        Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') := Nat.zero_le _
    omega
  dsimp only
  have hB :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hBnat)
  have hAreal :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) *
          (2 : ℝ) ^ D.edgeFinset.card =
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) *
          ((Nat.factorial d : ℝ) ^ n) := by
    exact_mod_cast hWith
  have hBreal :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) *
          (2 : ℝ) ^ D.edgeFinset.card =
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ) *
          ((Nat.factorial d : ℝ) ^ n) := by
    exact_mod_cast hWithout
  have hcross :
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) *
          (Fintype.card
            (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ) =
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) *
        (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) := by
    have hK : (2 : ℝ) ^ D.edgeFinset.card ≠ 0 := by positivity
    have hmul :
        ((∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D
              (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) *
            (Fintype.card
              (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ)) *
            (2 : ℝ) ^ D.edgeFinset.card =
          ((Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) *
            (∑ R : {R : SimpleGraph (Fin n) //
              Disjoint (D ⊔ SimpleGraph.edge x x') R},
            (Fintype.card
              (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ))) *
            (2 : ℝ) ^ D.edgeFinset.card := by
      calc
        _ = ((∑ R : {R : SimpleGraph (Fin n) //
              Disjoint (D ⊔ SimpleGraph.edge x x') R},
            (Fintype.card
              (mckayWormaldDoubleLinkSingleLinkFiber i D
                (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) *
              (2 : ℝ) ^ D.edgeFinset.card) *
            (Fintype.card
              (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ) := by ring
        _ = ((Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) *
            ((Nat.factorial d : ℝ) ^ n)) *
            (Fintype.card
              (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ) := by
          rw [hAreal]
        _ = (Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) *
            ((Fintype.card
              (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ) *
              ((Nat.factorial d : ℝ) ^ n)) := by ring
        _ = (Fintype.card
              (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) *
            ((∑ R : {R : SimpleGraph (Fin n) //
              Disjoint (D ⊔ SimpleGraph.edge x x') R},
            (Fintype.card
              (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) *
              (2 : ℝ) ^ D.edgeFinset.card) := by
          rw [hBreal]
        _ = _ := by ring
    exact (mul_right_cancel₀ hK) hmul
  have hABpos : 0 <
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) +
        (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) := by
    have hAnonneg : 0 ≤
        (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D
              (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) := by
      exact_mod_cast (Nat.zero_le
        (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D
              (R.1 ⊔ SimpleGraph.edge x x'))))
    have hBpos : 0 <
        (∑ R : {R : SimpleGraph (Fin n) //
            Disjoint (D ⊔ SimpleGraph.edge x x') R},
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) := by
      exact_mod_cast hBnat
    exact add_pos_of_nonneg_of_pos hAnonneg hBpos
  have hCleanPosR : 0 <
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) := by
    exact_mod_cast hCleanPos
  have hpartitionR :
      (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) +
          (Fintype.card
            (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ) := by
    exact_mod_cast
      (mckayWormaldCleanResidualGraph_card_eq_withEdge_add_withoutEdge
        (d := d) D x x')
  rw [hpartitionR]
  have hcarrier_sum_ne :
      ((Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') : ℝ) +
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithoutEdge (d := d) D x x') : ℝ)) ≠ 0 := by
    rw [← hpartitionR]
    exact ne_of_gt hCleanPosR
  field_simp [ne_of_gt hABpos, hcarrier_sum_ne]
  nlinarith only [hcross]

end
end
end Games.FeigeKilian
