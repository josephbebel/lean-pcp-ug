import Games.FeigeKilian.McKayWormald.P1Shared.ClassAggregate
import Games.FeigeKilian.McKayWormald.P1Shared.UniformConditions

/-!
# McKay--Wormald: uniform relative error for the shared `P₁` correction

The fixed-`D` form of Lemma 3.4 for the shared `P₁` cell keeps, for each edge triple, its own
collision-scale error mass.  This file bounds that mass by `960 (N + d + 2)/n` whenever
`10240 (N + d + 2) ≤ n` and `|E(D)| ≤ N`, and lifts the fixed-`D` estimate to the configuration
class: for `4 ≤ d = o(√n)`, eventually every loop-free, triple-free class with at most `N₂` double
links has its shared intersection aggregate equal to the shared main-term sum times `1 + R`, with
`|R| ≤ 960 (N₂ + d + 2)/n`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- If `10240 (N + d + 2) ≤ n` and `|E(D)| ≤ N`, the Lemma 3.4 error mass
`40 C |E(e)| / (nd/2)` of every edge triple `e` is at most `960 (N + d + 2)/n`, where `C` is the
collision scale of `D` plus the edges of `e`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTriple_errorMass_le_of_scale
    {n d N : ℕ} (D : SimpleGraph (Fin n))
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hD : D.edgeFinset.card ≤ N)
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :
    40 * ((mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d) : ℝ) *
      ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤
      ((960 * (N + d + 2) : ℕ) : ℝ) / (n : ℝ) := by
  have hn : 0 < n := by
    have hQ : 0 < N + d + 2 := by omega
    have hleft : 0 < 10240 * (N + d + 2) := Nat.mul_pos (by norm_num) hQ
    omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hdegreeMax :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · exact Finset.sup_le (fun v hv => le_rfl)
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
  have hsupportD :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D) ≤ D.edgeFinset.card + 2 := by
    refine Finset.sup_le ?_
    intro v hv
    rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
    have hdegD := SimpleGraph.degree_le_card_edgeFinset D v
    omega
  have hsupportD' :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldLoopedSimpleGraphSupport D) ≤ N + 2 :=
    hsupportD.trans (Nat.add_le_add_right hD 2)
  have hcollisionD :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D)
          (fun _ : Fin n => d) ≤
        d * N + d ^ 2 + 3 * d + 1 := by
    unfold mckayWormaldLoopUpperCollisionScale
    rw [hdegreeMax]
    have hmul := Nat.mul_le_mul_left d hsupportD'
    have hmul' : d *
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) ≤
        d * N + 2 * d := by
      simpa [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    omega
  have hstep :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_collisionScale_le_add_three
      D e (fun _ : Fin n => d)
  have hstep' := hstep
  rw [hdegreeMax] at hstep'
  have htemp :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d) ≤
        d * N + d ^ 2 + 3 * d + 1 + 3 * d := by
    exact hstep'.trans (Nat.add_le_add_right hcollisionD _)
  have hGamma :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d) ≤ 4 * d * (N + d + 2) := by
    have hbound : d * N + d ^ 2 + 3 * d + 1 + 3 * d ≤
        4 * d * (N + d + 2) := by
      nlinarith [hd]
    exact htemp.trans hbound
  have hGcard :
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card ≤ 3 :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_edgeFinset_card_le_three e
  let Gamma : ℕ :=
    mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d)
  let g : ℕ :=
    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card
  have hnumNat : 40 * Gamma * g ≤ 480 * d * (N + d + 2) := by
    have hGamma' : Gamma ≤ 4 * d * (N + d + 2) := by
      simpa [Gamma] using hGamma
    have hg' : g ≤ 3 := by
      simpa [g] using hGcard
    calc
      40 * Gamma * g ≤ 40 * (4 * d * (N + d + 2)) * 3 := by
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left 40 hGamma') hg'
      _ = 480 * d * (N + d + 2) := by ring
  have hnumReal : 40 * (Gamma : ℝ) * (g : ℝ) ≤
      ((480 * d * (N + d + 2) : ℕ) : ℝ) := by
    exact_mod_cast hnumNat
  have hMpos : 0 < (n * d) / 2 := by
    have hndpos : 0 < n * d := Nat.mul_pos hn (by omega)
    apply Nat.div_pos
    · omega
    · norm_num
  have hdenEq : (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
      (n : ℝ) * (d : ℝ) / 2 := by
    rw [hsum]
    obtain ⟨k, hk⟩ := hpar
    have hdiv : n * d / 2 = k := by omega
    rw [hdiv]
    have hkR : (n : ℝ) * (d : ℝ) = 2 * (k : ℝ) := by
      exact_mod_cast hk
    rw [hkR]
    ring
  rw [hdenEq]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * (d : ℝ) / 2)).2
  calc
    40 * ((mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d) : ℝ) *
      ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) ≤
        ((480 * d * (N + d + 2) : ℕ) : ℝ) := by
          simpa [Gamma, g, mul_assoc] using hnumReal
    _ = (((960 * (N + d + 2) : ℕ) : ℝ) / (n : ℝ)) *
        ((n : ℝ) * (d : ℝ) / 2) := by
      push_cast
      field_simp [ne_of_gt (show (0 : ℝ) < n by exact_mod_cast hn)]
      ring

/-- For a class with no loops and no triple links, the sum over all graphs `S` of the fixed-`(D,S)`
shared aggregates equals the sum over the clean residual graphs of `D`: other fibres are empty. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate_sum_eq_cleanResidualSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0) (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ S : SimpleGraph (Fin n),
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
        i D S) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
          i D S.1 := by
  let A := Σ S : SimpleGraph (Fin n),
    mckayWormaldDoubleLinkSingleLinkFiber i D S
  let B := Σ S : mckayWormaldCleanResidualGraph (d := d) D,
    mckayWormaldDoubleLinkSingleLinkFiber i D S.1
  let e : A ≃ B :=
    { toFun := fun z =>
        ⟨⟨z.1,
            mckayWormaldDoubleLinkSingleLinkFiber_disjoint i D z.1 z.2,
            fun v =>
              mckayWormaldDoubleLinkSingleLinkFiber_degree_profile
                i D z.1 hiell hit z.2 v⟩,
          z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := by
        rintro ⟨S, p⟩
        rfl
      right_inv := by
        rintro ⟨S, p⟩
        rfl }
  let f : A → ℕ := fun z =>
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight z.2.1.1
  let g : B → ℕ := fun z =>
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionWeight z.2.1.1
  calc
    (∑ S : SimpleGraph (Fin n),
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
          i D S) =
        ∑ z : A, f z := by
      unfold A f
      simp only [mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate]
      rw [Fintype.sum_sigma]
    _ = ∑ z : B, g z := by
      exact Fintype.sum_equiv e f g (by intro z; rfl)
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
          i D S.1 := by
      unfold B g
      simp only [mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate]
      rw [Fintype.sum_sigma]

/-- The shared main-term sum of the class `i`: the sum over `D` of `|fibre(i, D)|` times
`4 (nd - 4m)` times the sum over valid edge triples of the Lemma 3.4 main term, where `m` is the
number of double links of the class. -/
noncomputable def mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ∑ D : SimpleGraph (Fin n),
    (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
      (4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
        (∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d)))

set_option linter.constructorNameAsVariable false in
/-- Lift of a uniform fixed-`D` relative error to the class: if for every `D` with `m` edges and a
clean residual graph the fixed-`D` average of the shared intersections equals its main term times
`1 + R_D` with `|R_D| ≤ B` (and `R_D = 0` when the main term vanishes), then the class aggregate
equals the shared main-term sum times `1 + R` with `|R| ≤ B`. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_exists_relativeError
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
          ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
            mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
              i D S.1 : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
            4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              ((∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d)) * (1 + R)) ∧
          ((∑ e ∈ Finset.univ.filter
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                (d := d) D),
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                (fun _ : Fin n => d)) = 0 → R = 0) ∧
          |R| ≤ B) :
    ∃ R : ℝ,
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
          (1 + R) ∧
      |R| ≤ B := by
  let F : SimpleGraph (Fin n) → ℕ := fun D =>
    ∑ S : SimpleGraph (Fin n),
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
        i D S
  let valid : SimpleGraph (Fin n) →
      (((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) → Prop :=
    fun D => mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D
  let H : SimpleGraph (Fin n) → ℝ := fun D =>
    4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
      (∑ e ∈ Finset.univ.filter (valid D),
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d))
  let r : SimpleGraph (Fin n) → ℝ := fun D =>
    if hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card then
      if hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D) then
        Classical.choose (hfixed D hmatch hclean)
      else 0
    else 0
  let a : SimpleGraph (Fin n) → ℝ := fun D =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) * H D
  have hsumClean (D : SimpleGraph (Fin n)) :
      F D =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
            i D S.1 := by
    simpa [F] using
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate_sum_eq_cleanResidualSum
        i D hiell hit
  have hrSpec (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hclean : 0 < Fintype.card
        (mckayWormaldCleanResidualGraph (d := d) D)) :
      (F D : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
          H D * (1 + r D) ∧
        |r D| ≤ B := by
    have hrD : r D = Classical.choose (hfixed D hmatch hclean) := by
      dsimp [r]
      rw [dite_eq_left hmatch, dite_eq_left hclean]
    have hspec := Classical.choose_spec (hfixed D hmatch hclean)
    refine ⟨?_, ?_⟩
    · calc
        (F D : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
            ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
              mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
                i D S.1 : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
          rw [hsumClean D]
        _ = 4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              ((∑ e ∈ Finset.univ.filter (valid D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d)) *
                (1 + Classical.choose (hfixed D hmatch hclean))) := by
            exact hspec.1
        _ = H D * (1 + r D) := by
          rw [hrD]
          dsimp [H]
          ring
    · rw [hrD]
      exact hspec.2.2
  have hFzero_of_fiber_zero (D : SimpleGraph (Fin n))
      (hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0) :
      F D = 0 := by
    have hEmpty : IsEmpty (mckayWormaldDoubleLinkFiber i D) :=
      Fintype.card_eq_zero_iff.mp hzero
    dsimp [F, mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate]
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro p _
    exact (hEmpty.false p.1).elim
  have hFiberZero_of_not_match (D : SimpleGraph (Fin n))
      (hmatch : ¬ (i.2.1.1 : ℕ) = D.edgeFinset.card) :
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
  have hFiberZero_of_clean_zero (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hzero : Fintype.card
        (mckayWormaldCleanResidualGraph (d := d) D) = 0) :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    have hfactor :=
      mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
        i D hiell hmatch hit
    have hprod : Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        2 ^ D.edgeFinset.card = 0 := by
      rw [hfactor, hzero]
      simp
    rcases Nat.mul_eq_zero.mp hprod with h | h
    · exact h
    · have hpow : 0 < 2 ^ D.edgeFinset.card := by
        positivity
      omega
  have hpoint (D : SimpleGraph (Fin n)) :
      (F D : ℝ) = a D * (1 + r D) := by
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D)
      · have hfiber : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
          have hfactor :=
            mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
              i D hiell hmatch hit
          have hprod : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) *
              2 ^ D.edgeFinset.card := by
            rw [hfactor]
            exact Nat.mul_pos hclean (by positivity)
          exact Nat.pos_of_mul_pos_right hprod
        have hfiberR :
            (0 : ℝ) < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
          exact_mod_cast hfiber
        have hEq := (hrSpec D hmatch hclean).1
        have hEq' := (div_eq_iff (ne_of_gt hfiberR)).mp hEq
        calc
          (F D : ℝ) = (H D * (1 + r D)) *
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := hEq'
          _ = a D * (1 + r D) := by
            dsimp [a]
            ring
      · have hfiber := hFiberZero_of_clean_zero D hmatch (Nat.eq_zero_of_not_pos hclean)
        have ha0 : a D = 0 := by
          dsimp [a]
          rw [hfiber]
          simp
        rw [hFzero_of_fiber_zero D hfiber]
        rw [ha0]
        simp
    · have hfiber := hFiberZero_of_not_match D hmatch
      have ha0 : a D = 0 := by
        dsimp [a]
        rw [hfiber]
        simp
      rw [hFzero_of_fiber_zero D hfiber]
      rw [ha0]
      simp
  have hDG (D : SimpleGraph (Fin n))
      (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
      (he : valid D e) :
      Disjoint D (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) := by
    have he' := he
    dsimp [valid] at he'
    rcases he'.1 with ⟨_, _, _, hnotD₁, hnotD₂, hnotD₃⟩
    dsimp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
    exact disjoint_sup_right.mpr ⟨
      (SimpleGraph.disjoint_edge D).2 hnotD₁,
      disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge D).2 hnotD₂,
        (SimpleGraph.disjoint_edge D).2 hnotD₃⟩⟩
  have hmain (D : SimpleGraph (Fin n))
      (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
      (he : valid D e) :
      0 ≤ mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
        (fun _ : Fin n => d) :=
    mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
      D (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e)
        (hDG D e he)
  have hsum_nonneg (D : SimpleGraph (Fin n)) :
      0 ≤ ∑ e ∈ Finset.univ.filter (valid D),
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d) := by
    apply Finset.sum_nonneg
    intro e he
    exact hmain D e (Finset.mem_filter.mp he).2
  have hH_nonneg (D : SimpleGraph (Fin n)) : 0 ≤ H D := by
    dsimp [H]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hsum_nonneg D)
  have ha : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), 0 ≤ a D := by
    intro D _
    dsimp [a]
    have hcard : 0 ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
      exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i D)))
    exact mul_nonneg hcard (hH_nonneg D)
  have hr : ∀ D ∈ (Finset.univ : Finset (SimpleGraph (Fin n))), |r D| ≤ B := by
    intro D _
    by_cases hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card
    · by_cases hclean : 0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d) D)
      · exact (hrSpec D hmatch hclean).2
      · dsimp [r]
        simp [hmatch, hclean, hB]
    · dsimp [r]
      simp [hmatch, hB]
  have hclassNat :
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i =
        ∑ D : SimpleGraph (Fin n), F D := by
    simpa [F] using
      (mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_eq_fixedDResidualFiberSum
        i)
  have hclassReal :
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n), (F D : ℝ) := by
    exact_mod_cast hclassNat
  rcases mckayWormald_finite_weighted_relativeError_exists
      (s := (Finset.univ : Finset (SimpleGraph (Fin n))))
      (a := a) (r := r) (B := B) ha hr hB with ⟨R, hRsum, hRbound⟩
  have hclass' :
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n), a D * (1 + r D) := by
    calc
      ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
          ∑ D : SimpleGraph (Fin n), (F D : ℝ) := hclassReal
      _ = ∑ D : SimpleGraph (Fin n), a D * (1 + r D) := by
        apply Finset.sum_congr rfl
        intro D _
        exact hpoint D
  refine ⟨R, ?_, hRbound⟩
  calc
    ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
        ∑ D : SimpleGraph (Fin n), a D * (1 + r D) := hclass'
    _ = (∑ D : SimpleGraph (Fin n), a D) * (1 + R) := hRsum
    _ = mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
          (1 + R) := by
      simp only [a, H, valid,
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum]

/-! ## Relative error uniform in the class -/
/-- For `4 ≤ d = o(√n)` and `2 ∣ nd`, eventually, for every loop-free, triple-free class with
`m ≤ N₂` double links and every `D` with `m` edges and a clean residual graph, the fixed-`D`
average of the two shared pair-carrier aggregates equals the main term times `1 + R`, with
`|R| ≤ 960 (N₂ + d + 2)/n` and `R = 0` when the main term vanishes. -/
theorem mckayWormaldSelectors_eventually_P1_symmetricFixedDSharedPairCarrier_conditionalAverage_exists_uniformError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ i : mckayWormaldClassIndex n (d n),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∀ D : SimpleGraph (Fin n),
          (i.2.1.1 : ℕ) = D.edgeFinset.card →
          0 < Fintype.card
            (mckayWormaldCleanResidualGraph (d := d n) D) →
          ∃ R : ℝ,
            ((∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
                  i D S.1 +
                mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
                  i D S.1) : ℕ) : ℝ) /
                (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
              4 * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
                ((∑ e ∈ Finset.univ.filter
                  (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                    (d := d n) D),
                  mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSimpleGraphMultigraph
                      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                    (fun _ : Fin n => d n)) * (1 + R)) ∧
            ((∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d n) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d n)) = 0 → R = 0) ∧
            |R| ≤ ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
              (n : ℝ) := by
  have hlocal :=
    mckayWormaldSelectors_eventually_P1_symmetricFixedDSharedPairCarrier_conditionalAverage_exists_localErrorMass
      d hd hpar hdegree
  have hscale := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hlocal, hscale, hd, hpar, Filter.eventually_gt_atTop (0 : ℕ)] with
      n hlocal hscale hdn hparn hn
  intro i hi hiell hit D hidouble hclean
  obtain ⟨R, hR, hzero, hbound⟩ := hlocal i hi hiell hit D hidouble hclean
  let valid :
      ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) → Prop :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d n) D
  let a :
      ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) → ℝ := fun e =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d n)
  let b :
      ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) → ℝ := fun e =>
    (40 * ((mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d n) : ℝ) *
      ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
      (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ))
  let B : ℝ := ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
    (n : ℝ)
  have hD : D.edgeFinset.card ≤ mckayWormaldN2 n (d n) := by
    omega
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hBpoint (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :
      b e ≤ B := by
    dsimp [b, B]
    exact mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTriple_errorMass_le_of_scale
      D hdn hparn hscale hD e
  have hDG (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
      (he : valid e) :
      Disjoint D (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) := by
    rcases he.1 with ⟨_, _, _, hnotD₁, hnotD₂, hnotD₃⟩
    dsimp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
    exact disjoint_sup_right.mpr ⟨
      (SimpleGraph.disjoint_edge D).2 hnotD₁,
      disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge D).2 hnotD₂,
        (SimpleGraph.disjoint_edge D).2 hnotD₃⟩⟩
  have ha : ∀ e ∈ Finset.univ.filter valid, 0 ≤ a e := by
    intro e he
    exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
      D (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e)
        (hDG e (Finset.mem_filter.mp he).2)
  have hsumNonneg :
      0 ≤ ∑ e ∈ Finset.univ.filter valid, a e := by
    exact Finset.sum_nonneg ha
  have hbound' :
      |R| * (∑ e ∈ Finset.univ.filter valid, a e) ≤
        ∑ e ∈ Finset.univ.filter valid, a e * b e := by
    simpa [valid, a, b] using hbound
  have hsumUpper :
      (∑ e ∈ Finset.univ.filter valid, a e * b e) ≤
        B * (∑ e ∈ Finset.univ.filter valid, a e) := by
    calc
      (∑ e ∈ Finset.univ.filter valid, a e * b e) ≤
          ∑ e ∈ Finset.univ.filter valid, a e * B := by
        apply Finset.sum_le_sum
        intro e he
        exact mul_le_mul_of_nonneg_left (hBpoint e) (ha e he)
      _ = B * (∑ e ∈ Finset.univ.filter valid, a e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        ring
  have huniform : |R| ≤ B := by
    by_cases hA : (∑ e ∈ Finset.univ.filter valid, a e) = 0
    · have hRzero : R = 0 := by
        apply hzero
        simpa [valid, a] using hA
      rw [hRzero]
      simpa only [abs_zero] using hB
    · have hApos : 0 < ∑ e ∈ Finset.univ.filter valid, a e :=
        lt_of_le_of_ne hsumNonneg (Ne.symm hA)
      exact le_of_mul_le_mul_right (hbound'.trans hsumUpper) hApos
  refine ⟨R, ?_, ?_, ?_⟩
  · exact hR
  · exact hzero
  · simpa [B] using huniform

/-- The class-level relative error of the shared `P₁` correction: for `4 ≤ d = o(√n)` and
`2 ∣ nd`, eventually every loop-free, triple-free class with at most `N₂` double links has shared
intersection aggregate equal to the shared main-term sum times `1 + R`, with
`|R| ≤ 960 (N₂ + d + 2)/n`. -/
theorem mckayWormaldSelectors_eventually_P1_sharedPairwiseIntersectionClassAggregate_exists_relativeError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ i : mckayWormaldClassIndex n (d n),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∃ R : ℝ,
          ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
            mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
              (1 + R) ∧
          |R| ≤ ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
            (n : ℝ) := by
  have hfixed :=
    mckayWormaldSelectors_eventually_P1_symmetricFixedDSharedPairCarrier_conditionalAverage_exists_uniformError
      d hd hpar hdegree
  filter_upwards [hfixed, Filter.eventually_gt_atTop (0 : ℕ)] with n hfixed hn
  intro i hi hiell hit
  let B : ℝ := ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
    (n : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  let hfixed' := fun (D : SimpleGraph (Fin n))
      (hmatch : (i.2.1.1 : ℕ) = D.edgeFinset.card)
      (hclean : 0 < Fintype.card
        (mckayWormaldCleanResidualGraph (d := d n) D)) =>
    Exists.elim (hfixed i hi hiell hit D hmatch hclean) (fun R hspec =>
      let hsum :
          (∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
            mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
              i D S.1) =
            ∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
                  i D S.1 +
                mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
                  i D S.1) := by
        apply Finset.sum_congr rfl
        intro S _
        exact
          mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate_eq_sharedPairCarrierAggregates
            i D S.1
      have hR' :
          ((∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
            mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionFixedDResidualFiberAggregate
              i D S.1 : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
            4 * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
              ((∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d n) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d n)) * (1 + R)) := by
        rw [hsum]
        exact hspec.1
      Exists.intro R (And.intro hR' (And.intro hspec.2.1 hspec.2.2)))
  have hclass :=
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_exists_relativeError
      i hiell hit B hB hfixed'
  simpa only [B] using hclass

end
end
end Games.FeigeKilian
