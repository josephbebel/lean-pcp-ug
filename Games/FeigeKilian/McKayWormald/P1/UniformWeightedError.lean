import Games.FeigeKilian.McKayWormald.P1.ClassWeightedError
import Games.FeigeKilian.McKayWormald.P1.ForwardUpperBound
import Games.FeigeKilian.McKayWormald.P1Shared.UniformConditions
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph
import Games.FeigeKilian.McKayWormald.Lemma34.ProbabilityScale

/-!
# McKay--Wormald: the class-uniform four-event `P₁` aggregate

The fixed-`D` weighted-neighbour estimate of `P1.WeightedIncidence` is asymptotic along one
sequence of graphs `D`.  The class aggregate in Lemma 4.4 of McKay--Wormald needs a finite form in
which the one-edge hypotheses hold for every double-link graph with at most `N` edges, once
`10240 (N + d + 2) ≤ n`.  This file proves that uniform statement, with relative error at most
`160 d² / (nd/2)`, lifts it to one class-level error, and then rewrites the resulting cross-degree
sum as the unrestricted product minus the diagonal and `D`-edge pairs, the form used in the
`Q_v`/`S_v` comparison of the paper.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- If `10240 (N + d + 2) ≤ n` and `|E(D)| ≤ N`, then for every pair `x, x'` the side conditions
of the single-edge form of Lemma 3.4 hold for adding `x-x'` to `D` (positive edge count, port count,
maximum degree `d`, mass, product and `1/32` smallness conditions), and the collision scale is at
most `4d (N + d + 2)`. -/
theorem mckayWormaldDSwitchingForwardP1_oneEdge_sideConditions_of_scale
    {n d N : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hD : D.edgeFinset.card ≤ N) :
    0 < (∑ _v : Fin n, d) / 2 ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2) ∧
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d ∧
      1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d) ∧
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) + 1) ≤
        (∑ _v : Fin n, d) / 2 ∧
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) ≤
        (∑ _v : Fin n, d) / 2 ∧
      ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 ∧
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d) ≤
        4 * d * (N + d + 2) := by
  have hn : 0 < n := by
    have hQ : 0 < N + d + 2 := by omega
    have hleft : 0 < 10240 * (N + d + 2) :=
      Nat.mul_pos (by norm_num) hQ
    omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  obtain ⟨hM, hport, hdegreeMax, hg⟩ :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_global_sideConditions_of_pos
      hd hn hpar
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
  let Gamma : ℕ :=
    mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ SimpleGraph.edge x x')) (fun _ : Fin n => d)
  have hGammaStep : Gamma ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) + d := by
    simpa [Gamma, hdegreeMax] using
      (mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
        D x x' (fun _ : Fin n => d))
  have hGamma : Gamma ≤ 4 * d * (N + d + 2) := by
    have htemp : Gamma ≤ d * N + d ^ 2 + 4 * d + 1 := by
      have htemp' := Nat.add_le_add_right hcollisionD d
      omega
    nlinarith [htemp, hD, hd]
  have hGammaTwo : 2 ≤ Gamma := by
    dsimp [Gamma]
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hscaleD : 10240 * (d * (N + d + 2)) ≤ n * d := by
    have h := Nat.mul_le_mul_right d hscale
    nlinarith
  have hmassBound :
      4 * (2 * D.edgeFinset.card + Gamma + 1) ≤ n * d := by
    have hA : 4 * (2 * D.edgeFinset.card + Gamma + 1) ≤
        4 * (2 * N + 4 * d * (N + d + 2) + 1) := by
      nlinarith [hD, hGamma]
    have hB0 : 2 * N + 4 * d * (N + d + 2) + 1 ≤
        7 * (d * (N + d + 2)) := by
      nlinarith
    have hB : 28 * (d * (N + d + 2)) ≤ n * d := by
      nlinarith
    nlinarith
  have hmass' :
      2 * (2 * D.edgeFinset.card + Gamma + 1) ≤ n * d / 2 := by
    let A := 2 * D.edgeFinset.card + Gamma + 1
    have hA : 4 * A ≤ n * d := by
      simpa [A] using hmassBound
    obtain ⟨k, hk⟩ := hpar
    have hA' : 4 * A ≤ 2 * k := by
      simpa [hk] using hA
    have hA'' : 2 * A ≤ k := by omega
    have hkdiv : n * d / 2 = k := by omega
    simpa [A, hkdiv] using hA''
  have hmass :
      2 * (2 * D.edgeFinset.card + Gamma + 1) ≤
        (∑ _v : Fin n, d) / 2 := by
    simpa [hsum] using hmass'
  have hprod64 : 64 * Gamma ≤ n * d := by
    have hA : 64 * Gamma ≤ 64 * (4 * d * (N + d + 2)) := by
      exact Nat.mul_le_mul_left 64 hGamma
    have hB : 64 * (4 * d * (N + d + 2)) ≤
        10240 * (d * (N + d + 2)) := by
      have h := Nat.mul_le_mul_right (d * (N + d + 2))
        (by norm_num : (64 * 4 : ℕ) ≤ 10240)
      calc
        64 * (4 * d * (N + d + 2)) =
            (64 * 4) * (d * (N + d + 2)) := by ring
        _ ≤ 10240 * (d * (N + d + 2)) := by simpa using h
    exact le_trans hA (le_trans hB hscaleD)
  have hprod' : 2 * Gamma ≤ n * d / 2 := by
    let P := Gamma
    have hPscale : 4 * P ≤ 64 * Gamma := by
      dsimp [P]
      omega
    have hP : 4 * P ≤ n * d := le_trans hPscale hprod64
    obtain ⟨k, hk⟩ := hpar
    have hP' : 4 * P ≤ 2 * k := by
      simpa [hk] using hP
    have hP'' : 2 * P ≤ k := by omega
    have hkdiv : n * d / 2 = k := by omega
    simpa [P, hkdiv] using hP''
  have hprod : 2 * Gamma ≤ (∑ _v : Fin n, d) / 2 := by
    simpa [hsum] using hprod'
  have hsmall' :
      ((Gamma : ℝ) / (((n * d / 2 : ℕ) : ℝ))) ≤ 1 / 32 := by
    have hden : (((n * d / 2 : ℕ) : ℝ)) = (n * d : ℝ) / 2 := by
      obtain ⟨k, hk⟩ := hpar
      have hdiv : n * d / 2 = k := by omega
      rw [hdiv, ← Nat.cast_mul, hk]
      norm_num
    rw [hden]
    have hdenpos : (0 : ℝ) < (n * d : ℝ) / 2 := by positivity
    apply (div_le_iff₀ hdenpos).2
    have hprodR : (64 : ℝ) * (Gamma : ℝ) ≤ (n * d : ℝ) := by
      exact_mod_cast hprod64
    have hmul := mul_le_mul_of_nonneg_left hprodR
      (by norm_num : (0 : ℝ) ≤ 1 / 64)
    calc
      (Gamma : ℝ) = (1 / 64 : ℝ) * ((64 : ℝ) * (Gamma : ℝ)) := by ring
      _ ≤ (1 / 64 : ℝ) * (n * d : ℝ) := hmul
      _ = (1 / 32 : ℝ) * ((n * d : ℝ) / 2) := by ring
  have hsmall :
      ((Gamma : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) ≤ 1 / 32 := by
    rw [hsum]
    exact hsmall'
  refine ⟨hM, hport, hdegreeMax, hg, ?_, ?_, ?_, ?_⟩
  · rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
    simpa [Gamma] using hmass
  · simpa [Gamma] using hprod
  · simpa [Gamma] using hsmall
  · simpa [Gamma] using hGamma

/-- For `x ≠ x'`, the clean residual graphs containing the edge `x-x'` are equinumerous with the
clean residual graphs containing the prescribed graph `SimpleGraph.edge x x'`. -/
theorem mckayWormaldCleanResidualGraphWithEdge_card_eq_prescribedGraph_card
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') :
    Fintype.card (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') =
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (SimpleGraph.edge x x')) := by
  let e :
      mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' ≃
        mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D (SimpleGraph.edge x x') :=
    { toFun := fun S =>
        ⟨S.1, by
          intro u v huv
          have huv' := (SimpleGraph.edge_adj x x' u v).mp huv
          rcases huv'.1 with huv' | huv'
          · rw [huv'.1, huv'.2]
            exact S.2
          · rw [huv'.1, huv'.2]
            exact S.2.symm⟩
      invFun := fun S =>
        ⟨S.1, by
          have h := S.2 x x' ((SimpleGraph.edge_adj x x' x x').2
            ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
          exact h⟩
      left_inv := by
        intro S
        rfl
      right_inv := by
        intro S
        rfl }
  exact Fintype.card_congr e

/-- The multigraph of the simple graph `SimpleGraph.edge x x'` is the single-edge multigraph
`mckayWormaldSingleEdgeMultigraph x x'`. -/
theorem mckayWormaldSimpleGraphMultigraph_edge_eq_singleEdgeMultigraph
    {n : ℕ} (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x') =
      mckayWormaldSingleEdgeMultigraph x x' := by
  have hext : ∀ (A B : MckayWormaldMultigraph (Fin n)),
      (∀ u v, A.multiplicity u v = B.multiplicity u v) → A = B := by
    intro A B h
    cases A with
    | mk Am Ac =>
      cases B with
      | mk Bm Bc =>
        congr
        funext u v
        exact h u v
  apply hext
  intro u v
  simp only [mckayWormaldSimpleGraphMultigraph, mckayWormaldSingleEdgeMultigraph]
  rw [show (SimpleGraph.edge x x').Adj u v ↔
      (u = x ∧ v = x') ∨ (u = x' ∧ v = x) by
    exact mckayWormaldSingleEdgeMultigraph_adj_iff x x' hne u v]
  by_cases h : (u = x ∧ v = x') ∨ (u = x' ∧ v = x) <;> simp [h]

/-- Finite fixed-`D` estimate for the four `P₁` events: for a loop-free, triple-free class with
`|E(D)| ≤ N` double links and a clean residual graph of `D`, if `10240 (N + d + 2) ≤ n`, the
four-event aggregate divided by `|fibre(i, D)|` equals `8 (nd - 4m)` times
`∑_e deg_D(e₁) (d - 2 deg_D(e₂)) Mₑ (1 + R)`, with `|R| ≤ 160 d² / (nd/2)`. -/
theorem mckayWormaldDSwitchingForwardP1_fixedD_conditionalAverage_exists_uniformError_of_scale
    {n d N : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hD : D.edgeFinset.card ≤ N)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D)) :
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
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                (fun _ : Fin n => d) * (1 + R))) ∧
      |R| ≤ 160 * (((d ^ 2 : ℕ) : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
  let valid : (Fin n × Fin n) → Prop := fun e =>
    e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2
  let w : (Fin n × Fin n) → ℝ := fun e =>
    (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ))
  let A : (Fin n × Fin n) → ℝ := fun e =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSingleEdgeMultigraph e.1 e.2)
      (fun _ : Fin n => d)
  let M : ℕ := (∑ _v : Fin n, d) / 2
  let B : ℝ := 160 * (((d ^ 2 : ℕ) : ℝ)) / (M : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hprob : ∀ e : Fin n × Fin n, valid e →
      ∃ r : ℝ,
        (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) : ℝ) /
        (Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
          A e * (1 + r) ∧
        |r| ≤ 160 * (((d ^ 2 : ℕ) : ℝ)) / (M : ℝ) := by
    intro e he
    have hside :=
      mckayWormaldDSwitchingForwardP1_oneEdge_sideConditions_of_scale
        D e.1 e.2 hd hpar hscale hD
    rcases he with ⟨hne, hDx⟩
    rcases hside with ⟨hM, hport, hdegreeMax, hg, hmass, hprod, hsmall, hGamma⟩
    obtain ⟨S₀⟩ := Fintype.card_pos_iff.mp hclean
    have hsupportD :
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport D) ≤ d + 2 := by
      refine Finset.sup_le ?_
      intro v hv
      rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
      have hprof := S₀.2.2 v
      omega
    have hbase :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) ≤
          1 + d + d ^ 2 + d * (d + 2) := by
      unfold mckayWormaldLoopUpperCollisionScale
      rw [hdegreeMax]
      have hmul := Nat.mul_le_mul_left d hsupportD
      omega
    have hstep :=
      mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
        D e.1 e.2 (fun _ : Fin n => d)
    rw [hdegreeMax] at hstep
    have hbase' := Nat.add_le_add_right hbase d
    have hpoly : 1 + 2 * d ^ 2 + 4 * d ≤ 4 * d ^ 2 := by
      nlinarith
    have hGammaSharp :
        mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) ≤
          4 * d ^ 2 := by
      calc
        _ ≤ mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport D) (fun _ : Fin n => d) + d := hstep
        _ ≤ 1 + d + d ^ 2 + d * (d + 2) + d := hbase'
        _ = 1 + 2 * d ^ 2 + 4 * d := by ring
        _ ≤ 4 * d ^ 2 := hpoly
    have hedgeProb :
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge e.1 e.2)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge e.1 e.2)
            Sym2.instFintype
            (fun _ _ => Classical.propDecidable _))).card = 1 := by
      calc
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge e.1 e.2)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge e.1 e.2)
              Sym2.instFintype
              (fun _ _ => Classical.propDecidable _))).card =
            (SimpleGraph.edge e.1 e.2).edgeFinset.card := by
          apply congrArg Finset.card
          ext z
          simp [SimpleGraph.edgeFinset, SimpleGraph.edgeSet]
        _ = 1 := mckayWormaldLemma35_simpleEdge_default_card_eq_one
          e.1 e.2 hne
    have hM' : 0 < M := by
      simpa [M] using hM
    have hmassG :
        2 * (mckayWormaldMultigraphEdgeCount
            (mckayWormaldDoubleProfileMultigraph D) +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) +
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldSingleEdgeMultigraph e.1 e.2)) ≤ M := by
      have hmass' := hmass
      rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq] at hmass'
      rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
        mckayWormaldSingleEdgeMultigraph_edgeCount_eq_one e.1 e.2 hne]
      simpa [M] using hmass'
    have hmassProb :
        2 * (2 * D.edgeFinset.card +
          mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) +
          (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge e.1 e.2)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge e.1 e.2)
              Sym2.instFintype
              (fun _ _ => Classical.propDecidable _))).card) ≤ M := by
      have hmass' := hmass
      rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq] at hmass'
      rw [hedgeProb]
      simpa [M] using hmass'
    have hproductG :
        2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) *
          (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge e.1 e.2)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge e.1 e.2)
              Sym2.instFintype
              (fun _ _ => Classical.propDecidable _))).card ≤ M := by
      rw [hedgeProb]
      simpa [M] using hprod
    have hbsmall :
        ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) : ℝ) *
          ((@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge e.1 e.2)
            (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge e.1 e.2)
              Sym2.instFintype
              (fun _ _ => Classical.propDecidable _))).card : ℝ)) /
            (M : ℝ) ≤ 1 / 32 := by
      rw [hedgeProb]
      simpa [M] using hsmall
    have hDG : Disjoint D (SimpleGraph.edge e.1 e.2) :=
      (SimpleGraph.disjoint_edge D).2 hDx
    have hsource :=
      mckayWormaldFixedD_source_card_pos_of_clean_carrier_mass_scale
        i D e.1 e.2 hiell hidouble hit hne hDx hport hg hmassG hclean
    obtain ⟨r, hr, hrbound⟩ :=
      mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
        D (SimpleGraph.edge e.1 e.2) hDG hsource hM' hmassProb hproductG hport
          hg hbsmall
    refine ⟨r, ?_, ?_⟩
    · rw [mckayWormaldCleanResidualGraphWithEdge_card_eq_prescribedGraph_card
        D e.1 e.2 hne]
      rw [mckayWormaldSimpleGraphMultigraph_edge_eq_singleEdgeMultigraph
        e.1 e.2 hne] at hr
      simpa [A] using hr
    · rw [hedgeProb] at hrbound
      have hGammaR :
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) : ℕ) : ℝ) ≤
          ((4 * d ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hGammaSharp
      have hMreal : (0 : ℝ) ≤ (M : ℝ) := by positivity
      calc
        |r| ≤ 40 *
            (((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ SimpleGraph.edge e.1 e.2)) (fun _ : Fin n => d) : ℕ) : ℝ)) /
              (M : ℝ) := by simpa [M] using hrbound
        _ ≤ 40 * (((4 * d ^ 2 : ℕ) : ℝ)) / (M : ℝ) := by
          apply div_le_div_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hGammaR (by norm_num)
          · exact hMreal
        _ = 160 * (((d ^ 2 : ℕ) : ℝ)) / (M : ℝ) := by
          norm_num [Nat.cast_mul]
          ring
  let r : (Fin n × Fin n) → ℝ := fun e =>
    if he : valid e then Classical.choose (hprob e he) else 0
  have hrspec (e : Fin n × Fin n) (he : valid e) :
      (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) : ℝ) /
      (Fintype.card
            (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        A e * (1 + r e) ∧
      |r e| ≤ 160 * (((d ^ 2 : ℕ) : ℝ)) / (M : ℝ) := by
    dsimp [r]
    rw [dite_eq_left he]
    exact Classical.choose_spec (hprob e he)
  have hratioZero (e : Fin n × Fin n) (he : ¬ valid e) :
      (Fintype.card
          (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) : ℝ) /
          (Fintype.card
            (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) = 0 := by
    have hbad : e.1 = e.2 ∨ D.Adj e.1 e.2 := by
      by_cases heq : e.1 = e.2
      · exact Or.inl heq
      · by_cases hD : D.Adj e.1 e.2
        · exact Or.inr hD
        · exact False.elim (he ⟨heq, hD⟩)
    have hzero :=
      mckayWormaldCleanResidualGraphWithEdge_card_eq_zero_of_forbiddenEndpoint
        (d := d) D e.1 e.2 hbad
    simp [hzero]
  have hcond :=
    mckayWormaldCleanResidualGraph_weightedNeighborResidualDegree_conditionalExpectation
      (d := d) D hclean
  have haggregate :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w' ∈ S.1.neighborFinset v, S.1.degree w') : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        ∑ e ∈ Finset.univ.filter valid, w e * (A e * (1 + r e)) := by
    calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w' ∈ S.1.neighborFinset v, S.1.degree w') : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
          ∑ e : Fin n × Fin n,
            (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
              ((Fintype.card
                (mckayWormaldCleanResidualGraphWithEdge
                  (d := d) D e.1 e.2) : ℝ) /
                Fintype.card
                  (mckayWormaldCleanResidualGraph (d := d) D))) := by
        rw [hcond]
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = ∑ e ∈ Finset.univ.filter valid, w e * (A e * (1 + r e)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hev : valid e
        · rw [ite_eq_left hev]
          rw [(hrspec e hev).1]
        · rw [ite_eq_right hev]
          simp [hratioZero e hev]
  have hA_nonneg (e : Fin n × Fin n) (he : valid e) : 0 ≤ A e := by
    exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_nonneg
      D e.1 e.2 he.1 he.2
  have hw_nonneg (e : Fin n × Fin n) : 0 ≤ w e := by
    dsimp [w]
    positivity
  have ha : ∀ e ∈ Finset.univ.filter valid, 0 ≤ w e * A e := by
    intro e he
    exact mul_nonneg (hw_nonneg e) (hA_nonneg e (Finset.mem_filter.mp he).2)
  have hr' : ∀ e ∈ Finset.univ.filter valid, |r e| ≤ B := by
    intro e he
    have hpoint := (hrspec e (Finset.mem_filter.mp he).2).2
    simpa [B] using hpoint
  rcases mckayWormald_finite_weighted_relativeError_exists
      (s := Finset.univ.filter valid) (a := fun e => w e * A e)
      (r := r) (B := B) ha hr' hB with ⟨R, hRsum, hRbound⟩
  have haggregateR :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        ∑ v : Fin n, D.degree v *
          (∑ w' ∈ S.1.neighborFinset v, S.1.degree w') : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        ∑ e ∈ Finset.univ.filter valid, w e * (A e * (1 + R)) := by
    calc
      _ = ∑ e ∈ Finset.univ.filter valid, w e * (A e * (1 + r e)) := haggregate
      _ = ∑ e ∈ Finset.univ.filter valid, (w e * A e) * (1 + r e) := by
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = (∑ e ∈ Finset.univ.filter valid, w e * A e) * (1 + R) := hRsum
      _ = ∑ e ∈ Finset.univ.filter valid, w e * (A e * (1 + R)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e he
        ring
  have hfixed :=
    mckayWormaldDSwitchingForwardP1_fixedD_conditionalAverage_eq_crossWeightedMainTerm
      i D hiell hidouble hit hclean haggregateR
  refine ⟨R, ?_, ?_⟩
  · convert hfixed using 1
    · congr 1
      apply Finset.sum_congr rfl
      intro e he
      ring
  · simpa [B, M] using hRbound

/-- For constant degree `d` and a non-loop pair `x-x'` that is not a `D`-edge, the single-edge
main term is `(d - 2 deg_D(x)) (d - 2 deg_D(x')) / (nd - 4|E(D)|)`, with the residual-capacity
denominator of the paper's switching count. -/
theorem mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_eq_regularResidualProduct
    {n d : ℕ} (hpar : 2 ∣ n * d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x') (fun _ => d) =
      ((d - 2 * D.degree x : ℕ) : ℝ) *
          ((d - 2 * D.degree x' : ℕ) : ℝ) /
        ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ) := by
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge D x x' hne hDx]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hden : 2 * (n * d / 2 - 2 * D.edgeFinset.card) =
      n * d - 4 * D.edgeFinset.card := by
    obtain ⟨k, hk⟩ := hpar
    omega
  have hden_cast :
      (2 : ℝ) * ((n * d / 2 - 2 * D.edgeFinset.card : ℕ) : ℝ) =
        ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ) := by
    norm_cast
  congr 1

/-- For `4 ≤ d = o(√n)` and `2 ∣ nd`, eventually the fixed-`D` estimate holds, with the explicit
main term, for every loop-free, triple-free class with `m ≤ N₂` double links and every `D` with `m`
edges and a clean residual graph. -/
theorem mckayWormaldSelectors_eventually_P1_fixedD_conditionalAverage_exists_uniformError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∀ D : SimpleGraph (Fin n),
          (i.2.1.1 : ℕ) = D.edgeFinset.card →
          0 < Fintype.card (mckayWormaldCleanResidualGraph (d := d n) D) →
          ∃ R : ℝ,
            ((∑ S : SimpleGraph (Fin n),
              mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
                i D S : ℕ) : ℝ) /
                (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
              (8 : ℝ) * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
                (∑ e ∈ Finset.univ.filter
                  (fun e : Fin n × Fin n =>
                    e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                  (((D.degree e.1 * (d n - 2 * D.degree e.2) : ℕ) : ℝ) *
                    ((((d n - 2 * D.degree e.1 : ℕ) : ℝ) *
                      ((d n - 2 * D.degree e.2 : ℕ) : ℝ)) /
                      ((n * d n - 4 * D.edgeFinset.card : ℕ) : ℝ)) *
                      (1 + R))) ∧
            |R| ≤ 160 * (((d n ^ 2 : ℕ) : ℝ)) /
                (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ) := by
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hbudget, hd, hpar] with n hscale hdn hparn
  intro i hi hiell hit D hidouble hclean
  have hD : D.edgeFinset.card ≤ mckayWormaldN2 n (d n) := by
    omega
  obtain ⟨R, hR, hRbound⟩ :=
    mckayWormaldDSwitchingForwardP1_fixedD_conditionalAverage_exists_uniformError_of_scale
      i D hiell hidouble hit hdn hparn hscale hD hclean
  refine ⟨R, ?_, hRbound⟩
  convert hR using 1
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  have he' := Finset.mem_filter.mp he
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_eq_regularResidualProduct
    hparn D e.1 e.2 he'.2.1 he'.2.2]

/-- Class-level form: for `4 ≤ d = o(√n)` and `2 ∣ nd`, eventually every loop-free, triple-free
class with at most `N₂` double links has four-event aggregate equal to the `|fibre(i, D)|`-weighted
sum over `D` of the fixed-`D` main terms, times `1 + R` with `|R| ≤ 160 d² / (nd/2)`. -/
theorem mckayWormaldSelectors_eventually_P1_classAggregate_exists_uniformError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ∃ R : ℝ,
          ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
            (∑ D : SimpleGraph (Fin n),
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
                ((8 : ℝ) * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
                  (∑ e ∈ Finset.univ.filter
                    (fun e : Fin n × Fin n =>
                      e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                    (((D.degree e.1 * (d n - 2 * D.degree e.2) : ℕ) : ℝ) *
                      ((((d n - 2 * D.degree e.1 : ℕ) : ℝ) *
                        ((d n - 2 * D.degree e.2 : ℕ) : ℝ)) /
                        ((n * d n - 4 * D.edgeFinset.card : ℕ) : ℝ)))))) *
              (1 + R) ∧
          |R| ≤ 160 * (((d n ^ 2 : ℕ) : ℝ)) /
              (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ) := by
  have hfixedAll :=
    mckayWormaldSelectors_eventually_P1_fixedD_conditionalAverage_exists_uniformError
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hpar' := hpar
  filter_upwards [hfixedAll, hbudget, hpar'] with n hfixedAll hscale hparn
  intro i hi hiell hit
  let B : ℝ :=
    160 * (((d n ^ 2 : ℕ) : ℝ)) /
      (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hfixed :
      ∀ D : SimpleGraph (Fin n),
        (i.2.1.1 : ℕ) = D.edgeFinset.card →
        0 < Fintype.card
          (mckayWormaldCleanResidualGraph (d := d n) D) →
        ∃ R : ℝ,
          ((∑ S : SimpleGraph (Fin n),
            mckayWormaldDSwitchingForwardP1_fourBranchFixedDResidualFiberAggregate
              i D S : ℕ) : ℝ) /
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
            (8 : ℝ) * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (fun e : Fin n × Fin n =>
                  e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
                (((D.degree e.1 * (d n - 2 * D.degree e.2) : ℕ) : ℝ) *
                  (mckayWormaldGraphClassRatioMainTerm
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph e.1 e.2)
                    (fun _ : Fin n => d n) * (1 + R)))) ∧
          |R| ≤ B := by
    intro D hidouble hclean
    obtain ⟨R, hR, hRbound⟩ := hfixedAll i hi hiell hit D hidouble hclean
    refine ⟨R, ?_, ?_⟩
    · convert hR using 1
      · congr 1
        apply Finset.sum_congr rfl
        intro e he
        have he' := Finset.mem_filter.mp he
        rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_eq_regularResidualProduct
          hparn D e.1 e.2 he'.2.1 he'.2.2]
        ring
    · simpa [B] using hRbound
  obtain ⟨R, hR, hRbound⟩ :=
    mckayWormaldDSwitchingForwardP1_classAggregate_exists_relativeError
      i hiell hit B hB hfixed
  refine ⟨R, ?_, ?_⟩
  · convert hR using 1
    congr 1
    apply Finset.sum_congr rfl
    intro D hD
    congr 2
    apply Finset.sum_congr rfl
    intro e he
    have he' := Finset.mem_filter.mp he
    rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_singleEdge_eq_regularResidualProduct
      hparn D e.1 e.2 he'.2.1 he'.2.2]
  · simpa [B] using hRbound

/-- The four-event `P₁` class aggregate divided by `4 |class| · 4m (nd - 4m)²`, where `m` is the
number of double links: the normalization by the four symmetric orientations and the number of
initial choices. -/
noncomputable def mckayWormaldDSwitchingForwardP1_normalizedClassAggregate
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) /
    (4 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
      (4 * (i.2.1.1 : ℝ) *
        (((n * d - 4 * i.2.1.1) ^ 2 : ℕ) : ℝ)))

/-- The class-level cross-degree sum: over `D`, `|fibre(i, D)|` times the sum over non-loop
non-`D` pairs `(v, w)` of `deg_D(v) (d - 2 deg_D(w)) (d - 2 deg_D(v)) (d - 2 deg_D(w)) /
(nd - 4|E(D)|)`. -/
noncomputable def mckayWormaldDSwitchingForwardP1_crossWeightedClassSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  ∑ D : SimpleGraph (Fin n),
    (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
      (∑ e ∈ Finset.univ.filter
        (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
        (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
          ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
            ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ))))

/-- If the class aggregate is `8 (nd - 4m)` times the cross-degree sum times `1 + R`, the
normalized aggregate is the cross-degree sum divided by `2m (nd - 4m) |class|`, times `1 + R`. -/
theorem mckayWormaldDSwitchingForwardP1_normalizedClassAggregate_eq_crossWeightedClassSum_mul
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hdelta : 0 < (i.2.1.1 : ℕ))
    (hres : 4 * (i.2.1.1 : ℕ) < n * d)
    {R : ℝ}
    (haggregate :
      ((mckayWormaldDSwitchingForwardP1_fourBranchClassAggregate i : ℕ) : ℝ) =
        (8 : ℝ) * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i * (1 + R)) :
    mckayWormaldDSwitchingForwardP1_normalizedClassAggregate i =
      (mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i /
        (2 * (i.2.1.1 : ℝ) *
          (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ))) * (1 + R) := by
  have hres' : 0 < n * d - 4 * (i.2.1.1 : ℕ) := by
    omega
  have hcard' : (0 : ℝ) < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hcard
  have hdelta' : (0 : ℝ) < (i.2.1.1 : ℝ) := by
    exact_mod_cast hdelta
  have hres'' : (0 : ℝ) < ((n * d - 4 * i.2.1.1 : ℕ) : ℝ) := by
    exact_mod_cast hres'
  unfold mckayWormaldDSwitchingForwardP1_normalizedClassAggregate
  rw [haggregate]
  norm_num [Nat.cast_pow]
  field_simp [ne_of_gt hcard', ne_of_gt hdelta', ne_of_gt hres'']
  ring

/-- The fixed-`D` cross-degree sum equals the unrestricted product
`(∑_v deg_D(v) (d - 2 deg_D(v))) (∑_w (d - 2 deg_D(w))²) / (nd - 4|E(D)|)` minus the contribution
of the excluded pairs (diagonal pairs and `D`-edges).  This is the step "sum over all
possibilities and subtract those not in `X(R)`" in the proof of Lemma 4.4 of McKay--Wormald. -/
theorem mckayWormaldDSwitchingForwardP1_crossWeightedD_eq_allProduct_sub_invalid
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ e ∈ Finset.univ.filter
        (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
        (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
          ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
            ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
      (((∑ v : Fin n,
          (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ)) *
        (∑ w : Fin n,
          ((d - 2 * D.degree w : ℕ) : ℝ) *
            ((d - 2 * D.degree w : ℕ) : ℝ))) /
          ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)) -
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n =>
            ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) := by
  let r : Fin n → ℝ := fun v => (D.degree v : ℝ)
  let a : Fin n → ℝ := fun v => ((d - 2 * D.degree v : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)
  let f : (Fin n × Fin n) → ℝ := fun e =>
    r e.1 * a e.2 * ((a e.1 * a e.2) / s)
  have hfilter :
      (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2), f e) =
        (∑ e : Fin n × Fin n, f e) -
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin n × Fin n =>
              ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)), f e) := by
    have h :=
      Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2) f
    exact (eq_sub_iff_add_eq).2 h
  have hall :
      (∑ e : Fin n × Fin n, f e) =
        ((∑ v : Fin n, r v * a v) * (∑ w : Fin n, a w * a w)) / s := by
    calc
      (∑ e : Fin n × Fin n, f e) =
          ∑ v : Fin n, ∑ w : Fin n, (r v * a v) * (a w * a w) / s := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro w hw
        dsimp [f, r, a, s]
        ring
      _ = ∑ v : Fin n, ((r v * a v) * (∑ w : Fin n, a w * a w)) / s := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_div]
        congr 1
        rw [Finset.mul_sum]
      _ = ((∑ v : Fin n, r v * a v) * (∑ w : Fin n, a w * a w)) / s := by
        rw [← Finset.sum_div]
        congr 1
        rw [Finset.sum_mul]
  calc
    (∑ e ∈ Finset.univ.filter
        (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2),
        (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
          ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
            ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2), f e) := by
            apply Finset.sum_congr rfl
            intro e he
            dsimp [f, r, a, s]
            simp only [Nat.cast_mul]
    _ = (∑ e : Fin n × Fin n, f e) -
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin n × Fin n =>
              ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)), f e) := hfilter
    _ = (((∑ v : Fin n, r v * a v) * (∑ w : Fin n, a w * a w)) / s) -
          (∑ e ∈ Finset.univ.filter
            (fun e : Fin n × Fin n =>
              ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)), f e) := by rw [hall]
    _ = (((∑ v : Fin n,
          (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ)) *
        (∑ w : Fin n,
          ((d - 2 * D.degree w : ℕ) : ℝ) *
            ((d - 2 * D.degree w : ℕ) : ℝ))) /
          ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)) -
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n =>
            ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) := by
      dsimp [r, a, s, f]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      simp only [Nat.cast_mul]

/-- The excluded ordered pairs are exactly the diagonal pairs and the ordered edges of `D`, so
their contribution splits into a diagonal sum and a `D`-edge sum. -/
theorem mckayWormaldDSwitchingForwardP1_crossWeightedD_invalid_eq_diagonal_add_Dedge
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n =>
            ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 = e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) +
      (∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => D.Adj e.1 e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) := by
  let r : Fin n → ℝ := fun v => (D.degree v : ℝ)
  let a : Fin n → ℝ := fun v => ((d - 2 * D.degree v : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)
  let f : (Fin n × Fin n) → ℝ := fun e =>
    r e.1 * a e.2 * ((a e.1 * a e.2) / s)
  let invalid : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun e : Fin n × Fin n =>
      ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2))
  let diagonal : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun e : Fin n × Fin n => e.1 = e.2)
  let adjacent : Finset (Fin n × Fin n) := Finset.univ.filter
    (fun e : Fin n × Fin n => D.Adj e.1 e.2)
  have hinvalid : invalid = diagonal ∪ adjacent := by
    ext e
    dsimp [invalid, diagonal, adjacent]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases he : e.1 = e.2
      · exact Or.inl he
      · right
        by_contra ha
        exact h ⟨he, ha⟩
    · intro h
      rcases h with he | ha
      · intro hq
        exact hq.1 he
      · intro hq
        exact hq.2 ha
  have hdisjoint : Disjoint diagonal adjacent := by
    rw [Finset.disjoint_left]
    intro e he hA
    have heq := (Finset.mem_filter.mp he).2
    have hAdj := (Finset.mem_filter.mp hA).2
    exact D.irrefl (heq ▸ hAdj)
  have hsum :
      (∑ e ∈ invalid, f e) =
        (∑ e ∈ diagonal, f e) + (∑ e ∈ adjacent, f e) := by
    rw [hinvalid, Finset.sum_union hdisjoint]
  calc
    (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n =>
            ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
        (∑ e ∈ invalid, f e) := by
      apply Finset.sum_congr rfl
      intro e he
      dsimp [f, r, a, s]
      simp only [Nat.cast_mul]
    _ = (∑ e ∈ diagonal, f e) + (∑ e ∈ adjacent, f e) := hsum
    _ = (∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 = e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) +
      (∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => D.Adj e.1 e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro e he
        dsimp [f, r, a, s]
        simp only [Nat.cast_mul]
      · apply Finset.sum_congr rfl
        intro e he
        dsimp [f, r, a, s]
        simp only [Nat.cast_mul]

/-- The diagonal part of the excluded contribution as a sum over vertices. -/
theorem mckayWormaldDSwitchingForwardP1_crossWeightedD_diagonal_eq_vertexSum
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 = e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
      ∑ v : Fin n,
        (((D.degree v * (d - 2 * D.degree v) : ℕ) : ℝ) *
          ((((d - 2 * D.degree v : ℕ) : ℝ) *
            ((d - 2 * D.degree v : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ))) := by
  let r : Fin n → ℝ := fun v => (D.degree v : ℝ)
  let a : Fin n → ℝ := fun v => ((d - 2 * D.degree v : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)
  let f : (Fin n × Fin n) → ℝ := fun e =>
    r e.1 * a e.2 * ((a e.1 * a e.2) / s)
  have hdiag :
      (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 = e.2), f e) =
        ∑ v : Fin n, f (v, v) := by
    apply Finset.sum_bij (fun e he => e.1)
    · intro e he
      exact Finset.mem_univ _
    · intro e₁ he₁ e₂ he₂ h
      have he₁diag := (Finset.mem_filter.mp he₁).2
      have he₂diag := (Finset.mem_filter.mp he₂).2
      apply Prod.ext h
      calc
        e₁.2 = e₁.1 := he₁diag.symm
        _ = e₂.1 := h
        _ = e₂.2 := he₂diag
    · intro v hv
      refine ⟨(v, v), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rfl
    · intro e he
      have hediag := (Finset.mem_filter.mp he).2
      apply congrArg f
      apply Prod.ext
      · rfl
      · exact hediag.symm
  calc
    (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 = e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => e.1 = e.2), f e) := by
      apply Finset.sum_congr rfl
      intro e he
      dsimp [f, r, a, s]
      simp only [Nat.cast_mul]
    _ = ∑ v : Fin n, f (v, v) := hdiag
    _ = ∑ v : Fin n,
        (((D.degree v * (d - 2 * D.degree v) : ℕ) : ℝ) *
          ((((d - 2 * D.degree v : ℕ) : ℝ) *
            ((d - 2 * D.degree v : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro v hv
      dsimp [f, r, a, s]
      simp only [Nat.cast_mul]

/-- The `D`-edge part of the excluded contribution as a sum over vertices `v` and their
`D`-neighbours `w`. -/
theorem mckayWormaldDSwitchingForwardP1_crossWeightedD_Dedge_eq_neighborSum
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => D.Adj e.1 e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
      ∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
        (((D.degree v * (d - 2 * D.degree w) : ℕ) : ℝ) *
          ((((d - 2 * D.degree v : ℕ) : ℝ) *
            ((d - 2 * D.degree w : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ))) := by
  let r : Fin n → ℝ := fun v => (D.degree v : ℝ)
  let a : Fin n → ℝ := fun v => ((d - 2 * D.degree v : ℕ) : ℝ)
  let s : ℝ := ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)
  let f : (Fin n × Fin n) → ℝ := fun e =>
    r e.1 * a e.2 * ((a e.1 * a e.2) / s)
  have hedge :
      (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => D.Adj e.1 e.2), f e) =
        ∑ v : Fin n, ∑ w ∈ D.neighborFinset v, f (v, w) := by
    calc
      (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => D.Adj e.1 e.2), f e) =
          ∑ e : Fin n × Fin n, if D.Adj e.1 e.2 then f e else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ v : Fin n, ∑ w : Fin n,
            if D.Adj v w then f (v, w) else 0 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
      _ = ∑ v : Fin n, ∑ w ∈ D.neighborFinset v, f (v, w) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_filter]
        rw [SimpleGraph.neighborFinset_eq_filter]
  calc
    (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => D.Adj e.1 e.2),
          (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
            ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
              ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)))) =
        (∑ e ∈ Finset.univ.filter
          (fun e : Fin n × Fin n => D.Adj e.1 e.2), f e) := by
      apply Finset.sum_congr rfl
      intro e he
      dsimp [f, r, a, s]
      simp only [Nat.cast_mul]

    _ = ∑ v : Fin n, ∑ w ∈ D.neighborFinset v, f (v, w) := hedge
    _ = ∑ v : Fin n, ∑ w ∈ D.neighborFinset v,
        (((D.degree v * (d - 2 * D.degree w) : ℕ) : ℝ) *
          ((((d - 2 * D.degree v : ℕ) : ℝ) *
            ((d - 2 * D.degree w : ℕ) : ℝ)) /
            ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ))) := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw
      dsimp [f, r, a, s]
      simp only [Nat.cast_mul]

/-- The class-level cross-degree sum, with each fixed-`D` term written as the unrestricted
product minus the excluded diagonal and `D`-edge pairs. -/
theorem mckayWormaldDSwitchingForwardP1_crossWeightedClassSum_eq_classWeighted_allProduct_sub_invalid
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldDSwitchingForwardP1_crossWeightedClassSum i =
      ∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ((((∑ v : Fin n,
              (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ)) *
            (∑ w : Fin n,
              ((d - 2 * D.degree w : ℕ) : ℝ) *
                ((d - 2 * D.degree w : ℕ) : ℝ))) /
              ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ)) -
            (∑ e ∈ Finset.univ.filter
              (fun e : Fin n × Fin n =>
                ¬ (e.1 ≠ e.2 ∧ ¬ D.Adj e.1 e.2)),
              (((D.degree e.1 * (d - 2 * D.degree e.2) : ℕ) : ℝ) *
                ((((d - 2 * D.degree e.1 : ℕ) : ℝ) *
                  ((d - 2 * D.degree e.2 : ℕ) : ℝ)) /
                  ((n * d - 4 * D.edgeFinset.card : ℕ) : ℝ))))) := by
  unfold mckayWormaldDSwitchingForwardP1_crossWeightedClassSum
  apply Finset.sum_congr rfl
  intro D hD
  rw [mckayWormaldDSwitchingForwardP1_crossWeightedD_eq_allProduct_sub_invalid]

/-- If `2 deg_D(v) ≤ d` for every `v`, the first factor of the unrestricted product is the signed
profile `(d - 2) · 2|E(D)| - 2 ∑_v deg_D(v) (deg_D(v) - 1)` of the paper's `P₁` calculation. -/
theorem mckayWormaldDSwitchingForwardP1_allProduct_firstFactor_eq_signedProfile
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (hcap : ∀ v : Fin n, 2 * D.degree v ≤ d) :
    ∑ v : Fin n,
        (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ) =
      ((d : ℝ) - 2) * (2 * (D.edgeFinset.card : ℝ)) -
        2 * ∑ v : Fin n,
          ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
  have hpoint (v : Fin n) :
      (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ) =
        ((d : ℝ) - 2) * (D.degree v : ℝ) -
          2 * ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
    have hcapv := hcap v
    have hfacR :
        ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) =
          (D.degree v : ℝ) * ((D.degree v : ℝ) - 1) := by
      by_cases hv : D.degree v = 0
      · simp [hv]
      · have hvpos : 1 ≤ D.degree v := Nat.one_le_iff_ne_zero.mpr hv
        simp only [Nat.cast_mul]
        rw [Nat.cast_sub hvpos]
        norm_num
    have hresR :
        ((d - 2 * D.degree v : ℕ) : ℝ) =
          (d : ℝ) - 2 * (D.degree v : ℝ) := by
      rw [Nat.cast_sub hcapv]
      norm_num
    rw [hresR, hfacR]
    ring
  calc
    ∑ v : Fin n,
        (D.degree v : ℝ) * ((d - 2 * D.degree v : ℕ) : ℝ) =
      ∑ v : Fin n,
        (((d : ℝ) - 2) * (D.degree v : ℝ) -
          2 * ((D.degree v * (D.degree v - 1) : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hpoint v
    _ = ((d : ℝ) - 2) * (∑ v : Fin n, (D.degree v : ℝ)) -
          2 * ∑ v : Fin n,
            ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
      rw [Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ((d : ℝ) - 2) * (2 * (D.edgeFinset.card : ℝ)) -
          2 * ∑ v : Fin n,
            ((D.degree v * (D.degree v - 1) : ℕ) : ℝ) := by
      congr 2
      exact_mod_cast D.sum_degrees_eq_twice_card_edges

end
end
end Games.FeigeKilian
