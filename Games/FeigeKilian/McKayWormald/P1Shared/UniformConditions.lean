import Games.FeigeKilian.McKayWormald.P1Shared.Lemma34Insertion
import Games.FeigeKilian.McKayWormald.P1Shared.BranchSymmetry
import Games.FeigeKilian.McKayWormald.ReverseY3.FixedDAggregate
import Games.FeigeKilian.McKayWormald.Lemma35.WAggregate

/-!
# McKay--Wormald: uniform side conditions for the shared `P₁` cell

The finite three-support form of Lemma 3.4 has four side conditions on each edge triple.  This
file shows that they hold for every valid cell triple once `10240 (N + d + 2) ≤ n` and
`|E(D)| ≤ N`, and hence, for `4 ≤ d = o(√n)`, eventually for every `D` with at most `N₂` edges.
It then completes the fixed-`D` aggregate of the shared intersections (the factor `2 (nd - 4m)`
per intersection) and states the resulting fixed-`D` relative error, first for one `n` and then
eventually in `n`, uniformly over the classes and graphs `D` in range.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The collision scale of `D` together with the three edges of the triple `e`, for the constant
degree sequence `d`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) : ℕ :=
  mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport
      (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
    (fun _ : Fin n => d)

/-- The number of edges of the graph of the triple `e`. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard
    {n : ℕ}
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) : ℕ :=
  (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card

/-- For a triple of three non-loop pairs, none an edge of `D`, the three-support carrier and the
prescribed-graph carrier of the triple's graph have the same cardinality. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_cleanResidual_card_eq_prescribed
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
    (hne₁ : e.1.1.1 ≠ e.1.1.2)
    (hne₂ : e.1.2.1 ≠ e.1.2.2)
    (hne₃ : e.2.1 ≠ e.2.2)
    (hnotD₁ : ¬D.Adj e.1.1.1 e.1.1.2)
    (hnotD₂ : ¬D.Adj e.1.2.1 e.1.2.2)
    (hnotD₃ : ¬D.Adj e.2.1 e.2.2) :
    Fintype.card
        (mckayWormaldCleanResidualGraphWithThreeSupportEdges
          (d := d) D e.1.1 e.1.2 e.2) =
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e)) := by
  have hcard :=
    mckayWormaldCleanResidualGraph_withThreeSupportEdges_card_eq_prescribedGraph_card
      (d := d) D e.1.1 e.1.2 e.2 hne₁ hne₂ hne₃ hnotD₁ hnotD₂ hnotD₃
  change
    Fintype.card
        (mckayWormaldCleanResidualGraphWithThreeSupportEdges
          (d := d) D e.1.1 e.1.2 e.2) =
      Fintype.card
        (mckayWormaldCleanResidualGraphWithPrescribedGraph
          (d := d) D
            (SimpleGraph.edge e.1.1.1 e.1.1.2 ⊔
              (SimpleGraph.edge e.1.2.1 e.1.2.2 ⊔
                SimpleGraph.edge e.2.1 e.2.2)) )
  rw [show
      SimpleGraph.edge e.1.1.1 e.1.1.2 ⊔
          (SimpleGraph.edge e.1.2.1 e.1.2.2 ⊔
            SimpleGraph.edge e.2.1 e.2.2) =
        SimpleGraph.edge e.1.1.1 e.1.1.2 ⊔
          SimpleGraph.edge e.1.2.1 e.1.2.2 ⊔
            SimpleGraph.edge e.2.1 e.2.2 by
    exact (sup_assoc
      (SimpleGraph.edge e.1.1.1 e.1.1.2)
      (SimpleGraph.edge e.1.2.1 e.1.2.2)
      (SimpleGraph.edge e.2.1 e.2.2)).symm]
  exact hcard

/-- Arithmetic step: `2 (2a + γ + g) ≤ M`, `2 ≤ γ` and `δ ≤ γ + 1` imply `2a + g + δ < M`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_sourceEndpoint_lt_of_mass
    {M a gamma g delta : ℕ}
    (hmass : 2 * (2 * a + gamma + g) ≤ M)
    (hgamma : 2 ≤ gamma)
    (hdelta : delta ≤ gamma + 1) :
    2 * a + g + delta < M := by
  omega

/-- The previous inequality, stated with the multigraph edge counts and the close-switching
parameter `δ'` used in Lemma 3.4. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_sourceEndpoint_multigraph_lt_of_mass
    {n d M gamma : ℕ} (D G : SimpleGraph (Fin n))
    (hmass : 2 * (2 * D.edgeFinset.card + gamma + G.edgeFinset.card) ≤ M)
    (hgamma : 2 ≤ gamma)
    (hdelta :
      mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) ≤ gamma + 1) :
    mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSimpleGraphMultigraph G) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) < M := by
  have h := mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_sourceEndpoint_lt_of_mass
    hmass hgamma hdelta
  rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
    mckayWormaldSimpleGraphMultigraph_edgeCount_eq]
  exact h

/-- Side conditions of Lemma 3.4 that do not depend on the triple: for `4 ≤ d`, `0 < n` and
`2 ∣ nd`, the edge count `nd/2` is positive, there are `2 (nd/2)` ports, and the maximum degree
is `d ≥ 1`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_global_sideConditions_of_pos
    {n d : ℕ}
    (hd : 4 ≤ d)
    (hn : 0 < n)
    (hpar : 2 ∣ n * d) :
    0 < (∑ _v : Fin n, d) / 2 ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2) ∧
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d ∧
      1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hndpos : 0 < n * d := Nat.mul_pos hn (by omega)
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    rw [hsum]
    exact Nat.div_pos (by omega) (by norm_num)
  have hportCard :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        ∑ _v : Fin n, d := by
    simp [mckayWormaldPort, Fintype.card_sigma]
  have hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2) := by
    rw [hportCard, hsum]
    obtain ⟨k, hk⟩ := hpar
    omega
  have hdegreeMax :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · exact Finset.sup_le (fun v hv => le_rfl)
    · have h := Finset.le_sup (s := (Finset.univ : Finset (Fin n)))
          (f := fun _ : Fin n => d)
          (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      exact h
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d) := by
    rw [hdegreeMax]
    omega
  exact ⟨hM, hport, hdegreeMax, hg⟩

/-- If `10240 (N + d + 2) ≤ n` and `|E(D)| ≤ N`, every valid cell triple satisfies the four
triple-dependent side conditions of Lemma 3.4: the graph class is nonempty, the mass and product
conditions hold, and `C |E(e)| / (nd/2) ≤ 1/32`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTriple_sideConditions_of_scale
    {n d N : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hD : D.edgeFinset.card ≤ N)
    (he :
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e) :
    0 < Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (mckayWormaldDoubleProfileMultigraph D)
          (fun _ : Fin n => d)) ∧
      2 * (2 * D.edgeFinset.card +
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
          (d := d) D e +
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard e) ≤
        (∑ _v : Fin n, d) / 2 ∧
      2 * mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
          (d := d) D e *
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard e ≤
        (∑ _v : Fin n, d) / 2 ∧
      ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
          (d := d) D e : ℝ) *
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard e : ℝ)) /
        (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
  have hn : 0 < n := by omega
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
  have hcollisionD :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D)
          (fun _ : Fin n => d) ≤
        d * N + d ^ 2 + 3 * d + 1 := by
    unfold mckayWormaldLoopUpperCollisionScale
    rw [hdegreeMax]
    nlinarith
  have hscaleD :
      10240 * (d * (N + d + 2)) ≤ n * d := by
    have h := Nat.mul_le_mul_right d hscale
    nlinarith
  have hNleQ : N ≤ N + d + 2 := by omega
  have hQle : N + d + 2 ≤ d * (N + d + 2) := by
    have h := Nat.mul_le_mul_right (N + d + 2) (by omega : 1 ≤ d)
    simpa [Nat.mul_comm] using h
  have hNQ : N ≤ d * (N + d + 2) := le_trans hNleQ hQle
  have h3Q : 3 ≤ d * (N + d + 2) := by
    have h3 : 3 ≤ N + d + 2 := by omega
    exact le_trans h3 hQle
  let G := mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e
  let Gamma := mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
    (fun _ : Fin n => d)
  let g := G.edgeFinset.card
  have hGcard : g ≤ 3 := by
    simpa [g, G] using
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_edgeFinset_card_le_three e)
  have hGammaStep : Gamma ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D)
        (fun _ : Fin n => d) + 3 * d := by
    simpa [Gamma, G, hdegreeMax] using
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_collisionScale_le_add_three
        D e (fun _ : Fin n => d))
  have hGamma : Gamma ≤ 4 * d * (N + d + 2) := by
    nlinarith [hcollisionD, hGammaStep, hD, hd]
  have hGammaTwo : 2 ≤ Gamma := by
    dsimp [Gamma]
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hmassBound : 4 * (2 * D.edgeFinset.card + Gamma + g) ≤ n * d := by
    have hA : 4 * (2 * D.edgeFinset.card + Gamma + g) ≤
        4 * (2 * N + 4 * d * (N + d + 2) + 3) := by
      nlinarith [hD, hGamma, hGcard]
    have hB0 : 2 * N + 4 * d * (N + d + 2) + 3 ≤
        7 * (d * (N + d + 2)) := by
      nlinarith
    have hB : 28 * (d * (N + d + 2)) ≤ n * d := by
      nlinarith
    nlinarith
  have hmass' :
      2 * (2 * D.edgeFinset.card + Gamma + g) ≤ n * d / 2 := by
    let A := 2 * D.edgeFinset.card + Gamma + g
    have hA : 4 * A ≤ n * d := by
      simpa [A] using hmassBound
    obtain ⟨k, hk⟩ := hpar
    have hA' : 4 * A ≤ 2 * k := by
      simpa [hk] using hA
    have hA'' : 2 * A ≤ k := by omega
    have hkdiv : n * d / 2 = k := by omega
    simpa [A, hkdiv] using hA''
  have hmass :
      2 * (2 * D.edgeFinset.card + Gamma + g) ≤
        (∑ _v : Fin n, d) / 2 := by
    simpa [hsum] using hmass'
  have hGammaG : Gamma * g ≤ (4 * d * (N + d + 2)) * 3 :=
    Nat.mul_le_mul hGamma hGcard
  have hprod64 : 64 * Gamma * g ≤ n * d := by
    have hA : 64 * Gamma * g ≤
        64 * ((4 * d * (N + d + 2)) * 3) := by
      have h := Nat.mul_le_mul_left 64 hGammaG
      simpa [Nat.mul_assoc] using h
    have hB : 64 * ((4 * d * (N + d + 2)) * 3) ≤
        10240 * (d * (N + d + 2)) := by
      have h := Nat.mul_le_mul_right (d * (N + d + 2))
        (by norm_num : (64 * 4 * 3 : ℕ) ≤ 10240)
      calc
        64 * ((4 * d * (N + d + 2)) * 3) =
            (64 * 4 * 3) * (d * (N + d + 2)) := by ring
        _ ≤ 10240 * (d * (N + d + 2)) := by simpa using h
    exact le_trans hA (le_trans hB hscaleD)
  have hprod' : 2 * Gamma * g ≤ n * d / 2 := by
    let P := Gamma * g
    have hPscale : 4 * P ≤ 64 * Gamma * g := by
      have h := Nat.mul_le_mul_right P (by norm_num : 4 ≤ 64)
      simpa [P, Nat.mul_assoc] using h
    have hP : 4 * P ≤ n * d := le_trans hPscale hprod64
    obtain ⟨k, hk⟩ := hpar
    have hP' : 4 * P ≤ 2 * k := by
      simpa [hk] using hP
    have hP'' : 2 * P ≤ k := by omega
    have hkdiv : n * d / 2 = k := by omega
    simpa [P, hkdiv, Nat.mul_assoc] using hP''
  have hprod : 2 * Gamma * g ≤ (∑ _v : Fin n, d) / 2 := by
    simpa [hsum] using hprod'
  have hsmall' :
      ((Gamma : ℝ) * (g : ℝ)) /
          (((n * d / 2 : ℕ) : ℝ)) ≤ 1 / 32 := by
    have hden : (((n * d / 2 : ℕ) : ℝ)) = (n * d : ℝ) / 2 := by
      obtain ⟨k, hk⟩ := hpar
      have hdiv : n * d / 2 = k := by omega
      rw [hdiv, ← Nat.cast_mul, hk]
      norm_num
    rw [hden]
    have hdenpos : (0 : ℝ) < (n * d : ℝ) / 2 := by positivity
    apply (div_le_iff₀ hdenpos).2
    have hprodR : (64 : ℝ) * (Gamma : ℝ) * (g : ℝ) ≤
        (n * d : ℝ) := by
      exact_mod_cast hprod64
    have hmul := mul_le_mul_of_nonneg_left hprodR
      (by norm_num : (0 : ℝ) ≤ 1 / 64)
    calc
      (Gamma : ℝ) * (g : ℝ) =
          (1 / 64 : ℝ) * ((64 : ℝ) * (Gamma : ℝ) * (g : ℝ)) := by ring
      _ ≤ (1 / 64 : ℝ) * (n * d : ℝ) := hmul
      _ = (1 / 32 : ℝ) * ((n * d : ℝ) / 2) := by ring
  have hsmall :
      ((Gamma : ℝ) * (g : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
    rw [hsum]
    exact hsmall'
  rcases he.1 with ⟨_, _, _, hnotD₁, hnotD₂, hnotD₃⟩
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp he.2
  have hne₁ : e.1.1.1 ≠ e.1.1.2 := by
    intro h
    have hz := z.2.1
    simp [h] at hz
  have hne₂ : e.1.2.1 ≠ e.1.2.2 := by
    intro h
    have hz := z.2.2.1
    simp [h] at hz
  have hne₃ : e.2.1 ≠ e.2.2 := by
    intro h
    have hz := z.2.2.2
    simp [h] at hz
  have hDG : Disjoint D G := by
    dsimp [G, mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
    exact disjoint_sup_right.mpr ⟨
      (SimpleGraph.disjoint_edge D).2 hnotD₁,
      disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge D).2 hnotD₂,
        (SimpleGraph.disjoint_edge D).2 hnotD₃⟩⟩
  have hthree' :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_cleanResidual_card_eq_prescribed
      (d := d) D e hne₁ hne₂ hne₃ hnotD₁ hnotD₂ hnotD₃
  have hclean :
      0 < Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph (d := d) D G) := by
    rw [← hthree']
    exact he.2
  let Delta := mckayWormaldCloseSwitchingDeltaPrime
    (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
    (fun _ : Fin n => d)
  have hdelta : Delta ≤ Gamma + 1 := by
    change mckayWormaldCloseSwitchingDeltaPrime
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
        (fun _ : Fin n => d) ≤ Gamma + 1
    exact
      mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G)) (fun _ : Fin n => d)
  have hmassGraph :
      2 * (2 * D.edgeFinset.card + Gamma + G.edgeFinset.card) ≤
        (∑ _v : Fin n, d) / 2 := by
    change 2 * (2 * D.edgeFinset.card + Gamma + g) ≤
      (∑ _v : Fin n, d) / 2
    exact hmass
  have hdeltaGraph :
      mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
          (fun _ : Fin n => d) ≤ Gamma + 1 := by
    change Delta ≤ Gamma + 1
    exact hdelta
  have hendpoint :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_sourceEndpoint_multigraph_lt_of_mass
      (d := d) D G hmassGraph hGammaTwo hdeltaGraph
  have hsource :
      0 < Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G))
            (mckayWormaldDoubleProfileMultigraph D)
            (fun _ : Fin n => d)) := by
    exact mckayWormaldFixedD_sourceGraphClass_card_pos_of_prescribed_carrier
      (mckayWormaldFixedDClassIndex (d := d) D) D G
      (mckayWormaldFixedDClassIndex_loopCount (d := d) D)
      (mckayWormaldFixedDClassIndex_doubleLinkCount (d := d) D)
      (mckayWormaldFixedDClassIndex_tripleLinkCount (d := d) D)
      hDG hport hg hendpoint hclean
  refine ⟨hsource, ?_, ?_, ?_⟩
  · change 2 * (2 * D.edgeFinset.card + Gamma + g) ≤
      (∑ _v : Fin n, d) / 2
    exact hmass
  · change 2 * Gamma * g ≤ (∑ _v : Fin n, d) / 2
    exact hprod
  · change ((Gamma : ℝ) * (g : ℝ)) /
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32
    exact hsmall

/-- For `4 ≤ d = o(√n)` and `2 ∣ nd`, eventually every valid cell triple of every `D` with at
most `N₂` edges satisfies the four side conditions of Lemma 3.4. -/
theorem mckayWormaldSelectors_eventually_P1CellTriple_sideConditions
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ D : SimpleGraph (Fin n),
        D.edgeFinset.card ≤ mckayWormaldN2 n (d n) →
        ∀ e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n),
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
              (d := d n) D e →
            0 < Fintype.card
                (mckayWormaldGraphClass
                  (mckayWormaldLoopedSimpleGraphSupport
                    (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (mckayWormaldDoubleProfileMultigraph D)
                  (fun _ : Fin n => d n)) ∧
              2 * (2 * D.edgeFinset.card +
                mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
                  (d := d n) D e +
                mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard e) ≤
                (∑ _v : Fin n, d n) / 2 ∧
              2 * mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
                  (d := d n) D e *
                mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard e ≤
                (∑ _v : Fin n, d n) / 2 ∧
              ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale
                  (d := d n) D e : ℝ) *
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard e : ℝ)) /
                (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
  have hscale :=
    mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hscale, hd, hpar] with n hscale hdn hparn
  intro D hD e he
  exact
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTriple_sideConditions_of_scale
      (d := d n) (N := mckayWormaldN2 n (d n)) D e hdn hparn hscale hD he

/-- For a loop-free, triple-free class with `|E(D)|` double links and a clean residual graph of
`D`, if the average number of cell quadruples over clean residual graphs is `T`, then the
`p₁p₂ ∩ p₅p₆` aggregate divided by `|fibre(i, D)|` is `2 (nd - 4m) T`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDSharedPairCarrier_normalized_eq_of_cellCarrier_conditionalAverage
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D))
    {T : ℝ}
    (hT :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) = T) :
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
      2 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) * T := by
  have hcompletion :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate_mul_colorFactor_eq_cellCarrierSum
      i D hiell hidouble hit
  have hcompletionR := congrArg (fun x : ℕ => (x : ℝ)) hcompletion
  push_cast at hcompletionR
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
  have hfactorialR :
      (0 : ℝ) < (((Nat.factorial d) : ℝ) ^ n) := by
    positivity
  have hfactorR' :
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          ((2 : ℝ) ^ D.edgeFinset.card) =
        (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) *
          ((Nat.factorial d : ℝ) ^ n) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hfactorR
  push_cast at hT ⊢
  have hnormalized {A X C Y F K B T : ℝ}
      (hX : 0 < X) (hC : 0 < C) (hY : 0 < Y) (hF : 0 < F)
      (hcomp : A * C = K * F * B)
      (hfactor : X * C = Y * F)
      (havg : B / Y = T) :
      A / X = K * T := by
    calc
      A / X = (A * C) / (X * C) := by
        apply (div_eq_div_iff (ne_of_gt hX)
          (mul_ne_zero (ne_of_gt hX) (ne_of_gt hC))).2
        ring
      _ = (K * F * B) / (Y * F) := by rw [hcomp, hfactor]
      _ = K * (B / Y) := by
        field_simp [ne_of_gt hF, ne_of_gt hY]
      _ = K * T := by rw [havg]
  refine hnormalized
    (A := ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
        i D S.1 : ℝ))
    (X := Fintype.card (mckayWormaldDoubleLinkFiber i D))
    (C := (2 : ℝ) ^ D.edgeFinset.card)
    (Y := Fintype.card (mckayWormaldCleanResidualGraph (d := d) D))
    (F := (Nat.factorial d : ℝ) ^ n)
    (K := 2 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)))
    (B := ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      (Fintype.card
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1) : ℝ))
    (T := T) hfiberR (by positivity) hcleanR hfactorialR hcompletionR hfactorR' hT

/-- Under the same hypotheses, the sum of the two shared aggregates divided by `|fibre(i, D)|` is
`4 (nd - 4m) T`. -/
theorem mckayWormaldDSwitchingForwardP1_symmetricFixedDSharedPairCarrier_normalized_eq_of_cellCarrier_conditionalAverage
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D))
    {T : ℝ}
    (hT :
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) = T) :
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 +
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
      4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) * T := by
  have hleft :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDSharedPairCarrier_normalized_eq_of_cellCarrier_conditionalAverage
      i D hiell hidouble hit hclean hT
  have hrightSum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 := by
    apply Finset.sum_congr rfl
    intro S hS
    exact mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate_eq_p1p2_p5p6
      i D S.1
  have hsum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 +
          mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1) : ℕ) =
        2 * ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 := by
    rw [Finset.sum_add_distrib, hrightSum]
    omega
  calc
    ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 +
          mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
        ((2 * ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
      rw [hsum]
    _ = 2 *
        (((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) := by
      push_cast
      ring
    _ = 4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) * T := by
      rw [hleft]
      ring

/-- Fixed-`D` relative error for `p₁p₂ ∩ p₅p₆`: under the side conditions of Lemma 3.4 for every
valid triple, the `p₁p₂ ∩ p₅p₆` aggregate divided by `|fibre(i, D)|` equals `2 (nd - 4m)` times the
main-term sum `∑ₑ Mₑ` times `1 + R`, where `R = 0` if the sum vanishes and
`|R| ∑ₑ Mₑ ≤ ∑ₑ Mₑ · 40 Cₑ |E(e)| / (nd/2)`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDSharedPairCarrier_conditionalAverage_exists_localErrorMass
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hclean : 0 < Fintype.card
      (mckayWormaldCleanResidualGraph (d := d) D))
    (hM : 0 < (∑ _v : Fin n, d) / 2)
    (hport :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) =
        2 * ((∑ _v : Fin n, d) / 2))
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hsource :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e →
          0 < Fintype.card
            (mckayWormaldGraphClass
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (mckayWormaldDoubleProfileMultigraph D)
              (fun _ : Fin n => d)))
    (hmass :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e →
          2 * (2 * D.edgeFinset.card +
            mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (fun _ : Fin n => d) +
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card) ≤
            (∑ _v : Fin n, d) / 2)
    (hproduct :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e →
          2 * mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (fun _ : Fin n => d) *
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card ≤
            (∑ _v : Fin n, d) / 2)
    (hsmall :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e →
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d) : ℝ) *
            ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
            (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) ≤ 1 / 32) :
    ∃ R : ℝ,
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
        2 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
          ((∑ e ∈ Finset.univ.filter
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
            mckayWormaldGraphClassRatioMainTerm
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSimpleGraphMultigraph
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (fun _ : Fin n => d)) * (1 + R)) ∧
      ((∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d)) = 0 → R = 0) ∧
      |R| * (∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d)) ≤
        ∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d) *
            (40 * ((mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (fun _ : Fin n => d) : ℝ) *
              ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
              (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ)) := by
  obtain ⟨R, hR, hzero, hbound⟩ :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier_conditionalAverage_exists_localErrorMass
      D hM hport hg hsource hmass hproduct hsmall
  refine ⟨R, ?_, hzero, hbound⟩
  exact
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDSharedPairCarrier_normalized_eq_of_cellCarrier_conditionalAverage
      i D hiell hidouble hit hclean (T :=
        (∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d)) * (1 + R)) hR

/-- For `4 ≤ d = o(√n)` and `2 ∣ nd`, eventually the fixed-`D` relative error for `p₁p₂ ∩ p₅p₆`
holds for every loop-free, triple-free class with `m ≤ N₂` double links and every `D` with `m`
edges and a clean residual graph. -/
theorem mckayWormaldSelectors_eventually_P1_fixedDSharedPairCarrier_conditionalAverage_exists_localErrorMass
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
              mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
                i D S.1 : ℕ) : ℝ) /
                (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
              2 * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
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
            |R| * (∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d n) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d n)) ≤
              ∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d n) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d n) *
                  (40 * ((mckayWormaldLoopUpperCollisionScale
                    (mckayWormaldLoopedSimpleGraphSupport
                      (D ⊔
                        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                    (fun _ : Fin n => d n) : ℝ) *
                    ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
                    (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ)) := by
  have hside :=
    mckayWormaldSelectors_eventually_P1CellTriple_sideConditions
      d hd hpar hdegree
  filter_upwards [hside, hd, hpar, Filter.eventually_gt_atTop (0 : ℕ)] with
      n hside hdn hparn hn
  intro i hi hiell hit D hidouble hclean
  have hD : D.edgeFinset.card ≤ mckayWormaldN2 n (d n) := by
    omega
  obtain ⟨hM, hport, _, hg⟩ :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_global_sideConditions_of_pos
      hdn hn hparn
  have hsource :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d n) D e →
          0 < Fintype.card
            (mckayWormaldGraphClass
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (mckayWormaldDoubleProfileMultigraph D)
              (fun _ : Fin n => d n)) := by
    intro e he
    exact (hside D hD e he).1
  have hmass :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d n) D e →
          2 * (2 * D.edgeFinset.card +
            mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (fun _ : Fin n => d n) +
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card) ≤
            (∑ _v : Fin n, d n) / 2 := by
    intro e he
    simpa [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale,
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard] using
      (hside D hD e he).2.1
  have hproduct :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d n) D e →
          2 * mckayWormaldLoopUpperCollisionScale
              (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
              (fun _ : Fin n => d n) *
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card ≤
            (∑ _v : Fin n, d n) / 2 := by
    intro e he
    simpa [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale,
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard] using
      (hside D hD e he).2.2.1
  have hsmall :
      ∀ e,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d n) D e →
          ((mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d n) : ℝ) *
            ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
            (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ) ≤ 1 / 32 := by
    intro e he
    simpa [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleCollisionScale,
      mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleEdgeCard] using
      (hside D hD e he).2.2.2
  exact
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDSharedPairCarrier_conditionalAverage_exists_localErrorMass
      (d := d n) i D hiell hidouble hit hclean hM hport hg hsource hmass hproduct hsmall

/-- The same eventual statement for the sum of the two shared intersections, with the factor
`4 (nd - 4m)` in place of `2 (nd - 4m)`. -/
theorem mckayWormaldSelectors_eventually_P1_symmetricFixedDSharedPairCarrier_conditionalAverage_exists_localErrorMass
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
            |R| * (∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d n) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d n)) ≤
              ∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d n) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d n) *
                  (40 * ((mckayWormaldLoopUpperCollisionScale
                    (mckayWormaldLoopedSimpleGraphSupport
                      (D ⊔
                        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                    (fun _ : Fin n => d n) : ℝ) *
                    ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
                    (((∑ _v : Fin n, d n) / 2 : ℕ) : ℝ)) := by
  have hleft :=
    mckayWormaldSelectors_eventually_P1_fixedDSharedPairCarrier_conditionalAverage_exists_localErrorMass
      d hd hpar hdegree
  filter_upwards [hleft] with n hleft
  intro i hi hiell hit D hidouble hclean
  obtain ⟨R, hR, hzero, hbound⟩ := hleft i hi hiell hit D hidouble hclean
  have hrightSum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
        mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1) =
      ∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
          i D S.1 := by
    apply Finset.sum_congr rfl
    intro S hS
    exact mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate_eq_p1p2_p5p6
      i D S.1
  have hsum :
      (∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 +
          mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1) : ℕ) =
        2 * ∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 := by
    rw [Finset.sum_add_distrib, hrightSum]
    omega
  refine ⟨R, ?_, hzero, hbound⟩
  calc
    ((∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 +
          mckayWormaldDSwitchingForwardP1_p2p4_p6p8_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1) : ℕ) : ℝ) /
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) =
        ((2 * ∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
      rw [hsum]
    _ = 2 *
        (((∑ S : mckayWormaldCleanResidualGraph (d := d n) D,
          mckayWormaldDSwitchingForwardP1_p1p2_p5p6_fixedDResidualFiberSharedPairCarrierAggregate
            i D S.1 : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) := by
      push_cast
      ring
    _ = 4 * (((n * d n - 4 * i.2.1.1 : ℕ) : ℝ)) *
        ((∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d n) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d n)) * (1 + R)) := by
      rw [hR]
      ring

end

end
end Games.FeigeKilian
