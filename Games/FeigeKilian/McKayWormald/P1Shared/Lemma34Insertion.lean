import Games.FeigeKilian.McKayWormald.P1Shared.ShapeEmbedding
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph
import Games.FeigeKilian.McKayWormald.Lemma34.ProbabilityScale
import Games.FeigeKilian.McKayWormald.Lemma34.WeightedAggregate

/-!
# McKay--Wormald: Lemma 3.4 applied to the shared `P₁` cell

The shape-preserving cell incidence of `P1Shared.ShapeEmbedding` is combined here with the finite
prescribed-graph form of Lemma 3.4 of McKay--Wormald.  The result expresses the average number of
`p₁p₂ ∩ p₅p₆` cell quadruples over the clean residual graphs of `D` as the sum, over valid edge
triples, of the Lemma 3.4 main term, times `1 + R` with an explicit bound on `|R|`.  Each edge
triple keeps its own collision scale inside that bound; no maximum is taken over triples.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The simple graph formed by the three pairs of an ordered edge triple. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph
    {n : ℕ}
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.edge e.1.1.1 e.1.1.2 ⊔
    (SimpleGraph.edge e.1.2.1 e.1.2.2 ⊔ SimpleGraph.edge e.2.1 e.2.2)

/-- An edge triple is valid if it has the shared-cell shape and at least one clean residual graph
of `D` contains its three pairs. -/
def mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
    {n d : ℕ}
    (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) : Prop :=
  mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e ∧
    0 < Fintype.card
      (mckayWormaldCleanResidualGraphWithThreeSupportEdges
        (d := d) D e.1.1 e.1.2 e.2)

/-- The graph of an edge triple has at most three edges. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_edgeFinset_card_le_three
    {n : ℕ}
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)) :
    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card ≤ 3 := by
  have edge_card_le_one (a b : Fin n) :
      (SimpleGraph.edge a b).edgeFinset.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_cases h : a = b
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      rw [SimpleGraph.edgeSet_edge] at hx'
      have hdiag : (s(a, b) : Sym2 (Fin n)).IsDiag := by
        rw [h]
        apply Sym2.mem_diagSet.mp
        simp
      exact False.elim (hx'.2 (hx'.1 ▸ hdiag))
    · have hx' := SimpleGraph.mem_edgeFinset.mp hx
      have hy' := SimpleGraph.mem_edgeFinset.mp hy
      rw [SimpleGraph.edgeSet_edge_of_ne h] at hx' hy'
      simpa using hx'.trans hy'.symm
  rw [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
  simp only [SimpleGraph.edgeFinset_sup]
  calc
    ((SimpleGraph.edge e.1.1.1 e.1.1.2).edgeFinset ∪
        ((SimpleGraph.edge e.1.2.1 e.1.2.2).edgeFinset ∪
          (SimpleGraph.edge e.2.1 e.2.2).edgeFinset)).card ≤
        (SimpleGraph.edge e.1.1.1 e.1.1.2).edgeFinset.card +
          ((SimpleGraph.edge e.1.2.1 e.1.2.2).edgeFinset ∪
            (SimpleGraph.edge e.2.1 e.2.2).edgeFinset).card :=
      Finset.card_union_le _ _
    _ ≤ (SimpleGraph.edge e.1.1.1 e.1.1.2).edgeFinset.card +
          ((SimpleGraph.edge e.1.2.1 e.1.2.2).edgeFinset.card +
            (SimpleGraph.edge e.2.1 e.2.2).edgeFinset.card) := by
      exact Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 3 := by
      have h1 := edge_card_le_one e.1.1.1 e.1.1.2
      have h2 := edge_card_le_one e.1.2.1 e.1.2.2
      have h3 := edge_card_le_one e.2.1 e.2.2
      omega

/-- Adding the three edges of a triple to `D` raises the collision scale by at most three times the
maximum degree. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_collisionScale_le_add_three
    {n : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
    (k : Fin n → ℕ) :
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport
          (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e)) k ≤
      mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport D) k +
        3 * mckayWormaldDegreeMaximum k := by
  let G₁ := SimpleGraph.edge e.1.1.1 e.1.1.2
  let G₂ := SimpleGraph.edge e.1.2.1 e.1.2.2
  let G₃ := SimpleGraph.edge e.2.1 e.2.2
  let g := mckayWormaldDegreeMaximum k
  have h₁ := mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
    D e.1.1.1 e.1.1.2 k
  have h₂ := mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
    (D ⊔ G₁) e.1.2.1 e.1.2.2 k
  have h₃ := mckayWormaldLoopUpperCollisionScale_loopedSupEdge_le_add_degreeMaximum
    ((D ⊔ G₁) ⊔ G₂) e.2.1 e.2.2 k
  change mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ (G₁ ⊔ (G₂ ⊔ G₃)))) k ≤ _
  calc
    mckayWormaldLoopUpperCollisionScale
        (mckayWormaldLoopedSimpleGraphSupport (D ⊔ (G₁ ⊔ (G₂ ⊔ G₃)))) k =
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (((D ⊔ G₁) ⊔ G₂) ⊔ G₃)) k := by
            simp only [sup_assoc]
    _ ≤ mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport ((D ⊔ G₁) ⊔ G₂)) k + g := by
            simpa [G₃, g] using h₃
    _ ≤ (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport (D ⊔ G₁)) k + g) + g := by
            exact Nat.add_le_add_right h₂ g
    _ ≤ ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) k + g) + g) + g := by
            exact Nat.add_le_add_right (Nat.add_le_add_right h₁ g) g
    _ = mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport D) k + 3 * g := by
            ring

/-- Lemma 3.4 for the shared `P₁` cell.  Under the side conditions `hsource`, `hmass`, `hproduct`
and `hsmall` for every valid edge triple `e`, the average over the clean residual graphs of `D` of
the number of `p₁p₂ ∩ p₅p₆` cell quadruples equals `(∑ₑ Mₑ) (1 + R)`, where `Mₑ` is the main term
`mckayWormaldGraphClassRatioMainTerm` for adding the graph of `e`.  Moreover `R = 0` if the sum
vanishes, and `|R| ∑ₑ Mₑ ≤ ∑ₑ Mₑ · 40 Cₑ |E(e)| / M`, with `Cₑ` the collision scale of `D` plus the
edges of `e` and `M = nd/2`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier_conditionalAverage_exists_localErrorMass
    {n d : ℕ} (D : SimpleGraph (Fin n))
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
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        (∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d)) * (1 + R) ∧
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
  let E := ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)
  let valid : E → Prop :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D
  have hcell :
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) =
        ∑ e ∈ Finset.univ.filter valid,
          Fintype.card
            (mckayWormaldCleanResidualGraphWithThreeSupportEdges
              (d := d) D e.1.1 e.1.2 e.2) := by
    calc
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1)) =
          ∑ e : E,
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight D e *
              Fintype.card
                (mckayWormaldCleanResidualGraphWithThreeSupportEdges
                  (d := d) D e.1.1 e.1.2 e.2) := by
        simpa [E] using
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier_sum_eq_weightedThreeSupport_sum
            (d := d) D)
      _ = ∑ e ∈ Finset.univ.filter valid,
            Fintype.card
              (mckayWormaldCleanResidualGraphWithThreeSupportEdges
                (d := d) D e.1.1 e.1.2 e.2) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hs :
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e
        · by_cases hc : 0 < Fintype.card
              (mckayWormaldCleanResidualGraphWithThreeSupportEdges
                (d := d) D e.1.1 e.1.2 e.2)
          · simp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid, hs, hc,
              mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight]
          · have hzero : Fintype.card
                (mckayWormaldCleanResidualGraphWithThreeSupportEdges
                  (d := d) D e.1.1 e.1.2 e.2) = 0 :=
              Nat.eq_zero_of_not_pos hc
            simp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid, hs, hzero,
              mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight]
        · simp [hs,
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid,
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleWeight]
  have hpoint (e : E) (he : valid e) :
      ∃ r : ℝ,
        ((Fintype.card
          (mckayWormaldCleanResidualGraphWithThreeSupportEdges
            (d := d) D e.1.1 e.1.2 e.2) : ℝ) /
            (Fintype.card
              (mckayWormaldCleanResidualGraph (d := d) D) : ℝ)) =
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d) * (1 + r) ∧
        |r| ≤ 40 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d) : ℝ) *
          ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    rcases he.1 with ⟨_, _, _, hnotD₁, hnotD₂, hnotD₃⟩
    have hcardpos := he.2
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp hcardpos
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
    have hDG : Disjoint D
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) := by
      dsimp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
      exact disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge D).2 hnotD₁,
        disjoint_sup_right.mpr ⟨
          (SimpleGraph.disjoint_edge D).2 hnotD₂,
          (SimpleGraph.disjoint_edge D).2 hnotD₃⟩⟩
    obtain ⟨r, hr, hrbound⟩ :=
      mckayWormald_fixedD_prescribedGraph_probability_exists_relativeError_of_mass
        D (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) hDG
        (hsource e he) hM (hmass e he) (hproduct e he) hport hg (hsmall e he)
    have hcard :=
      mckayWormaldCleanResidualGraph_withThreeSupportEdges_card_eq_prescribedGraph_card
        (d := d) D e.1.1 e.1.2 e.2 hne₁ hne₂ hne₃ hnotD₁ hnotD₂ hnotD₃
    have hcard' : Fintype.card
          (mckayWormaldCleanResidualGraphWithThreeSupportEdges
            (d := d) D e.1.1 e.1.2 e.2) =
        Fintype.card
          (mckayWormaldCleanResidualGraphWithPrescribedGraph
            (d := d) D
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e)) := by
      convert hcard using 1
      simp only [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph,
        sup_assoc]
      rfl
    refine ⟨r, ?_, hrbound⟩
    rw [hcard']
    exact hr
  let r : E → ℝ := fun e =>
    if he : valid e then Classical.choose (hpoint e he) else 0
  let a : E → ℝ := fun e =>
    mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSimpleGraphMultigraph
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d)
  let b : E → ℝ := fun e =>
    (40 * ((mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
      (fun _ : Fin n => d) : ℝ) *
      ((mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card : ℝ)) /
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ))
  have hMreal : 0 < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hDG (e : E) (he : valid e) :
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
  have hb : ∀ e ∈ Finset.univ.filter valid, 0 ≤ b e := by
    intro e he
    dsimp [b]
    positivity
  have hr : ∀ e ∈ Finset.univ.filter valid, |r e| ≤ b e := by
    intro e he
    have hev := (Finset.mem_filter.mp he).2
    simpa [r, b, hev] using (Classical.choose_spec (hpoint e hev)).2
  rcases mckayWormald_finite_weighted_relativeError_exists_of_pointwise_bound
      (s := Finset.univ.filter valid) (a := a) (r := r) (b := b) ha hb hr with
    ⟨R, hRsum, hRzero, hRmass⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · calc
      ((∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        Fintype.card
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellCarrier D S.1) : ℕ) : ℝ) /
          (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) : ℝ) =
        ∑ e ∈ Finset.univ.filter valid, a e * (1 + r e) := by
          rw [hcell]
          simp only [Nat.cast_sum]
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro e he
          have hev := (Finset.mem_filter.mp he).2
          have hspec := (Classical.choose_spec (hpoint e hev)).1
          dsimp only [a, r]
          rw [dite_eq_left hev]
          exact hspec
      _ = (∑ e ∈ Finset.univ.filter valid, a e) * (1 + R) := hRsum
  · simpa [valid] using hRzero
  · simpa [valid, b] using hRmass

end
end
end Games.FeigeKilian
