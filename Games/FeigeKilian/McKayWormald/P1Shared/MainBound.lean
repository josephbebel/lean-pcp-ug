import Games.FeigeKilian.McKayWormald.P1Shared.ClassError
import Games.FeigeKilian.McKayWormald.Lemma34.PrescribedGraph

/-!
# McKay--Wormald: the main-term bound for the shared `P₁` correction

The shared intersections have three prescribed support edges, but a valid cell triple fixes one
oriented double-link edge and leaves only two free vertices.  This file proves both facts (a valid
triple has exactly three edges; there are at most `2|E(D)| n²` triples of the right shape), applies
the three-edge main-term estimate of Lemma 3.4 to each triple, and concludes that for
`4 ≤ d = o(√n)` the class aggregate of the two shared intersections is eventually at most
`|class| · 64 m d⁴ · (1 + 960 (N₂ + d + 2)/n)` for every loop-free, triple-free class with
`m ≤ N₂` double links.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The graph of a valid cell triple has exactly three edges. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_edgeFinset_card_eq_three_of_valid
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
    (he : mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e) :
    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card = 3 := by
  let A := SimpleGraph.edge e.1.1.1 e.1.1.2
  let B := SimpleGraph.edge e.1.2.1 e.1.2.2
  let C := SimpleGraph.edge e.2.1 e.2.2
  rcases he.1 with ⟨hshape₁, hshape₂, hD, hnotD₁, hnotD₂, hnotD₃⟩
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
  have hAcard : A.edgeFinset.card = 1 := by
    apply le_antisymm
    · apply Finset.card_le_one.mpr
      intro q hq r hr
      have hq' := SimpleGraph.mem_edgeFinset.mp hq
      have hr' := SimpleGraph.mem_edgeFinset.mp hr
      rw [SimpleGraph.edgeSet_edge_of_ne hne₁] at hq' hr'
      simpa using hq'.trans hr'.symm
    · apply (Nat.one_le_iff_ne_zero).2
      intro hzero
      have hpos : 0 < A.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card]
        apply Fintype.card_pos_iff.mpr
        refine ⟨s(e.1.1.1, e.1.1.2), ?_⟩
        rw [SimpleGraph.mem_edgeSet]
        exact (SimpleGraph.edge_adj e.1.1.1 e.1.1.2 e.1.1.1 e.1.1.2).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, hne₁⟩
      exact (Nat.ne_of_gt hpos) hzero
  have hBcard : B.edgeFinset.card = 1 := by
    apply le_antisymm
    · apply Finset.card_le_one.mpr
      intro q hq r hr
      have hq' := SimpleGraph.mem_edgeFinset.mp hq
      have hr' := SimpleGraph.mem_edgeFinset.mp hr
      rw [SimpleGraph.edgeSet_edge_of_ne hne₂] at hq' hr'
      simpa using hq'.trans hr'.symm
    · apply (Nat.one_le_iff_ne_zero).2
      intro hzero
      have hpos : 0 < B.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card]
        apply Fintype.card_pos_iff.mpr
        refine ⟨s(e.1.2.1, e.1.2.2), ?_⟩
        rw [SimpleGraph.mem_edgeSet]
        exact (SimpleGraph.edge_adj e.1.2.1 e.1.2.2 e.1.2.1 e.1.2.2).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, hne₂⟩
      exact (Nat.ne_of_gt hpos) hzero
  have hCcard : C.edgeFinset.card = 1 := by
    apply le_antisymm
    · apply Finset.card_le_one.mpr
      intro q hq r hr
      have hq' := SimpleGraph.mem_edgeFinset.mp hq
      have hr' := SimpleGraph.mem_edgeFinset.mp hr
      rw [SimpleGraph.edgeSet_edge_of_ne hne₃] at hq' hr'
      simpa using hq'.trans hr'.symm
    · apply (Nat.one_le_iff_ne_zero).2
      intro hzero
      have hpos : 0 < C.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_card]
        apply Fintype.card_pos_iff.mpr
        refine ⟨s(e.2.1, e.2.2), ?_⟩
        rw [SimpleGraph.mem_edgeSet]
        exact (SimpleGraph.edge_adj e.2.1 e.2.2 e.2.1 e.2.2).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, hne₃⟩
      exact (Nat.ne_of_gt hpos) hzero
  have hABdis : Disjoint A.edgeFinset B.edgeFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro q hqA hqB
    have hqA' := SimpleGraph.mem_edgeFinset.mp hqA
    have hqB' := SimpleGraph.mem_edgeFinset.mp hqB
    rw [SimpleGraph.edgeSet_edge_of_ne hne₁] at hqA'
    rw [SimpleGraph.edgeSet_edge_of_ne hne₂] at hqB'
    have hneq : ¬ (s(e.1.1.1, e.1.1.2) : Sym2 (Fin n)) =
        s(e.1.2.1, e.1.2.2) := by
      intro h
      rcases (Sym2.eq_iff.mp h) with h | h
      · apply hnotD₃
        rw [← hshape₂, h.2]
        exact hD
      · exact hne₁ (hshape₁.trans h.2.symm)
    exact hneq (hqA'.symm.trans hqB')
  have hACdis : Disjoint A.edgeFinset C.edgeFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro q hqA hqC
    have hqA' := SimpleGraph.mem_edgeFinset.mp hqA
    have hqC' := SimpleGraph.mem_edgeFinset.mp hqC
    rw [SimpleGraph.edgeSet_edge_of_ne hne₁] at hqA'
    rw [SimpleGraph.edgeSet_edge_of_ne hne₃] at hqC'
    have hneq : ¬ (s(e.1.1.1, e.1.1.2) : Sym2 (Fin n)) =
        s(e.2.1, e.2.2) := by
      intro h
      rcases (Sym2.eq_iff.mp h) with h | h
      · exact hne₁ (h.1.trans hshape₂.symm)
      · apply hnotD₂
        apply (D.adj_comm e.1.2.1 e.1.2.2).mpr
        rw [← hshape₁, h.1]
        exact hD
    exact hneq (hqA'.symm.trans hqC')
  have hBCdis : Disjoint B.edgeFinset C.edgeFinset := by
    refine Finset.disjoint_left.mpr ?_
    intro q hqB hqC
    have hqB' := SimpleGraph.mem_edgeFinset.mp hqB
    have hqC' := SimpleGraph.mem_edgeFinset.mp hqC
    rw [SimpleGraph.edgeSet_edge_of_ne hne₂] at hqB'
    rw [SimpleGraph.edgeSet_edge_of_ne hne₃] at hqC'
    have hneq : ¬ (s(e.1.2.1, e.1.2.2) : Sym2 (Fin n)) =
        s(e.2.1, e.2.2) := by
      intro h
      rcases (Sym2.eq_iff.mp h) with h | h
      · exact hne₁ (hshape₁.trans (h.1.trans hshape₂.symm))
      · apply hnotD₂
        apply (D.adj_comm e.1.2.1 e.1.2.2).mpr
        rw [h.1]
        exact hD
    exact hneq (hqB'.symm.trans hqC')
  have hA_BCdis : Disjoint A.edgeFinset (B.edgeFinset ∪ C.edgeFinset) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hqA hqBC
    rcases Finset.mem_union.mp hqBC with hqB | hqC
    · exact (Finset.disjoint_left.mp hABdis) hqA hqB
    · exact (Finset.disjoint_left.mp hACdis) hqA hqC
  have hUnion : (A.edgeFinset ∪ (B.edgeFinset ∪ C.edgeFinset)).card = 3 := by
    rw [Finset.card_union_of_disjoint hA_BCdis,
      Finset.card_union_of_disjoint hBCdis, hAcard, hBcard, hCcard]
  rw [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
  simp only [SimpleGraph.edgeFinset_sup]
  simpa only [A, B, C] using hUnion

/-- If `10240 (N + d + 2) ≤ n` and `|E(D)| ≤ N`, the mass condition of the three-edge main-term
estimate holds with `Γ = d²`: `2 (2|E(D)| + d² + 3) ≤ nd/2`. -/
theorem mckayWormaldDSwitchingForwardP1_threeEdge_mass_le_of_scale
    {n d N : ℕ} (D : SimpleGraph (Fin n))
    (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hD : D.edgeFinset.card ≤ N) :
    2 * (2 * D.edgeFinset.card + d ^ 2 + 3) ≤
      (∑ _v : Fin n, d) / 2 := by
  have hn : 0 < n := by
    have hQ : 0 < N + d + 2 := by omega
    have hleft : 0 < 10240 * (N + d + 2) := Nat.mul_pos (by norm_num) hQ
    omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hNle : N ≤ d * (N + d + 2) := by
    have h1 : N ≤ N + d + 2 := by omega
    have h2 : N + d + 2 ≤ d * (N + d + 2) := by
      have h := Nat.mul_le_mul_right (N + d + 2) (show 1 ≤ d by omega)
      simpa [Nat.mul_comm] using h
    exact h1.trans h2
  have hd2 : d ^ 2 ≤ d * (N + d + 2) := by
    have hq : d ≤ N + d + 2 := by omega
    have h := Nat.mul_le_mul_left d hq
    simpa [pow_two] using h
  have h3 : 3 ≤ d * (N + d + 2) := by
    have hq : 3 ≤ N + d + 2 := by omega
    exact hq.trans (by
      have h := Nat.mul_le_mul_right (N + d + 2) (show 1 ≤ d by omega)
      simpa [Nat.mul_comm] using h)
  have hbase : 2 * D.edgeFinset.card + d ^ 2 + 3 ≤
      3 * (d * (N + d + 2)) := by
    nlinarith [hD, hNle, hd2, h3]
  have hscale' : 10240 * (d * (N + d + 2)) ≤ n * d := by
    have h := Nat.mul_le_mul_right d hscale
    calc
      10240 * (d * (N + d + 2)) =
          10240 * (N + d + 2) * d := by ring
      _ ≤ n * d := h
  have hbig : 12 * (d * (N + d + 2)) ≤ n * d := by
    exact le_trans (by omega) hscale'
  obtain ⟨k, hk⟩ := hpar
  have hhalf : 6 * (d * (N + d + 2)) ≤ n * d / 2 := by
    have hdiv : n * d / 2 = k := by omega
    rw [hdiv]
    omega
  have hfour : 2 * (2 * D.edgeFinset.card + d ^ 2 + 3) ≤
      6 * (d * (N + d + 2)) := by
    nlinarith [hbase]
  rw [hsum]
  exact hfour.trans hhalf

/-- Lemma 3.4 main term for a valid cell triple: if `10240 (N + d + 2) ≤ n` and `|E(D)| ≤ N`, the
main term for adding the triple's three edges to `D` is at most `(2d/n)³`. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTriple_mainTerm_le_of_scale
    {n d N : ℕ} (D : SimpleGraph (Fin n))
    (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hD : D.edgeFinset.card ≤ N)
    (e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n))
    (he : mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D e) :
    mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSimpleGraphMultigraph
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
        (fun _ : Fin n => d) ≤
      ((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3 := by
  have hn : 0 < n := by
    have hQ : 0 < N + d + 2 := by omega
    have hleft : 0 < 10240 * (N + d + 2) := Nat.mul_pos (by norm_num) hQ
    omega
  have hdpos : 0 < d := by omega
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hglobal :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6Cell_global_sideConditions_of_pos
      hd hn hpar
  have hM := hglobal.1
  have hdegreeMax := hglobal.2.2.1
  have hGamma : mckayWormaldDegreeMaximum (fun _ : Fin n => d) ^ 2 ≤ d ^ 2 := by
    rw [hdegreeMax]
  have hDG : Disjoint D
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) := by
    rcases he.1 with ⟨_, _, _, hnotD₁, hnotD₂, hnotD₃⟩
    dsimp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
    exact disjoint_sup_right.mpr ⟨
      (SimpleGraph.disjoint_edge D).2 hnotD₁,
      disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge D).2 hnotD₂,
        (SimpleGraph.disjoint_edge D).2 hnotD₃⟩⟩
  have hedge :=
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph_edgeFinset_card_eq_three_of_valid
      D e he
  have hmass : 2 * (2 * D.edgeFinset.card + d ^ 2 +
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e).edgeFinset.card) ≤
      (∑ _v : Fin n, d) / 2 := by
    rw [hedge]
    exact mckayWormaldDSwitchingForwardP1_threeEdge_mass_le_of_scale D hd hpar hscale hD
  have hpow :=
    mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_le_pow
      (Gamma := d ^ 2) D
      (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e)
      hDG hM hmass hGamma
  have hden :
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) / 2 := by
    rw [hsum]
    obtain ⟨k, hk⟩ := hpar
    have hdiv : n * d / 2 = k := by omega
    rw [hdiv]
    have hkR : (n : ℝ) * (d : ℝ) = 2 * (k : ℝ) := by
      exact_mod_cast hk
    rw [hkR]
    ring
  rw [hden, hedge] at hpow
  calc
    _ ≤ (((d ^ 2 : ℕ) : ℝ) /
        ((n : ℝ) * (d : ℝ) / 2)) ^ 3 := hpow
    _ = ((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3 := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
      have hd2 : ((d ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ 2 := by
        norm_num [Nat.cast_pow]
      rw [hd2]
      congr 1
      field_simp [hnR, hdR]

/-- There are at most `2 |E(D)| n²` edge triples of shared-cell shape: the shape fixes one oriented
`D`-edge and leaves two free vertices. -/
theorem mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape_card_le
    {n : ℕ} (D : SimpleGraph (Fin n)) :
    Fintype.card
      {e : ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) //
        mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e} ≤
      2 * D.edgeFinset.card * n * n := by
  let E := ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)
  let A := {uv : Fin n × Fin n // D.Adj uv.1 uv.2}
  let T := {e : E //
    mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e}
  let f : T → (Fin n × Fin n) × A :=
    fun z =>
      ((z.1.1.1.1, z.1.1.1.2),
        ⟨(z.1.1.2.2, z.1.2.2), z.2.2.2.1⟩)
  have hf : Function.Injective f := by
    intro z w hzw
    dsimp [f] at hzw
    have hfirst : z.1.1.1 = w.1.1.1 := by
      exact congrArg (fun q : (Fin n × Fin n) × A => q.1) hzw
    have hxx : z.1.1.1.1 = w.1.1.1.1 := by
      exact congrArg (fun q : Fin n × Fin n => q.1) hfirst
    have hxp : z.1.1.1.2 = w.1.1.1.2 := by
      exact congrArg (fun q : Fin n × Fin n => q.2) hfirst
    have hv : z.1.1.2.2 = w.1.1.2.2 := by
      exact congrArg (fun q : (Fin n × Fin n) × A => q.2.1.1) hzw
    have hu : z.1.2.2 = w.1.2.2 := by
      exact congrArg (fun q : (Fin n × Fin n) × A => q.2.1.2) hzw
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · exact hxx
        · exact hxp
      · apply Prod.ext
        · calc
            z.1.1.2.1 = z.1.1.1.1 := z.2.1.symm
            _ = w.1.1.1.1 := hxx
            _ = w.1.1.2.1 := w.2.1
        · exact hv
    · apply Prod.ext
      · calc
          z.1.2.1 = z.1.1.1.2 := z.2.2.1.symm
          _ = w.1.1.1.2 := hxp
          _ = w.1.2.1 := w.2.2.1
      · exact hu
  have eA : A ≃ Σ v : Fin n, {w : Fin n // D.Adj v w} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨(z.1, z.2.1), z.2.2⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  have hA : Fintype.card A = 2 * D.edgeFinset.card := by
    calc
      Fintype.card A =
          ∑ v : Fin n, Fintype.card {w : Fin n // D.Adj v w} := by
        rw [Fintype.card_congr eA, Fintype.card_sigma]
      _ = ∑ v : Fin n, D.degree v := by
        apply Finset.sum_congr rfl
        intro v hv
        change Fintype.card (D.neighborSet v) = D.degree v
        exact D.card_neighborSet_eq_degree v
      _ = 2 * D.edgeFinset.card := D.sum_degrees_eq_twice_card_edges
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, hA] at hcard
  simpa [E, A, T, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcard

/-- If `10240 (N + d + 2) ≤ n` and the class has at most `N` double links, the shared main-term
sum of the class is at most `|class| · 64 m d⁴`, where `m` is the number of double links. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum_le_of_scale
    {n d N : ℕ} (i : mckayWormaldClassIndex n d)
    (hd : 4 ≤ d) (hpar : 2 ∣ n * d)
    (hscale : 10240 * (N + d + 2) ≤ n)
    (hdelta : (i.2.1.1 : ℕ) ≤ N) :
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (64 * (i.2.1.1 : ℝ) * (d : ℝ) ^ 4) := by
  let E := ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n)
  have hvalid_card (D : SimpleGraph (Fin n)) :
      Fintype.card
          {e : E //
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
              (d := d) D e} ≤
        2 * D.edgeFinset.card * n * n := by
    calc
      Fintype.card
          {e : E //
            mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
              (d := d) D e} ≤
          Fintype.card
            {e : E //
              mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape D e} :=
        Fintype.card_subtype_mono _ _ (by
          intro e he
          exact he.1)
      _ ≤ 2 * D.edgeFinset.card * n * n := by
        simpa [E] using
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleShape_card_le D)
  have hsum_main (D : SimpleGraph (Fin n)) (hD : D.edgeFinset.card ≤ N) :
      (∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d) D),
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d)) ≤
        ((2 * D.edgeFinset.card * n * n : ℕ) : ℝ) *
          (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3) := by
    have hn : 0 < n := by
      have hQ : 0 < N + d + 2 := by omega
      have hleft : 0 < 10240 * (N + d + 2) := Nat.mul_pos (by norm_num) hQ
      omega
    calc
      (∑ e ∈ Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d) D),
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSimpleGraphMultigraph
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
            (fun _ : Fin n => d)) ≤
          ∑ e ∈ Finset.univ.filter
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
              (d := d) D),
            (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3) := by
        apply Finset.sum_le_sum
        intro e he
        exact mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTriple_mainTerm_le_of_scale
          D hd hpar hscale hD e (Finset.mem_filter.mp he).2
      _ = ((Finset.univ.filter
          (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
            (d := d) D)).card : ℝ) *
          (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3) := by
        simp [nsmul_eq_mul]
      _ ≤ ((2 * D.edgeFinset.card * n * n : ℕ) : ℝ) *
          (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3) := by
        have hcard :
            (Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d) D)).card ≤
              2 * D.edgeFinset.card * n * n := by
          rw [← Fintype.card_subtype]
          exact hvalid_card D
        have hcardR :
            ((Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d) D)).card : ℝ) ≤
              ((2 * D.edgeFinset.card * n * n : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
  have hDcard_of_fiber_pos (D : SimpleGraph (Fin n))
      (hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D)) :
      D.edgeFinset.card = (i.2.1.1 : ℕ) := by
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hpos
    have hcountGraph :
        D.edgeFinset.card = mckayWormaldDoubleLinkCount p.1.1.1 := by
      rw [← mckayWormaldDoubleLinkGraph_edgeFinset_card_eq_count]
      rw [p.2]
    have hcountClass :
        mckayWormaldDoubleLinkCount p.1.1.1 = i.2.1.1 :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq i p.1
    exact hcountGraph.trans hcountClass
  have hlocal (D : SimpleGraph (Fin n)) (hD : D.edgeFinset.card ≤ N) :
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          (4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
            (∑ e ∈ Finset.univ.filter
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                (d := d) D),
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                (fun _ : Fin n => d))) ≤
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          (64 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 4) := by
    have hn : 0 < n := by
      have hQ : 0 < N + d + 2 := by omega
      have hleft : 0 < 10240 * (N + d + 2) := Nat.mul_pos (by norm_num) hQ
      omega
    have hnRpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsum := hsum_main D hD
    have hs : n * d - 4 * (i.2.1.1 : ℕ) ≤ n * d := Nat.sub_le _ _
    have hsR :
        ((n * d - 4 * (i.2.1.1 : ℕ) : ℕ) : ℝ) ≤
          (n : ℝ) * (d : ℝ) := by
      calc
        ((n * d - 4 * (i.2.1.1 : ℕ) : ℕ) : ℝ) ≤
            ((n * d : ℕ) : ℝ) := by exact_mod_cast hs
        _ = (n : ℝ) * (d : ℝ) := by norm_num
    have hinner :
        4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
            (∑ e ∈ Finset.univ.filter
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                (d := d) D),
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                (fun _ : Fin n => d)) ≤
          64 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 4 := by
      calc
        4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (∑ e ∈ Finset.univ.filter
                (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                  (d := d) D),
                mckayWormaldGraphClassRatioMainTerm
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSimpleGraphMultigraph
                    (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                  (fun _ : Fin n => d)) ≤
            4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
              (((2 * D.edgeFinset.card * n * n : ℕ) : ℝ) *
                (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3)) := by
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 4 * ((n : ℝ) * (d : ℝ)) *
              (((2 * D.edgeFinset.card * n * n : ℕ) : ℝ) *
                (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3)) := by
          have hleft :
              4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) ≤
                4 * ((n : ℝ) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hsR (by norm_num)
          have hright :
              0 ≤ ((2 * D.edgeFinset.card * n * n : ℕ) : ℝ) *
                (((2 : ℝ) * (d : ℝ) / (n : ℝ)) ^ 3) := by
            positivity
          exact mul_le_mul_of_nonneg_right hleft hright
        _ = 64 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 4 := by
          have hnR : (n : ℝ) ≠ 0 := ne_of_gt hnRpos
          push_cast
          field_simp [hnR]
          ring
    have hfiber_nonneg :
        0 ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
      exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i D)))
    exact mul_le_mul_of_nonneg_left hinner hfiber_nonneg
  unfold mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum
  calc
    (∑ D : SimpleGraph (Fin n),
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
          (4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) *
            (∑ e ∈ Finset.univ.filter
              (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid
                (d := d) D),
              mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSimpleGraphMultigraph
                  (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
                (fun _ : Fin n => d)))) ≤
        ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (64 * (D.edgeFinset.card : ℝ) * (d : ℝ) ^ 4) := by
      apply Finset.sum_le_sum
      intro D hD'
      by_cases hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0
      · simp [hzero]
      · have hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
          Nat.pos_of_ne_zero hzero
        have hDcard := hDcard_of_fiber_pos D hpos
        have hDle : D.edgeFinset.card ≤ N := by omega
        exact hlocal D hDle
    _ = ∑ D : SimpleGraph (Fin n),
          (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) *
            (64 * ((i.2.1.1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by
      apply Finset.sum_congr rfl
      intro D hD'
      by_cases hzero : Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0
      · simp [hzero]
      · have hpos : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) :=
          Nat.pos_of_ne_zero hzero
        have hDcard := hDcard_of_fiber_pos D hpos
        rw [hDcard]
    _ = (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (64 * ((i.2.1.1 : ℕ) : ℝ) * (d : ℝ) ^ 4) := by
      rw [← Finset.sum_mul]
      have hcard := mckayWormaldConfigurationClass_card_eq_sum_doubleLinkFibers i
      have hcardR :
          (∑ D : SimpleGraph (Fin n),
              (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ)) =
            (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
        exact_mod_cast hcard.symm
      rw [hcardR]

/-- The shared main-term sum is nonnegative: each valid triple is disjoint from `D`, so every main
term is nonnegative. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum_nonneg
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    0 ≤ mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i := by
  unfold mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum
  apply Finset.sum_nonneg
  intro D hD
  have hsum_nonneg :
      0 ≤ ∑ e ∈ Finset.univ.filter
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleValid (d := d) D),
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph D)
          (mckayWormaldSimpleGraphMultigraph
            (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e))
          (fun _ : Fin n => d) := by
    apply Finset.sum_nonneg
    intro e he
    have hevalid := (Finset.mem_filter.mp he).2
    have hDG : Disjoint D
        (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) := by
      rcases hevalid.1 with ⟨_, _, _, hnotD₁, hnotD₂, hnotD₃⟩
      dsimp [mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph]
      exact disjoint_sup_right.mpr ⟨
        (SimpleGraph.disjoint_edge D).2 hnotD₁,
        disjoint_sup_right.mpr ⟨
          (SimpleGraph.disjoint_edge D).2 hnotD₂,
          (SimpleGraph.disjoint_edge D).2 hnotD₃⟩⟩
    exact mckayWormaldGraphClassRatioMainTerm_doubleProfile_simpleGraph_nonneg
      D (mckayWormaldDSwitchingForwardP1_p1p2_p5p6CellTripleGraph e) hDG
  have hcard :
      0 ≤ (Fintype.card (mckayWormaldDoubleLinkFiber i D) : ℝ) := by
    exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i D)))
  have hres :
      0 ≤ 4 * (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) := by
    have hsub : 0 ≤ (((n * d - 4 * i.2.1.1 : ℕ) : ℝ)) := by
      exact_mod_cast (Nat.zero_le (n * d - 4 * i.2.1.1))
    exact mul_nonneg (by norm_num) hsub
  exact mul_nonneg hcard (mul_nonneg hres hsum_nonneg)

/-- If the shared main-term sum is at most `|class| · 64 m d⁴` and the shared class aggregate equals
the main-term sum times `1 + R` with `|R| ≤ B`, then the aggregate is at most
`|class| · 64 m d⁴ · (1 + B)`. -/
theorem mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_le_of_mainSum_bound
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hmain :
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (64 * ((i.2.1.1 : ℕ) : ℝ) * (d : ℝ) ^ 4))
    {B : ℝ} (hB : 0 ≤ B)
    (hrelative :
      ∃ R : ℝ,
        ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
            mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
              (1 + R) ∧
          |R| ≤ B) :
    ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (64 * ((i.2.1.1 : ℕ) : ℝ) * (d : ℝ) ^ 4) * (1 + B) := by
  obtain ⟨R, hR, hRbound⟩ := hrelative
  have hmain_nonneg :=
    mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum_nonneg i
  have hRupper : R ≤ B := (abs_le.mp hRbound).2
  have hfactor : 1 + R ≤ 1 + B := by
    linarith
  have hmul :
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
          (1 + R) ≤
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
          (1 + B) :=
    mul_le_mul_of_nonneg_left hfactor hmain_nonneg
  calc
    ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) =
        mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
          (1 + R) := hR
    _ ≤ mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i *
          (1 + B) := hmul
    _ ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (64 * ((i.2.1.1 : ℕ) : ℝ) * (d : ℝ) ^ 4) * (1 + B) := by
      exact mul_le_mul_of_nonneg_right hmain (by linarith)

/-- The bound on the shared `P₁` correction: for `4 ≤ d(n)`, `2 ∣ n d(n)` and `d = o(√n)`,
eventually every class with no loops, no triple links and `m ≤ N₂` double links has shared
intersection aggregate at most `|class| · 64 m d⁴ · (1 + 960 (N₂ + d + 2)/n)`. -/
theorem mckayWormaldSelectors_eventually_P1_sharedPairwiseIntersectionClassAggregate_le_of_scale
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
        ((mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate i : ℕ) : ℝ) ≤
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (64 * ((i.2.1.1 : ℕ) : ℝ) * (d n : ℝ) ^ 4) *
            (1 + ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
              (n : ℝ)) := by
  have hrelative :=
    mckayWormaldSelectors_eventually_P1_sharedPairwiseIntersectionClassAggregate_exists_relativeError
      d hd hpar hdegree
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  filter_upwards [hrelative, hbudget, hd, hpar, Filter.eventually_gt_atTop (0 : ℕ)] with
      n hrelative hbudget hdn hparn hn
  intro i hi hiell hit
  let B : ℝ := ((960 * (mckayWormaldN2 n (d n) + d n + 2) : ℕ) : ℝ) /
    (n : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hmain :
      mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum i ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (64 * ((i.2.1.1 : ℕ) : ℝ) * (d n : ℝ) ^ 4) := by
    exact mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassMainSum_le_of_scale
      (N := mckayWormaldN2 n (d n)) i hdn hparn hbudget hi
  apply mckayWormaldDSwitchingForwardP1_sharedPairwiseIntersectionClassAggregate_le_of_mainSum_bound
    i hmain hB
  obtain ⟨R, hR, hRbound⟩ := hrelative i hi hiell hit
  refine ⟨R, hR, ?_⟩
  simpa [B] using hRbound

end
end
end Games.FeigeKilian
