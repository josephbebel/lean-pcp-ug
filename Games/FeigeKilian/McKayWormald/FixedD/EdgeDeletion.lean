import Games.FeigeKilian.McKayWormald.FixedD.Edge

/-!
# McKay--Wormald: delete a prescribed residual edge

Fix a simple graph `D` on `Fin n` (the double links). Deleting an edge `xx'` from a clean residual
graph for `D` lowers the residual degree by one at `x` and at `x'` only. This file proves that
deletion is a bijection from the clean residual graphs containing `xx'` onto the graphs with the
lowered degree profile (`mckayWormaldCleanResidualGraphEdgeDeleted`), and records the ordered-edge
incidence count and the total edge count of the lowered profile. These are the counting facts
used for neighbouring residual profiles with `D` fixed.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The degree of a vertex does not depend on the `DecidableRel` instance used for adjacency. -/
theorem mckayWormaldSimpleGraphDegree_decidableRel_congr
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableEq V]
    (v : V) {di dj : DecidableRel H.Adj} :
    @SimpleGraph.degree V H v
        (@Subtype.fintype V (fun x => x ∈ H.neighborSet v)
          (@SimpleGraph.neighborSet.memDecidable V H v di) inferInstance) =
      @SimpleGraph.degree V H v
        (@Subtype.fintype V (fun x => x ∈ H.neighborSet v)
          (@SimpleGraph.neighborSet.memDecidable V H v dj) inferInstance) := by
  let fi : Fintype (H.neighborSet v) :=
    @Subtype.fintype V (fun x => x ∈ H.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable V H v di)
      inferInstance
  let fj : Fintype (H.neighborSet v) :=
    @Subtype.fintype V (fun x => x ∈ H.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable V H v dj)
      inferInstance
  have hneighbor :
      @SimpleGraph.neighborFinset V H v fi =
        @SimpleGraph.neighborFinset V H v fj := by
    ext u
    rw [@SimpleGraph.mem_neighborFinset V H v fi u,
      @SimpleGraph.mem_neighborFinset V H v fj u]
  change (@SimpleGraph.neighborFinset V H v fi).card =
    (@SimpleGraph.neighborFinset V H v fj).card
  exact congrArg Finset.card hneighbor

/-- The degree of `v` in `G`, computed with the instances inferred for `G`. Stating degree
equations with this function avoids mismatched `DecidableRel` instances when several graph
operations occur in one equation. -/
noncomputable def mckayWormaldCanonicalDegree {n : ℕ}
    (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  @SimpleGraph.degree (Fin n) G v
    (@Subtype.fintype (Fin n) (fun x => x ∈ G.neighborSet v)
      (@SimpleGraph.neighborSet.memDecidable (Fin n) G v
        (fun a b => Classical.propDecidable (G.Adj a b))) (Fin.fintype n))

/-- Deleting an edge `xx'` of `S` lowers the degree by one at `x` and at `x'`. -/
lemma mckayWormaldSimpleGraph_degree_delete_edge
    {n : ℕ} (S : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hS : S.Adj x x') (v : Fin n) :
    (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))).degree v =
      S.degree v - (if v = x then 1 else if v = x' then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hvx : v = x
  · subst v
    have hfin :
        (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))).neighborFinset x =
          S.neighborFinset x \ {x'} := by
      ext y
      constructor
      · intro hy
        have hAdj :=
          (SimpleGraph.mem_neighborFinset
            (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) x y).1 hy
        have hAdj' := (SimpleGraph.deleteEdges_adj.mp hAdj)
        refine Finset.mem_sdiff.mpr ⟨
          (SimpleGraph.mem_neighborFinset S x y).2 hAdj'.1, ?_⟩
        intro hmem
        have hyx' : y = x' := by simpa using hmem
        apply hAdj'.2
        apply Set.mem_singleton_iff.mpr
        simp [hyx']
      · intro hy
        have hy' := Finset.mem_sdiff.mp hy
        apply (SimpleGraph.mem_neighborFinset
          (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) x y).2
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨(SimpleGraph.mem_neighborFinset S x y).1 hy'.1, ?_⟩
        intro hmem
        have heq : s(x, y) = s(x, x') := Set.mem_singleton_iff.mp hmem
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hyx'⟩ | ⟨hxx', _⟩
        · exact hy'.2 (by simp [hyx'])
        · exact hne hxx'
    rw [hfin, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset S x x').2 hS)]
    simp
  · by_cases hvx' : v = x'
    · subst v
      have hS' : S.Adj x' x := (S.adj_comm x x').mp hS
      have hfin :
          (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))).neighborFinset x' =
            S.neighborFinset x' \ {x} := by
        ext y
        constructor
        · intro hy
          have hAdj :=
            (SimpleGraph.mem_neighborFinset
              (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) x' y).1 hy
          have hAdj' := (SimpleGraph.deleteEdges_adj.mp hAdj)
          refine Finset.mem_sdiff.mpr ⟨
            (SimpleGraph.mem_neighborFinset S x' y).2 hAdj'.1, ?_⟩
          intro hmem
          have hyx : y = x := by simpa using hmem
          apply hAdj'.2
          apply Set.mem_singleton_iff.mpr
          simp [hyx]
        · intro hy
          have hy' := Finset.mem_sdiff.mp hy
          apply (SimpleGraph.mem_neighborFinset
            (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) x' y).2
          apply SimpleGraph.deleteEdges_adj.mpr
          refine ⟨(SimpleGraph.mem_neighborFinset S x' y).1 hy'.1, ?_⟩
          intro hmem
          have heq : s(x', y) = s(x, x') := Set.mem_singleton_iff.mp hmem
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hxx', _⟩ | ⟨_, hyx⟩
          · exact hne hxx'.symm
          · exact hy'.2 (by simp [hyx])
      rw [hfin, Finset.sdiff_singleton_eq_erase,
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset S x' x).2 hS')]
      simp
    · have hfin :
          (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))).neighborFinset v =
            S.neighborFinset v := by
        ext y
        constructor
        · intro hy
          exact (SimpleGraph.mem_neighborFinset S v y).2
            ((SimpleGraph.deleteEdges_adj.mp
              ((SimpleGraph.mem_neighborFinset
                (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) v y).1 hy)).1)
        · intro hy
          apply (SimpleGraph.mem_neighborFinset
            (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) v y).2
          apply SimpleGraph.deleteEdges_adj.mpr
          refine ⟨(SimpleGraph.mem_neighborFinset S v y).1 hy, ?_⟩
          intro hmem
          have heq : s(v, y) = s(x, x') := Set.mem_singleton_iff.mp hmem
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hvx'', _⟩ | ⟨hvx'', _⟩
          · exact hvx hvx''
          · exact hvx' hvx''
      rw [hfin]
      simp [hvx, hvx']

/-- Adding a non-edge `xx'` to `T` raises the degree by one at `x` and at `x'`. -/
lemma mckayWormaldSimpleGraph_degree_add_edge
    {n : ℕ} (T : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hT : ¬ T.Adj x x') (v : Fin n) :
    (T ⊔ SimpleGraph.edge x x').degree v =
      T.degree v + (if v = x then 1 else if v = x' then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hvx : v = x
  · subst v
    have hfin :
        (T ⊔ SimpleGraph.edge x x').neighborFinset x =
          T.neighborFinset x ∪ {x'} := by
      ext y
      simp [SimpleGraph.edge_adj, hne]
      aesop
    have hdisj : Disjoint (T.neighborFinset x) ({x'} : Finset (Fin n)) :=
      Finset.disjoint_singleton_right.mpr (by
        intro hy
        exact hT ((SimpleGraph.mem_neighborFinset T x x').1 hy))
    rw [hfin, Finset.card_union_of_disjoint hdisj]
    simp
  · by_cases hvx' : v = x'
    · subst v
      have hfin :
          (T ⊔ SimpleGraph.edge x x').neighborFinset x' =
            T.neighborFinset x' ∪ {x} := by
        ext y
        simp [SimpleGraph.edge_adj]
        aesop
      have hdisj : Disjoint (T.neighborFinset x') ({x} : Finset (Fin n)) :=
        Finset.disjoint_singleton_right.mpr (by
          intro hy
          exact hT ((T.adj_comm x x').mpr
            ((SimpleGraph.mem_neighborFinset T x' x).1 hy)))
      rw [hfin, Finset.card_union_of_disjoint hdisj]
      simp
    · have hfin :
          (T ⊔ SimpleGraph.edge x x').neighborFinset v =
            T.neighborFinset v := by
        ext y
        simp [SimpleGraph.edge_adj, hvx, hvx']
      rw [hfin]
      simp [hvx, hvx']

lemma mckayWormaldCanonicalDegree_delete_edge
    {n : ℕ} (S : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hS : S.Adj x x') (v : Fin n) :
    mckayWormaldCanonicalDegree
        (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) v =
      mckayWormaldCanonicalDegree S v -
        (if v = x then 1 else if v = x' then 1 else 0) := by
  unfold mckayWormaldCanonicalDegree
  have h := mckayWormaldSimpleGraph_degree_delete_edge S x x' hne hS v
  convert h using 1;
    apply mckayWormaldSimpleGraphDegree_decidableRel_congr

lemma mckayWormaldCanonicalDegree_add_edge
    {n : ℕ} (T : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hT : ¬ T.Adj x x') (v : Fin n) :
    mckayWormaldCanonicalDegree (T ⊔ SimpleGraph.edge x x') v =
      mckayWormaldCanonicalDegree T v +
        (if v = x then 1 else if v = x' then 1 else 0) := by
  unfold mckayWormaldCanonicalDegree
  have h := mckayWormaldSimpleGraph_degree_add_edge T x x' hne hT v
  convert h using 1;
    apply mckayWormaldSimpleGraphDegree_decidableRel_congr

lemma mckayWormaldCanonicalDegree_eq_simpleGraph_degree
    {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    mckayWormaldCanonicalDegree G v = G.degree v := by
  unfold mckayWormaldCanonicalDegree
  apply mckayWormaldSimpleGraphDegree_decidableRel_congr

lemma mckayWormaldCanonicalDegree_pos_of_adj
    {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) (h : G.Adj v w) :
    0 < mckayWormaldCanonicalDegree G v := by
  rw [mckayWormaldCanonicalDegree_eq_simpleGraph_degree]
  exact SimpleGraph.Adj.degree_pos_left h

/-- The residual graphs for `D` with the degree profile lowered at `x` and `x'`: simple graphs
`T` disjoint from `D`, with `xx'` an edge of neither `D` nor `T`, and
`deg_T v + 2 deg_D v + [v ∈ {x, x'}] = d` at every vertex. -/
def mckayWormaldCleanResidualGraphEdgeDeleted {n d : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n) :=
  {T : SimpleGraph (Fin n) //
    Disjoint D T ∧ ¬ D.Adj x x' ∧ ¬ T.Adj x x' ∧
      ∀ v : Fin n,
        mckayWormaldCanonicalDegree T v +
            2 * mckayWormaldCanonicalDegree D v +
            (if v = x then 1 else if v = x' then 1 else 0) = d}

noncomputable instance mckayWormaldCleanResidualGraphEdgeDeletedFintype
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) :
    Fintype (mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x') := by
  classical
  unfold mckayWormaldCleanResidualGraphEdgeDeleted
  infer_instance

lemma mckayWormaldCleanResidualGraph_disjoint_delete_edge
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (S : mckayWormaldCleanResidualGraph (d := d) D)
    (x x' : Fin n) :
    Disjoint D (S.1.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) := by
  exact S.2.1.mono_right (SimpleGraph.deleteEdges_le _)

lemma mckayWormaldCleanResidualGraph_not_delete_edge
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (S : mckayWormaldCleanResidualGraph (d := d) D)
    (x x' : Fin n) :
    ¬ (S.1.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))).Adj x x' := by
  simp [SimpleGraph.deleteEdges_adj]

lemma mckayWormaldCleanResidualGraph_disjoint_edge
    {n : ℕ} (D : SimpleGraph (Fin n)) (T : SimpleGraph (Fin n))
    (x x' : Fin n) (hDT : Disjoint D T) (hDx : ¬ D.Adj x x') :
    Disjoint D (T ⊔ SimpleGraph.edge x x') := by
  rw [← SimpleGraph.disjoint_edgeSet] at hDT ⊢
  refine Set.disjoint_left.2 ?_
  rintro e heD heSup
  rcases e with ⟨u, v⟩
  have hD := (SimpleGraph.mem_edgeSet D).mp heD
  have hSup := (SimpleGraph.mem_edgeSet (T ⊔ SimpleGraph.edge x x')).mp heSup
  rw [SimpleGraph.sup_adj] at hSup
  rcases hSup with heT | heEdge
  · exact (Set.disjoint_left.1 hDT) heD
      ((SimpleGraph.mem_edgeSet T).mpr heT)
  · have heEdge' := (SimpleGraph.edge_adj x x' u v).mp heEdge
    rcases heEdge'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst u
      subst v
      exact hDx hD
    · subst u
      subst v
      exact hDx ((D.adj_comm x x').mpr hD)

lemma mckayWormaldCleanResidualGraph_delete_add_edge
    {n : ℕ} (S : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hS : S.Adj x x') :
    S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n))) ⊔
        SimpleGraph.edge x x' = S := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [SimpleGraph.sup_adj]
  constructor
  · intro h
    rcases h with h | h
    · exact (SimpleGraph.deleteEdges_adj.mp h).1
    · rcases (SimpleGraph.edge_adj x x' u v).mp h with ⟨hdir, huv⟩
      rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact hS
      · subst u
        subst v
        exact (S.adj_comm x x').mp hS
  · intro h
    by_cases he : s(u, v) = s(x, x')
    · right
      rw [Sym2.eq_iff] at he
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact (SimpleGraph.edge_adj x x' x x').mpr
          ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · subst u
        subst v
        exact (SimpleGraph.edge_adj x x' x' x).mpr
          ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
    · left
      apply SimpleGraph.deleteEdges_adj.mpr
      exact ⟨h, by
        intro hm
        apply he
        exact Set.mem_singleton_iff.mp hm⟩

lemma mckayWormaldCleanResidualGraph_add_delete_edge
    {n : ℕ} (T : SimpleGraph (Fin n)) (x x' : Fin n)
    (hT : ¬ T.Adj x x') :
    (T ⊔ SimpleGraph.edge x x').deleteEdges
        ({s(x, x')} : Set (Sym2 (Fin n))) = T := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨h, hnot⟩
    rcases h with h | h
    · exact h
    · exfalso
      apply hnot
      apply Set.mem_singleton_iff.mpr
      rcases (SimpleGraph.edge_adj x x' u v).mp h with ⟨hdir, huv⟩
      rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hu, hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hu, hv⟩)
  · intro h
    apply And.intro
    · exact Or.inl h
    · intro hm
      have he := Set.mem_singleton_iff.mp hm
      rw [Sym2.eq_iff] at he
      rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact hT h
      · subst u
        subst v
        exact hT ((T.adj_comm x' x).mp h)

/-- For `x ≠ x'`, deleting the edge `xx'` is a bijection from the clean residual graphs
containing `xx'` onto the residual graphs with the profile lowered at `x` and `x'`; the inverse
adds the edge back. -/
noncomputable def mckayWormaldCleanResidualGraph_edgeCompletionEquiv
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x') :
    mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' ≃
      mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x' := by
  let toFun :
    mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' →
      mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x' :=
    fun S =>
      ⟨S.1.1.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n))),
        mckayWormaldCleanResidualGraph_disjoint_delete_edge D S.1 x x',
        (by
          intro hDx
          have hDmem : s(x, x') ∈ D.edgeSet :=
            (SimpleGraph.mem_edgeSet D).mpr hDx
          have hSmem : s(x, x') ∈ S.1.1.edgeSet :=
            (SimpleGraph.mem_edgeSet S.1.1).mpr S.2
          have hdisj : Disjoint D.edgeSet S.1.1.edgeSet :=
            SimpleGraph.disjoint_edgeSet.mpr S.1.2.1
          exact (Set.disjoint_left.1 hdisj) hDmem hSmem),
        mckayWormaldCleanResidualGraph_not_delete_edge D S.1 x x',
        by
          intro v
          have hdeg := mckayWormaldCanonicalDegree_delete_edge
            S.1.1 x x' hne S.2 v
          have hprof :
              mckayWormaldCanonicalDegree S.1.1 v +
                  2 * mckayWormaldCanonicalDegree D v = d := by
            simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using
              S.1.2.2 v
          rw [hdeg]
          by_cases hvx : v = x
          · subst v
            have hpos : 1 ≤ mckayWormaldCanonicalDegree S.1.1 x := by
              have hpos' := mckayWormaldCanonicalDegree_pos_of_adj S.1.1 x x' S.2
              omega
            have htarget :
                (mckayWormaldCanonicalDegree S.1.1 x - 1) +
                    2 * mckayWormaldCanonicalDegree D x + 1 = d := by
              calc
                (mckayWormaldCanonicalDegree S.1.1 x - 1) +
                      2 * mckayWormaldCanonicalDegree D x + 1 =
                    (mckayWormaldCanonicalDegree S.1.1 x - 1 + 1) +
                      2 * mckayWormaldCanonicalDegree D x := by omega
                _ = mckayWormaldCanonicalDegree S.1.1 x +
                      2 * mckayWormaldCanonicalDegree D x := by
                    rw [Nat.sub_add_cancel hpos]
                _ = d := hprof
            simpa [hne] using htarget
          · by_cases hvx' : v = x'
            · subst v
              have hpos : 1 ≤ mckayWormaldCanonicalDegree S.1.1 x' := by
                have hpos' :=
                  mckayWormaldCanonicalDegree_pos_of_adj S.1.1 x' x
                    ((S.1.1.adj_comm x x').mp S.2)
                omega
              have htarget :
                  (mckayWormaldCanonicalDegree S.1.1 x' - 1) +
                      2 * mckayWormaldCanonicalDegree D x' + 1 = d := by
                calc
                  (mckayWormaldCanonicalDegree S.1.1 x' - 1) +
                        2 * mckayWormaldCanonicalDegree D x' + 1 =
                      (mckayWormaldCanonicalDegree S.1.1 x' - 1 + 1) +
                        2 * mckayWormaldCanonicalDegree D x' := by omega
                  _ = mckayWormaldCanonicalDegree S.1.1 x' +
                        2 * mckayWormaldCanonicalDegree D x' := by
                      rw [Nat.sub_add_cancel hpos]
                  _ = d := hprof
              simpa [hne] using htarget
            · simpa [hvx, hvx'] using hprof⟩
  let invFun :
      mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x' →
        mckayWormaldCleanResidualGraphWithEdge (d := d) D x x' :=
    fun T =>
      ⟨⟨T.1 ⊔ SimpleGraph.edge x x',
          mckayWormaldCleanResidualGraph_disjoint_edge D T.1 x x'
            T.2.1 T.2.2.1,
          by
            intro v
            have hprof :
                mckayWormaldCanonicalDegree (T.1 ⊔ SimpleGraph.edge x x') v +
                    2 * mckayWormaldCanonicalDegree D v = d := by
              rw [mckayWormaldCanonicalDegree_add_edge T.1 x x' hne
                T.2.2.2.1 v]
              have h := T.2.2.2.2 v
              omega
            simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using hprof
          ⟩,
        by
          rw [SimpleGraph.sup_adj]
          right
          exact (SimpleGraph.edge_adj x x' x x').mpr
            ⟨Or.inl ⟨rfl, rfl⟩, hne⟩⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := ?_
      right_inv := ?_ }
  · intro S
    apply Subtype.ext
    apply Subtype.ext
    dsimp [toFun, invFun]
    exact mckayWormaldCleanResidualGraph_delete_add_edge
      S.1.1 x x' hne S.2
  · intro T
    apply Subtype.ext
    dsimp [toFun, invFun]
    exact mckayWormaldCleanResidualGraph_add_delete_edge
      T.1 x x' T.2.2.2.1

theorem mckayWormaldCleanResidualGraphWithEdge_card_eq_edgeDeleted_card
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n) (hne : x ≠ x') :
    Fintype.card (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') =
      Fintype.card (mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x') :=
  Fintype.card_congr (mckayWormaldCleanResidualGraph_edgeCompletionEquiv D x x' hne)

/-- Summed over ordered pairs `(x, x')` with `x ≠ x'`, the number of residual graphs with the
profile lowered at `x` and `x'` equals the number of clean residual graphs for `D` times
`n d - 4 |E(D)|`. This normalizes the neighbouring residual profiles obtained by deleting a
prescribed edge, with `D` fixed. -/
theorem mckayWormaldCleanResidualGraphEdgeDeleted_orderedEdge_incidence
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
        Fintype.card
          (mckayWormaldCleanResidualGraphEdgeDeleted
            (d := d) D e.1.1 e.1.2) =
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (n * d - 4 * D.edgeFinset.card) := by
  let A :=
    Σ e : {e : Fin n × Fin n // e.1 ≠ e.2},
      mckayWormaldCleanResidualGraphEdgeDeleted
        (d := d) D e.1.1 e.1.2
  let B :=
    Σ e : {e : Fin n × Fin n // e.1 ≠ e.2},
      mckayWormaldCleanResidualGraphWithEdge
        (d := d) D e.1.1 e.1.2
  let eAB : A ≃ B :=
    { toFun := fun z =>
        ⟨z.1, (mckayWormaldCleanResidualGraph_edgeCompletionEquiv
          D z.1.1.1 z.1.1.2 z.1.2).symm z.2⟩
      invFun := fun z =>
        ⟨z.1, (mckayWormaldCleanResidualGraph_edgeCompletionEquiv
          D z.1.1.1 z.1.1.2 z.1.2) z.2⟩
      left_inv := by
        rintro ⟨e, T⟩
        simp
      right_inv := by
        rintro ⟨e, S⟩
        simp }
  have hcardA :
      Fintype.card A =
        ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphEdgeDeleted
              (d := d) D e.1.1 e.1.2) := by
    rw [Fintype.card_sigma]
  have hcardB :
      Fintype.card B =
        ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2) := by
    rw [Fintype.card_sigma]
  let C :=
    Σ e : Fin n × Fin n,
      mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2
  let D' :=
    Σ e : {e : Fin n × Fin n // e.1 ≠ e.2},
      mckayWormaldCleanResidualGraphWithEdge
        (d := d) D e.1.1 e.1.2
  let eCD : C ≃ D' :=
    { toFun := fun z =>
        ⟨⟨z.1, by
          intro h
          exact z.2.1.1.loopless.irrefl z.1.1
            (by simpa [h] using z.2.2)⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := by
        rintro ⟨e, S⟩
        rfl
      right_inv := by
        rintro ⟨e, S⟩
        rfl }
  have hcardC :
      Fintype.card C =
        ∑ e : Fin n × Fin n,
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) := by
    rw [Fintype.card_sigma]
  have hcardD :
      Fintype.card D' =
        ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2) := by
    rw [Fintype.card_sigma]
  calc
    ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
        Fintype.card
          (mckayWormaldCleanResidualGraphEdgeDeleted
            (d := d) D e.1.1 e.1.2) =
        Fintype.card A := hcardA.symm
    _ = Fintype.card B := Fintype.card_congr eAB
    _ = ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2) := hcardB
    _ = Fintype.card D' := hcardD.symm
    _ = Fintype.card C := Fintype.card_congr eCD.symm
    _ = ∑ e : Fin n × Fin n,
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge (d := d) D e.1 e.2) := hcardC
    _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          (n * d - 4 * D.edgeFinset.card) :=
      mckayWormaldCleanResidualGraph_orderedEdge_incidence D

/-- A residual graph `T` with the profile lowered at `x ≠ x'` satisfies
`2 |E(T)| + 4 |E(D)| + 2 = n d`: deleting the edge removes two half-edges. This gives the
total-edge parameter of the neighbouring profile in the McKay--Wormald ratio. -/
theorem mckayWormaldCleanResidualGraphEdgeDeleted_total_edges
    {n d : ℕ} (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x')
    (T : mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x') :
    2 * T.1.edgeFinset.card + 4 * D.edgeFinset.card + 2 = n * d := by
  have hsum :
      (∑ v : Fin n, (if v = x then 1 else if v = x' then 1 else 0)) = 2 := by
    have hsum₁ :
        (∑ v : Fin n, if v = x then 1 else 0) = 1 := by
      simp
    have hsum₂ :
        (∑ v : Fin n, if v = x' then 1 else 0) = 1 := by
      simp
    have hsplit :
        (∑ v : Fin n, (if v = x then 1 else if v = x' then 1 else 0)) =
          (∑ v : Fin n, if v = x then 1 else 0) +
            ∑ v : Fin n, if v = x' then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hvx : v = x
      · subst v
        simp [hne]
      · by_cases hvx' : v = x'
        · subst v
          simp [Ne.symm hne]
        · simp [hvx, hvx']
    rw [hsplit, hsum₁, hsum₂]
  have hprofile :
      (∑ v : Fin n, T.1.degree v) + 2 * (∑ v : Fin n, D.degree v) + 2 =
        n * d := by
    calc
      (∑ v : Fin n, T.1.degree v) + 2 * (∑ v : Fin n, D.degree v) + 2 =
          ∑ v : Fin n, (T.1.degree v + 2 * D.degree v +
            (if v = x then 1 else if v = x' then 1 else 0)) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum]
              rw [Finset.mul_sum]
      _ = ∑ _v : Fin n, d := by
        apply Finset.sum_congr rfl
        intro v hv
        simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using
          T.2.2.2.2 v
      _ = n * d := by simp
  have hT := T.1.sum_degrees_eq_twice_card_edges
  have hD := D.sum_degrees_eq_twice_card_edges
  omega

end
end
end Games.FeigeKilian
