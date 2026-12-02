import Games.FeigeKilian.McKayWormald.Lemma35.CommonSupportPartition
import Games.FeigeKilian.McKayWormald.Lemma35.SignedCombination
import Games.FeigeKilian.McKayWormald.Lemma35.XAggregate

/-!
# McKay--Wormald: fixed-residual ratio for Lemma 3.5

For a fixed residual graph `R`, the two marked extensions are compared by retaining the
common class with doubled profile `2R`.  Each fibre is first partitioned according to the
optional edge, then the two doubled-profile ratios and the two optional-edge ratios are
combined with their signed relative errors.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The four-ratio factorization at the fixed-residual level. -/
theorem mckayWormaldLemma35_fixedResidual_ratio_factorization
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvwlt : v < w) (hxx : x ≠ x')
    (hRvw : ¬ R.Adj v w) (hRxx : ¬ R.Adj x x')
    (hD1xx : ¬ (R ⊔ SimpleGraph.edge v w).Adj x x')
    (hD2vw : ¬ (R ⊔ SimpleGraph.edge x x').Adj v w)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble1 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hidouble2 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber1 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R ⊔ SimpleGraph.edge v w)))
    (hfiber2 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R ⊔ SimpleGraph.edge x x')))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hglobal1 :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge v w)) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) < M)
    (hglobal2 :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge x x')) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) < M)
    (hglobalCommon :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) + 2 +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) < M)
    (hmassProfile1 :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph v w)) ≤ M)
    (hproductProfile1 :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph v w) ≤ M)
    (hmassProfile2 :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x')) ≤ M)
    (hproductProfile2 :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x') ≤ M)
    (hmassOptional1 :
      2 * (2 * (R ⊔ SimpleGraph.edge v w).edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M)
    (hproductOptional1 :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) *
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card ≤ M)
    (hmassOptional2 :
      2 * (2 * (R ⊔ SimpleGraph.edge x x').edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M)
    (hproductOptional2 :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) *
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card ≤ M) :
    ∃ e₁ e₂ f₁ f₂ : ℝ,
      (Fintype.card
          (mckayWormaldDoubleLinkFiber i
            (R ⊔ SimpleGraph.edge v w)) : ℝ) /
          (Fintype.card
            (mckayWormaldDoubleLinkFiber i
              (R ⊔ SimpleGraph.edge x x')) : ℝ) =
        (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R)
            (mckayWormaldDoubleEdgeMultigraph v w)
            (fun _ : Fin n => d) * (1 + e₁) *
          (1 + mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph
              (R ⊔ SimpleGraph.edge v w))
            (mckayWormaldSimpleGraphMultigraph
              (SimpleGraph.edge x x'))
            (fun _ : Fin n => d) * (1 + f₁))) /
        (mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R)
            (mckayWormaldDoubleEdgeMultigraph x x')
            (fun _ : Fin n => d) * (1 + e₂) *
          (1 + mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph
              (R ⊔ SimpleGraph.edge x x'))
            (mckayWormaldSimpleGraphMultigraph
              (SimpleGraph.edge v w))
            (fun _ : Fin n => d) * (1 + f₂))) ∧
      |e₁| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) : ℝ) * 2) / M ∧
      |e₂| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) : ℝ) * 2) / M ∧
      |f₁| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldSimpleGraphSubgraph_top
          (SimpleGraph.edge x x')).1.edgeFinset.card : ℝ)) / M ∧
      |f₂| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) : ℝ) *
        ((mckayWormaldSimpleGraphSubgraph_top
          (SimpleGraph.edge v w)).1.edgeFinset.card : ℝ)) / M ∧
      0 ≤ mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph
          (R ⊔ SimpleGraph.edge v w))
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
        (fun _ : Fin n => d) ∧
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge v w))
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
          (fun _ : Fin n => d) ≤
        (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge x x'))
          (fun _ : Fin n => d) : ℝ) / M ∧
      0 ≤ mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph
          (R ⊔ SimpleGraph.edge x x'))
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
        (fun _ : Fin n => d) ∧
      mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldDoubleProfileMultigraph
            (R ⊔ SimpleGraph.edge x x'))
          (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤
        (mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) : ℝ) / M := by
  let D1 := R ⊔ SimpleGraph.edge v w
  let D2 := R ⊔ SimpleGraph.edge x x'
  let G1 := D1 ⊔ SimpleGraph.edge x x'
  let G2 := D2 ⊔ SimpleGraph.edge v w
  let L := mckayWormaldLoopedSimpleGraphSupport G1
  let k : Fin n → ℕ := fun _ => d
  have hG : G1 = G2 := by
    ext u z
    simp [G1, G2, D1, D2, SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  have hL : mckayWormaldLoopedSimpleGraphSupport G2 = L := by
    dsimp [L]
    exact congrArg mckayWormaldLoopedSimpleGraphSupport hG.symm
  have hRsub : ∀ ⦃u z : Fin n⦄, R.Adj u z → G1.Adj u z := by
    intro u z huz
    rw [SimpleGraph.sup_adj]
    exact Or.inl (by
      rw [SimpleGraph.sup_adj]
      exact Or.inl huz)
  have hGvw : G1.Adj v w := by
    change (R ⊔ SimpleGraph.edge v w ⊔ SimpleGraph.edge x x').Adj v w
    rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj]
    exact Or.inl (Or.inr ((SimpleGraph.edge_adj v w v w).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, ne_of_lt hvwlt⟩))
  have hGxx : G1.Adj x x' := by
    rw [SimpleGraph.sup_adj]
    exact Or.inr ((SimpleGraph.edge_adj x x' x x').mpr
      ⟨Or.inl ⟨rfl, rfl⟩, hxx⟩)
  have hRsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldDoubleProfileMultigraph R) L := by
    simpa [L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        R G1 hRsub)
  have hLedge : L.Adj v w := by
    change v = w ∨ G1.Adj v w
    exact Or.inr hGvw
  have ha0' := mckayWormaldLemma35_optionalEdge_base_card_pos_of_fiber_card_pos
    i D1 x x' hiell (by simpa [D1] using hidouble1) hit hxx hD1xx
    hport hg (by simpa [D1, G1, L, k] using hglobal1) hfiber1
  have ha0 : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph D1) k) := by
    simpa [D1, G1, L, k] using ha0'
  have hb0' := mckayWormaldLemma35_optionalEdge_base_card_pos_of_fiber_card_pos
    i D2 v w hiell (by simpa [D2] using hidouble2) hit
    (ne_of_lt hvwlt) hD2vw hport hg
    (by simpa [D2, G2, k] using hglobal2) hfiber2
  have hb0G2 := hb0'
  rw [hL] at hb0'
  have hb0 : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph D2) k) := by
    simpa [D2, k] using hb0'
  have hc := mckayWormaldLemma35_commonBase_card_pos_of_doubleProfile_target
    L R v w k hvwlt (ne_of_lt hvwlt) hRvw hRsupport hLedge hport hg
    (by simpa [L] using
      (mckayWormaldLoopedSupEdge_supportDegreeMaximum_ge_three D1 x x' hxx))
    (by simpa [L, k] using hglobalCommon) ha0
  have hc' : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph R) k) := hc
  obtain ⟨e₁, he₁, hbe₁⟩ :=
    mckayWormaldLemma35_doubleProfileRatio_exists_relativeError
      R G1 v w (ne_of_lt hvwlt) hRvw hRsub hGvw hc' hM
      (by simpa [G1, L, k] using hmassProfile1)
      (by simpa [G1, L, k] using hproductProfile1) hport hg
  obtain ⟨e₂, he₂, hbe₂⟩ :=
    mckayWormaldLemma35_doubleProfileRatio_exists_relativeError
      R G1 x x' hxx hRxx hRsub hGxx hc' hM
      (by simpa [G1, L, k] using hmassProfile2)
      (by simpa [G1, L, k] using hproductProfile2) hport hg
  obtain ⟨f₁, hf₁, hbf₁⟩ :=
    mckayWormald_fixedD_graphClassRatio_exists_relativeError_of_mass
      (R ⊔ SimpleGraph.edge v w) (SimpleGraph.edge x x')
      (mckayWormaldSimpleGraphSubgraph_top (SimpleGraph.edge x x'))
      (by simpa [D1, G1, L, k] using ha0) hM
      (by simpa [D1, G1, L, k] using hmassOptional1)
      (by simpa [D1, G1, L, k] using hproductOptional1) hport hg
  obtain ⟨f₂, hf₂, hbf₂⟩ :=
    mckayWormald_fixedD_graphClassRatio_exists_relativeError_of_mass
      (R ⊔ SimpleGraph.edge x x') (SimpleGraph.edge v w)
      (mckayWormaldSimpleGraphSubgraph_top (SimpleGraph.edge v w))
      (by simpa [D2, G2, k] using hb0G2) hM
      (by simpa [D2, G2, k] using hmassOptional2)
      (by simpa [D2, G2, k] using hproductOptional2) hport hg
  rw [hL] at hf₂ hbf₂
  have hpart := mckayWormaldLemma35_commonSupport_partition
    i R v w x x' (ne_of_lt hvwlt) hxx hD1xx hD2vw hiell
    (by simpa [D1] using hidouble1) (by simpa [D2] using hidouble2) hit
  let a := Fintype.card (mckayWormaldDoubleLinkFiber i D1)
  let b := Fintype.card (mckayWormaldDoubleLinkFiber i D2)
  let a₀ := Fintype.card
    (mckayWormaldGraphClass L (mckayWormaldDoubleProfileMultigraph D1) k)
  let a₁ := Fintype.card
    (mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D1)
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))) k)
  let b₀ := Fintype.card
    (mckayWormaldGraphClass L (mckayWormaldDoubleProfileMultigraph D2) k)
  let b₁ := Fintype.card
    (mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D2)
        (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))) k)
  let c := Fintype.card
    (mckayWormaldGraphClass L (mckayWormaldDoubleProfileMultigraph R) k)
  let A₁ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph R)
    (mckayWormaldDoubleEdgeMultigraph v w) k
  let A₂ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph R)
    (mckayWormaldDoubleEdgeMultigraph x x') k
  let B₁ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph D1)
    (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x')) k
  let B₂ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph D2)
    (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w)) k
  have hpartA : a = a₀ + a₁ := by
    simpa [a, a₀, a₁, D1, G1, L, k] using hpart.1
  have hpartB : b = b₀ + b₁ := by
    simpa [b, b₀, b₁, D2, G1, L, k] using hpart.2
  have hbaseA : (a₀ : ℝ) / c = A₁ * (1 + e₁) := by
    simpa only [a₀, c, A₁] using he₁
  have hbaseB : (b₀ : ℝ) / c = A₂ * (1 + e₂) := by
    simpa only [b₀, c, A₂] using he₂
  have hoptionalA : (a₁ : ℝ) / a₀ = B₁ * (1 + f₁) := by
    dsimp [a₁, a₀, B₁, D1, G1, L, k]
    exact hf₁
  have hoptionalB : (b₁ : ℝ) / b₀ = B₂ * (1 + f₂) := by
    dsimp [b₁, b₀, B₂, D2, G1, G2, L, k]
    exact hf₂
  have hfactor := mckayWormaldLemma35_combine_signed_relativeErrors
    (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (a := a) (b := b) (c := c) (A₁ := A₁) (A₂ := A₂)
    (B₁ := B₁) (B₂ := B₂) (e₁ := e₁) (e₂ := e₂)
    (f₁ := f₁) (f₂ := f₂)
    hc' (by simpa [a₀] using ha0) (by simpa [b₀] using hb0)
    (by simpa [b] using hfiber2) hpartA hpartB hbaseA hbaseB
    hoptionalA hoptionalB
  have hGamma1 :
      mckayWormaldDegreeMaximum k ^ 2 ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G1) k := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hGamma2 :
      mckayWormaldDegreeMaximum k ^ 2 ≤
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G2) k := by
    unfold mckayWormaldLoopUpperCollisionScale
    omega
  have hoptionalBounds :=
    mckayWormaldLemma35_fixedResidual_optionalMainTerm_nonneg_le
      D1 D2 v w x x' hvwlt hxx hD1xx hD2vw hM hport
      (by simpa [D1, G1, k] using hmassOptional1)
      (by simpa [D2, G2, k] using hmassOptional2)
      (by simpa [k] using hGamma1) (by simpa [k] using hGamma2)
  refine ⟨e₁, e₂, f₁, f₂, ?_, hbe₁, hbe₂, hbf₁, hbf₂, ?_⟩
  exact hfactor
  simpa [D1, D2, G1, G2, k] using hoptionalBounds

end
end
end Games.FeigeKilian
