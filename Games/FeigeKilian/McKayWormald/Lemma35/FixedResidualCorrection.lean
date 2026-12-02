import Games.FeigeKilian.McKayWormald.Lemma35.FixedResidualRatio

/-!
# McKay--Wormald: the fixed-residual signed correction at uniform scale

This file derives the finite mass and product side conditions of the fixed-residual four-ratio
factorization from one uniform scale bound, and then applies the signed correction estimate
without converting the correction to an unsigned pointwise majorant.  The positive-fibre
hypotheses remain explicit: nonemptiness of the numerator fibre is a separate switching argument,
used for the `X(R)` aggregate.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The fixed-residual factorization has the paper's `O(Γ/M)` correction under its uniform
small-scale hypotheses.  The first fibre is the numerator `R + xx'`; the second is the
denominator `R + vw`, so the orientation matches the aggregate in Lemma 3.5. -/
theorem mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvwlt : v < w) (hxxlt : x < x')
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
    (hmass :
      2 * (2 * R.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let G := (R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w
    let Gamma := mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport G) (fun _ : Fin n => d)
    let A₁ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph x x') (fun _ : Fin n => d)
    let A₂ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph v w) (fun _ : Fin n => d)
    let B₁ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph (R ⊔ SimpleGraph.edge x x'))
      (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
      (fun _ : Fin n => d)
    let B₂ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph (R ⊔ SimpleGraph.edge v w))
      (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
      (fun _ : Fin n => d)
    ∃ e₁ e₂ f₁ f₂ : ℝ,
      (Fintype.card
          (mckayWormaldDoubleLinkFiber i
            (R ⊔ SimpleGraph.edge x x')) : ℝ) /
          (Fintype.card
            (mckayWormaldDoubleLinkFiber i
              (R ⊔ SimpleGraph.edge v w)) : ℝ) =
        (A₁ * (1 + e₁) * (1 + B₁ * (1 + f₁))) /
          (A₂ * (1 + e₂) * (1 + B₂ * (1 + f₂))) ∧
      |e₁| ≤ 8 * (Gamma : ℝ) / M ∧
      |e₂| ≤ 8 * (Gamma : ℝ) / M ∧
      |f₁| ≤ 4 * (Gamma : ℝ) / M ∧
      |f₂| ≤ 4 * (Gamma : ℝ) / M ∧
      |((1 + e₁) * (1 + B₁ * (1 + f₁))) /
          ((1 + e₂) * (1 + B₂ * (1 + f₂))) - 1| ≤
        80 * (Gamma : ℝ) / M := by
  let D₁ := R ⊔ SimpleGraph.edge x x'
  let D₂ := R ⊔ SimpleGraph.edge v w
  let G₁ := D₁ ⊔ SimpleGraph.edge v w
  let G₂ := D₂ ⊔ SimpleGraph.edge x x'
  let k : Fin n → ℕ := fun _ => d
  let Gamma := mckayWormaldLoopUpperCollisionScale
    (mckayWormaldLoopedSimpleGraphSupport G₁) k
  have hG : G₁ = G₂ := by
    ext u z
    simp [G₁, G₂, D₁, D₂, SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  have hcardD₁ : D₁.edgeFinset.card = R.edgeFinset.card + 1 := by
    dsimp [D₁]
    exact SimpleGraph.card_edgeFinset_sup_edge R hRxx (ne_of_lt hxxlt)
  have hcardD₂ : D₂.edgeFinset.card = R.edgeFinset.card + 1 := by
    dsimp [D₂]
    exact SimpleGraph.card_edgeFinset_sup_edge R hRvw (ne_of_lt hvwlt)
  have hGamma₂ :
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G₂) k = Gamma := by
    dsimp [Gamma]
    rw [← hG]
  have hmass' : 2 * (2 * R.edgeFinset.card + 2 * Gamma + 3) ≤ M := by
    simpa [Gamma, G₁, D₁, k] using hmass
  have hsmall' : 16 * Gamma ≤ M := by
    simpa [Gamma, G₁, D₁, k] using hsmall
  have hdelta₁ :
      mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport G₁) k ≤ Gamma + 1 := by
    simpa [Gamma] using
      (mckayWormaldCloseSwitchingDeltaPrime_le_loopUpperCollisionScale_add_one
        (mckayWormaldLoopedSimpleGraphSupport G₁) k)
  have hdelta₂ :
      mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport G₂) k ≤ Gamma + 1 := by
    rw [← hG]
    exact hdelta₁
  have hglobal₁ :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D₁) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport G₁) k < M := by
    calc
      _ = 2 * (R.edgeFinset.card + 1) +
          mckayWormaldCloseSwitchingDeltaPrime
            (mckayWormaldLoopedSimpleGraphSupport G₁) k := by
            rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
            dsimp [D₁]
            have hcard :
                Nat.card (R ⊔ SimpleGraph.edge x x').edgeSet =
                  Nat.card R.edgeSet + 1 := by
              simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using
                (SimpleGraph.card_edgeFinset_sup_edge R hRxx (ne_of_lt hxxlt))
            simp only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card]
            rw [hcard]
      _ ≤ 2 * (R.edgeFinset.card + 1) + (Gamma + 1) := by
        exact Nat.add_le_add_left hdelta₁ _
      _ < M := by omega
  have hglobal₂ :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph D₂) +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport G₂) k < M := by
    calc
      _ = 2 * (R.edgeFinset.card + 1) +
          mckayWormaldCloseSwitchingDeltaPrime
            (mckayWormaldLoopedSimpleGraphSupport G₂) k := by
            rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
            dsimp [D₂]
            have hcard :
                Nat.card (R ⊔ SimpleGraph.edge v w).edgeSet =
                  Nat.card R.edgeSet + 1 := by
              simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using
                (SimpleGraph.card_edgeFinset_sup_edge R hRvw (ne_of_lt hvwlt))
            simp only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card]
            rw [hcard]
      _ ≤ 2 * (R.edgeFinset.card + 1) + (Gamma + 1) := by
        exact Nat.add_le_add_left hdelta₂ _
      _ < M := by omega
  have hglobalCommon :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) + 2 +
        mckayWormaldCloseSwitchingDeltaPrime
          (mckayWormaldLoopedSimpleGraphSupport G₁) k < M := by
    rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq]
    calc
      2 * R.edgeFinset.card + 2 +
          mckayWormaldCloseSwitchingDeltaPrime
            (mckayWormaldLoopedSimpleGraphSupport G₁) k
          ≤ 2 * R.edgeFinset.card + 2 + (Gamma + 1) := by
            exact Nat.add_le_add_left hdelta₁ _
      _ < M := by omega
  have hmassProfile₁ :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) + Gamma +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x')) ≤ M := by
    rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
      mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two x x' (ne_of_lt hxxlt)]
    omega
  have hproductProfile₁ :
      2 * Gamma * mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x') ≤ M := by
    rw [mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two x x' (ne_of_lt hxxlt)]
    omega
  have hmassProfile₂ :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) + Gamma +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph v w)) ≤ M := by
    rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
      mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two v w (ne_of_lt hvwlt)]
    omega
  have hproductProfile₂ :
      2 * Gamma * mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph v w) ≤ M := by
    rw [mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two v w (ne_of_lt hvwlt)]
    omega
  have hcardEdge₁ :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one v w (ne_of_lt hvwlt)
  have hcardEdge₂ :=
    mckayWormaldLemma35_simpleEdge_canonical_card_eq_one x x' (ne_of_lt hxxlt)
  have hmassOptional₁ :
      2 * (2 * D₁.edgeFinset.card + Gamma +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card) ≤ M := by
    rw [hcardD₁, hcardEdge₁]
    omega
  have hproductOptional₁ :
      2 * Gamma *
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge v w)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))).card ≤ M := by
    rw [hcardEdge₁]
    omega
  have hmassOptional₂ :
      2 * (2 * D₂.edgeFinset.card +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G₂) k +
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card) ≤ M := by
    rw [hcardD₂, hcardEdge₂, hGamma₂]
    omega
  have hproductOptional₂ :
      2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport G₂) k *
        (@SimpleGraph.edgeFinset (Fin n) (SimpleGraph.edge x x')
          (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
            Sym2.instFintype
            (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))).card ≤ M := by
    rw [hcardEdge₂, hGamma₂]
    omega
  obtain ⟨e₁, e₂, f₁, f₂, hfactor, he₁, he₂, hf₁, hf₂, hB₁, hB₁le,
      hB₂, hB₂le⟩ :=
    mckayWormaldLemma35_fixedResidual_ratio_factorization
      i R x x' v w hxxlt (ne_of_lt hvwlt)
      hRxx hRvw hD2vw hD1xx hiell hidouble2 hidouble1 hit hfiber2 hfiber1 hM
      hport hg hglobal₁ hglobal₂ hglobalCommon hmassProfile₁ hproductProfile₁
      hmassProfile₂ hproductProfile₂ hmassOptional₁ hproductOptional₁
      hmassOptional₂ hproductOptional₂
  let B₁ : ℝ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph D₁)
    (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w)) k
  let B₂ : ℝ := mckayWormaldGraphClassRatioMainTerm
    (mckayWormaldDoubleProfileMultigraph D₂)
    (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x')) k
  have hGammaReal : 0 ≤ (Gamma : ℝ) := Nat.cast_nonneg _
  have hMReal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsmallReal : 16 * (Gamma : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hsmall'
  have he₁' : |e₁| ≤ 8 * (Gamma : ℝ) / M := by
    calc
      |e₁| ≤ 4 * ((Gamma : ℝ) * 2) / M := by
        simpa [Gamma, G₁, D₁, k] using he₁
      _ = 8 * (Gamma : ℝ) / M := by ring
  have he₂' : |e₂| ≤ 8 * (Gamma : ℝ) / M := by
    calc
      |e₂| ≤ 4 * ((Gamma : ℝ) * 2) / M := by
        simpa [Gamma, G₁, D₁, k] using he₂
      _ = 8 * (Gamma : ℝ) / M := by ring
  have htop₁ :
      (mckayWormaldSimpleGraphSubgraph_top (SimpleGraph.edge v w)).1.edgeFinset.card = 1 := by
    have hgraph :
        (mckayWormaldSimpleGraphSubgraph_top (SimpleGraph.edge v w)).1 =
          SimpleGraph.edge v w := by
      rfl
    rw [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card, hgraph]
    have hc := mckayWormaldLemma35_simpleEdge_canonical_card_eq_one v w
      (ne_of_lt hvwlt)
    rw [@SimpleGraph.edgeFinset_card (Fin n) (SimpleGraph.edge v w)
      (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
        Sym2.instFintype
        (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b)))] at hc
    calc
      Nat.card (SimpleGraph.edge v w).edgeSet =
          @Fintype.card (SimpleGraph.edge v w).edgeSet
            (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge v w)
              Sym2.instFintype
              (fun a b => propDecidable ((SimpleGraph.edge v w).Adj a b))) :=
        (Fintype.card_eq_nat_card).symm
      _ = 1 := hc
  have htop₂ :
      (mckayWormaldSimpleGraphSubgraph_top (SimpleGraph.edge x x')).1.edgeFinset.card = 1 := by
    have hgraph :
        (mckayWormaldSimpleGraphSubgraph_top (SimpleGraph.edge x x')).1 =
          SimpleGraph.edge x x' := by
      rfl
    rw [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card, hgraph]
    have hc := mckayWormaldLemma35_simpleEdge_canonical_card_eq_one x x'
      (ne_of_lt hxxlt)
    rw [@SimpleGraph.edgeFinset_card (Fin n) (SimpleGraph.edge x x')
      (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
        Sym2.instFintype
        (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b)))] at hc
    calc
      Nat.card (SimpleGraph.edge x x').edgeSet =
          @Fintype.card (SimpleGraph.edge x x').edgeSet
            (@SimpleGraph.fintypeEdgeSet (Fin n) (SimpleGraph.edge x x')
              Sym2.instFintype
              (fun a b => propDecidable ((SimpleGraph.edge x x').Adj a b))) :=
        (Fintype.card_eq_nat_card).symm
      _ = 1 := hc
  have hf₁raw := hf₁
  have hf₂raw := hf₂
  rw [htop₁] at hf₁raw
  rw [htop₂] at hf₂raw
  have hf₁' : |f₁| ≤ 4 * (Gamma : ℝ) / M := by
    simpa [Gamma, G₁, D₁, k, mul_assoc, mul_comm, mul_left_comm] using hf₁raw
  have hf₂' : |f₂| ≤ 4 * (Gamma : ℝ) / M := by
    simpa [Gamma, G₁, D₁, k, mul_assoc, mul_comm, mul_left_comm] using hf₂raw
  have hB₁' : 0 ≤ B₁ := by
    simpa [B₁, D₁, k] using hB₁
  have hB₂' : 0 ≤ B₂ := by
    simpa [B₂, D₂, k] using hB₂
  have hB₁le' : B₁ ≤ (Gamma : ℝ) / M := by
    simpa [B₁, D₁, G₁, Gamma, k] using hB₁le
  have hB₂le' : B₂ ≤ (Gamma : ℝ) / M := by
    have hB₂le'' := hB₂le
    rw [hGamma₂] at hB₂le''
    simpa [B₂, D₂, G₂, Gamma, k] using hB₂le''
  have hcorr :=
    mckayWormaldLemma35_fixedResidual_correction_sub_one_le_of_uniform_scale
      hMReal hGammaReal hsmallReal hB₁' hB₂' hB₁le' hB₂le'
      he₁' he₂' hf₁' hf₂'
  dsimp only
  refine ⟨e₁, e₂, f₁, f₂, ?_, he₁', he₂', hf₁', hf₂', ?_⟩
  · simpa only [D₁, D₂, k] using hfactor
  · change
      |((1 + e₁) * (1 + B₁ * (1 + f₁))) /
          ((1 + e₂) * (1 + B₂ * (1 + f₂))) - 1| ≤
        80 * (Gamma : ℝ) / M
    exact hcorr

/-- The fixed-residual correction is independent of the orientation of the denominator edge.
The residual graph remains the same raw graph; only the edge representation is transported. -/
theorem mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass_ne
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvw : v ≠ w) (hxxlt : x < x')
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
    (hmass :
      2 * (2 * R.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmall :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w))
          (fun _ : Fin n => d) ≤ M) :
    let G := (R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w
    let Gamma := mckayWormaldLoopUpperCollisionScale
      (mckayWormaldLoopedSimpleGraphSupport G) (fun _ : Fin n => d)
    let A₁ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph x x') (fun _ : Fin n => d)
    let A₂ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph v w) (fun _ : Fin n => d)
    let B₁ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph (R ⊔ SimpleGraph.edge x x'))
      (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge v w))
      (fun _ : Fin n => d)
    let B₂ := mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph (R ⊔ SimpleGraph.edge v w))
      (mckayWormaldSimpleGraphMultigraph (SimpleGraph.edge x x'))
      (fun _ : Fin n => d)
    ∃ e₁ e₂ f₁ f₂ : ℝ,
      (Fintype.card
          (mckayWormaldDoubleLinkFiber i
            (R ⊔ SimpleGraph.edge x x')) : ℝ) /
          (Fintype.card
            (mckayWormaldDoubleLinkFiber i
              (R ⊔ SimpleGraph.edge v w)) : ℝ) =
        (A₁ * (1 + e₁) * (1 + B₁ * (1 + f₁))) /
          (A₂ * (1 + e₂) * (1 + B₂ * (1 + f₂))) ∧
      |e₁| ≤ 8 * (Gamma : ℝ) / M ∧
      |e₂| ≤ 8 * (Gamma : ℝ) / M ∧
      |f₁| ≤ 4 * (Gamma : ℝ) / M ∧
      |f₂| ≤ 4 * (Gamma : ℝ) / M ∧
      |((1 + e₁) * (1 + B₁ * (1 + f₁))) /
          ((1 + e₂) * (1 + B₂ * (1 + f₂))) - 1| ≤
        80 * (Gamma : ℝ) / M := by
  rcases lt_or_gt_of_ne hvw with hvwlt | hwvlt
  · exact mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass
      i R v w x x' hvwlt hxxlt hRvw hRxx hD1xx hD2vw hiell hidouble1 hidouble2
      hit hfiber1 hfiber2 hM hport hg hmass hsmall
  · have hRwv : ¬ R.Adj w v := by
      intro h
      exact hRvw ((R.adj_comm w v).mp h)
    have hedge : SimpleGraph.edge w v = SimpleGraph.edge v w :=
      SimpleGraph.edge_comm w v
    have hgraph : R ⊔ SimpleGraph.edge w v = R ⊔ SimpleGraph.edge v w := by
      rw [hedge]
    have hcommon :
        ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge w v) =
          ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge v w) := by
      rw [hedge]
    have hD1xx' : ¬ (R ⊔ SimpleGraph.edge w v).Adj x x' := by
      simpa only [hgraph] using hD1xx
    have hD2wv : ¬ (R ⊔ SimpleGraph.edge x x').Adj w v := by
      intro h
      exact hD2vw ((R ⊔ SimpleGraph.edge x x').adj_comm w v |>.mp h)
    have hidouble1' : (i.2.1.1 : ℕ) =
        (R ⊔ SimpleGraph.edge w v).edgeFinset.card := by
      have hcard :
          (R ⊔ SimpleGraph.edge w v).edgeFinset.card =
            (R ⊔ SimpleGraph.edge v w).edgeFinset.card := by
        simp only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card]
        rw [hgraph]
      rw [hcard]
      exact hidouble1
    have hfiber1' : 0 < Fintype.card
        (mckayWormaldDoubleLinkFiber i (R ⊔ SimpleGraph.edge w v)) := by
      rw [hgraph]
      exact hfiber1
    have hDoubleEdge : mckayWormaldDoubleEdgeMultigraph w v =
        mckayWormaldDoubleEdgeMultigraph v w := by
      have hm :
          (mckayWormaldDoubleEdgeMultigraph w v).multiplicity =
            (mckayWormaldDoubleEdgeMultigraph v w).multiplicity := by
        funext u z
        simp [mckayWormaldDoubleEdgeMultigraph, or_comm]
      cases h₁ : mckayWormaldDoubleEdgeMultigraph w v with
      | mk m h =>
        cases h₂ : mckayWormaldDoubleEdgeMultigraph v w with
        | mk m' h' =>
          rw [h₁, h₂] at hm
          cases hm
          rfl
    have hmass' :
        2 * (2 * R.edgeFinset.card +
          2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge w v))
            (fun _ : Fin n => d) + 3) ≤ M := by
      simpa only [hcommon] using hmass
    have hsmall' :
        16 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R ⊔ SimpleGraph.edge x x') ⊔ SimpleGraph.edge w v))
            (fun _ : Fin n => d) ≤ M := by
      simpa only [hcommon] using hsmall
    have hresult :=
      mckayWormaldLemma35_fixedResidual_signedCorrection_bound_of_mass
        i R w v x x' hwvlt hxxlt hRwv hRxx hD1xx' hD2wv hiell hidouble1'
        hidouble2 hit hfiber1' hfiber2 hM hport hg hmass' hsmall'
    simpa only [hedge, hgraph, hcommon, hDoubleEdge] using hresult

end
end
end Games.FeigeKilian
