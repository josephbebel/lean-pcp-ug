import Games.FeigeKilian.McKayWormald.Lemma35.DoubleProfileRatio
import Games.FeigeKilian.McKayWormald.Lemma35.MainTerm

/-!
# McKay--Wormald: positivity of target fibres

In the proof of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree sequence of graphs
with degrees `o(n^(1/2))`*), the fixed-residual correction compares the fibres over `R + vw` and
`R + xx'` and needs both to be nonempty. Write `d - 2 deg_R(y)` for the number of residual ports
of a vertex `y` (ports not used by the double links of `R`). This file shows that when `x` and `x'`
both have at least two residual ports, a nonempty fibre over `R + vw` forces a nonempty fibre over
`R + xx'`, via the ratio of doubled-profile graph classes. When one of them has fewer than two
residual ports, the fibre over `R + xx'` and the corresponding main term are both zero
(`mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity`); this case is handled separately
when summing over `X(R)`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The doubled-edge main term for adding the edge `xx'` (with `x < x'`) to the doubled profile of
`R` is positive when `x` and `x'` both have at least two residual ports. The hypothesis
`2|E(R)| + 2 ≤ M` only makes the common falling-factorial denominator positive. -/
theorem mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
    {n d M : ℕ}
    (R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hxxlt : x < x') (hRxx : ¬ R.Adj x x')
    (hqx : 2 ≤ d - 2 * R.degree x)
    (hqx' : 2 ≤ d - 2 * R.degree x')
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hscale : 2 * R.edgeFinset.card + 2 ≤ M) :
    0 < mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph x x')
      (fun _ : Fin n => d) := by
  have hport' := hport
  simp [mckayWormaldPort] at hport'
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hsumEq : (∑ _v : Fin n, d) / 2 = M := by
    rw [hsum, hport']
    omega
  rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
    R x x' (ne_of_lt hxxlt) hRxx]
  rw [hsumEq]
  have hqx1 : 0 < d - 2 * R.degree x := by omega
  have hqx'1 : 0 < d - 2 * R.degree x' := by omega
  have hden0 : 0 < M - 2 * R.edgeFinset.card := by omega
  have hden1 : 0 < M - 2 * R.edgeFinset.card - 1 := by omega
  have hqxf : 0 < (((d - 2 * R.degree x : ℕ) : ℝ)) := by
    exact_mod_cast hqx1
  have hqxf1 : 0 < ((((d - 2 * R.degree x : ℕ) - 1 : ℕ) : ℝ)) := by
    exact_mod_cast (show 0 < (d - 2 * R.degree x) - 1 by omega)
  have hqx'f : 0 < (((d - 2 * R.degree x' : ℕ) : ℝ)) := by
    exact_mod_cast hqx'1
  have hqx'f1 : 0 < ((((d - 2 * R.degree x' : ℕ) - 1 : ℕ) : ℝ)) := by
    exact_mod_cast (show 0 < (d - 2 * R.degree x') - 1 by omega)
  have hdenf : 0 < (((M - 2 * R.edgeFinset.card : ℕ) : ℝ)) := by
    exact_mod_cast hden0
  have hdenf1 : 0 < ((((M - 2 * R.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ)) := by
    exact_mod_cast hden1
  positivity

/-- The version of `mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity` for an edge `vw`
with `v ≠ w` in either order. -/
theorem mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity_ne
    {n d M : ℕ}
    (R : SimpleGraph (Fin n)) (v w : Fin n)
    (hvw : v ≠ w) (hRvw : ¬ R.Adj v w)
    (hqx : 2 ≤ d - 2 * R.degree v)
    (hqx' : 2 ≤ d - 2 * R.degree w)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hscale : 2 * R.edgeFinset.card + 2 ≤ M) :
    0 < mckayWormaldGraphClassRatioMainTerm
      (mckayWormaldDoubleProfileMultigraph R)
      (mckayWormaldDoubleEdgeMultigraph v w)
      (fun _ : Fin n => d) := by
  rcases lt_or_gt_of_ne hvw with hvwlt | hwvlt
  · exact mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
      R v w hvwlt hRvw hqx hqx' hport hscale
  · have hRwv : ¬ R.Adj w v := by
      intro h
      exact hRvw ((R.adj_comm w v).mp h)
    have hmain :
        mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R)
            (mckayWormaldDoubleEdgeMultigraph v w)
            (fun _ : Fin n => d) =
          mckayWormaldGraphClassRatioMainTerm
            (mckayWormaldDoubleProfileMultigraph R)
            (mckayWormaldDoubleEdgeMultigraph w v)
            (fun _ : Fin n => d) := by
      rw [mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
        R v w hvw hRvw,
        mckayWormaldGraphClassRatioMainTerm_doubleProfile_doubleEdge
          R w v (ne_of_lt hwvlt) hRwv]
      ring
    rw [hmain]
    exact mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
      R w v hwvlt hRwv hqx' hqx hport hscale

/-- If an endpoint `y` of `xx'` has fewer than two residual ports, both the fibre over `R + xx'`
and its doubled-edge main term vanish. -/
theorem mckayWormaldLemma35_targetFiber_card_eq_zero_of_capacity
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (x x' y : Fin n)
    (hxx : x ≠ x') (hRxx : ¬ R.Adj x x')
    (hy : y = x ∨ y = x')
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hbad : d - 2 * R.degree y < 2) :
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R ⊔ SimpleGraph.edge x x')) = 0 ∧
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R)
        (mckayWormaldDoubleEdgeMultigraph x x')
        (fun _ : Fin n => d) = 0 := by
  let D := R ⊔ SimpleGraph.edge x x'
  let L := mckayWormaldLoopedSimpleGraphSupport D
  let k : Fin n → ℕ := fun _ => d
  let H := mckayWormaldDoubleProfileMultigraph R
  let J := mckayWormaldDoubleEdgeMultigraph x x'
  have hHsupport : mckayWormaldMultigraphSupportedBy H L := by
    simpa [H, L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        R D (by intro u v huv; exact Or.inl huv))
  have hJsupport : mckayWormaldMultigraphSupportedBy J L := by
    have hDx : D.Adj x x' := by
      rw [SimpleGraph.sup_adj]
      exact Or.inr ((SimpleGraph.edge_adj x x' x x').mpr
        ⟨Or.inl ⟨rfl, rfl⟩, hxx⟩)
    simpa [J, L] using
      (mckayWormaldDoubleEdgeMultigraph_supportedBy_loopedSimpleGraphSupport
        D x x' hDx)
  have hsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H J) L :=
    mckayWormaldMultigraphAdd_supportedBy L H J hHsupport hJsupport
  have hbad' :
      mckayWormaldMultigraphDegree J y >
        k y - mckayWormaldMultigraphDegree H y := by
    rcases hy with rfl | rfl
    · simp [J, H, k, mckayWormaldDoubleEdgeMultigraph_degree_eq,
        mckayWormaldDoubleProfileMultigraph_degree_eq, hxx]; omega
    · simp [J, H, k, mckayWormaldDoubleEdgeMultigraph_degree_eq,
        mckayWormaldDoubleProfileMultigraph_degree_eq, hxx, Ne.symm hxx]; omega
  have hzeroAdd :=
    mckayWormaldGraphClass_card_eq_zero_of_degree_exceeds
      hsupport y hbad'
  have hcardEquiv := Fintype.card_congr
    (mckayWormaldGraphClass_doubleProfile_add_doubleEdge_equiv
      L R x x' hxx hRxx k)
  have hzeroProfile :
      Fintype.card (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph D) k) = 0 := by
    rw [← hcardEquiv]
    exact hzeroAdd
  have hzeroFiber :
      Fintype.card (mckayWormaldDoubleLinkFiber i D) = 0 := by
    rw [← mckayWormaldGraphClass_doubleProfile_card_eq_doubleLinkFiber_card
      i D hiell (by simpa [D] using hidouble) hit]
    exact hzeroProfile
  have hzeroMain :
      mckayWormaldGraphClassRatioMainTerm H J k = 0 :=
    mckayWormaldGraphClassRatioMainTerm_eq_zero_of_degree_exceeds
      H J k y hbad'
  exact ⟨by simpa [D] using hzeroFiber, by simpa [H, J, k] using hzeroMain⟩

/-- If `x` and `x'` both have at least two residual ports and the fibre over `R + vw` is nonempty,
then the fibre over `R + xx'` is nonempty (here `v < w`). The proof passes through the ratio of
the corresponding graph classes and converts back to double-link fibres. -/
theorem mckayWormaldLemma35_targetFiber_card_pos_of_capacity
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvwlt : v < w) (hxxlt : x < x')
    (hRvw : ¬ R.Adj v w) (hRxx : ¬ R.Adj x x')
    (hD1xx : ¬ (R ⊔ SimpleGraph.edge v w).Adj x x')
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble1 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hidouble2 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber2 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R ⊔ SimpleGraph.edge v w)))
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
          (fun _ : Fin n => d) ≤ M)
    (hqx : 2 ≤ d - 2 * R.degree x)
    (hqx' : 2 ≤ d - 2 * R.degree x') :
    0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i
        (R ⊔ SimpleGraph.edge x x')) := by
  let D₁ := R ⊔ SimpleGraph.edge x x'
  let D₂ := R ⊔ SimpleGraph.edge v w
  let G₁ := D₁ ⊔ SimpleGraph.edge v w
  let G₂ := D₂ ⊔ SimpleGraph.edge x x'
  let L := mckayWormaldLoopedSimpleGraphSupport G₁
  let k : Fin n → ℕ := fun _ => d
  let Gamma := mckayWormaldLoopUpperCollisionScale L k
  have hG : G₁ = G₂ := by
    ext u z
    simp [G₁, G₂, D₁, D₂, SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  have hL₂ :
      mckayWormaldLoopedSimpleGraphSupport G₂ = L := by
    dsimp [L]
    exact congrArg mckayWormaldLoopedSimpleGraphSupport hG.symm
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
    simpa [Gamma, L, k] using hmass
  have hsmall' : 16 * Gamma ≤ M := by
    simpa [Gamma, L, k] using hsmall
  have hscale : 2 * R.edgeFinset.card + 2 ≤ M := by
    omega
  have hmain :=
    mckayWormaldLemma35_doubleProfile_mainTerm_pos_of_capacity
      R x x' hxxlt hRxx hqx hqx' hport hscale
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
  have hRsub : ∀ ⦃u z : Fin n⦄, R.Adj u z → G₁.Adj u z := by
    intro u z huz
    rw [SimpleGraph.sup_adj]
    exact Or.inl (by
      rw [SimpleGraph.sup_adj]
      exact Or.inl huz)
  have hRsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldDoubleProfileMultigraph R) L := by
    simpa [L] using
      (mckayWormaldDoubleProfileMultigraph_supportedBy_loopedSimpleGraphSupport
        R G₁ hRsub)
  have hLvw : L.Adj v w := by
    change v = w ∨ G₁.Adj v w
    exact Or.inr (by
      change (R ⊔ SimpleGraph.edge x x' ⊔ SimpleGraph.edge v w).Adj v w
      rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj]
      exact Or.inr ((SimpleGraph.edge_adj v w v w).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, ne_of_lt hvwlt⟩))
  have hb₀' :=
    mckayWormaldLemma35_optionalEdge_base_card_pos_of_fiber_card_pos
      i D₂ x x' hiell (by simpa [D₂] using hidouble2) hit
      (ne_of_lt hxxlt) hD1xx hport hg
      (by simpa [D₂, G₂, k] using hglobal₂) hfiber2
  rw [hL₂] at hb₀'
  have hc :=
    mckayWormaldLemma35_commonBase_card_pos_of_doubleProfile_target
      L R v w k hvwlt (ne_of_lt hvwlt) hRvw hRsupport hLvw hport hg
      (by simpa [L, G₁, D₁] using
        (mckayWormaldLoopedSupEdge_supportDegreeMaximum_ge_three
          D₁ v w (ne_of_lt hvwlt)))
      (by simpa [L, k] using hglobalCommon) hb₀'
  have hmassProfile :
      2 * (mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleProfileMultigraph R) + Gamma +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x')) ≤ M := by
    rw [mckayWormaldDoubleProfileMultigraph_edgeCount_eq,
      mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two x x' (ne_of_lt hxxlt)]
    omega
  have hproductProfile :
      2 * Gamma * mckayWormaldMultigraphEdgeCount
          (mckayWormaldDoubleEdgeMultigraph x x') ≤ M := by
    rw [mckayWormaldDoubleEdgeMultigraph_edgeCount_eq_two x x' (ne_of_lt hxxlt)]
    omega
  have hGxx : G₁.Adj x x' := by
    rw [SimpleGraph.sup_adj]
    exact Or.inl (by
      rw [SimpleGraph.sup_adj]
      exact Or.inr ((SimpleGraph.edge_adj x x' x x').mpr
        ⟨Or.inl ⟨rfl, rfl⟩, ne_of_lt hxxlt⟩))
  obtain ⟨e, heq, herr⟩ :=
    mckayWormaldLemma35_doubleProfileRatio_exists_relativeError
      R G₁ x x' (ne_of_lt hxxlt) hRxx hRsub hGxx hc hM
      (by simpa [G₁, L, k] using hmassProfile)
      (by simpa [G₁, L, k] using hproductProfile) hport hg
  have herrsmall :
      4 * ((Gamma : ℝ) * 2) / M ≤ 1 / 2 := by
    have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
    have hsmallReal : (16 * (Gamma : ℝ) : ℝ) ≤ M := by
      exact_mod_cast hsmall'
    apply (div_le_iff₀ hMreal).2
    calc
      4 * ((Gamma : ℝ) * 2) = 8 * (Gamma : ℝ) := by ring
      _ ≤ (M : ℝ) / 2 := by linarith only [hsmallReal]
      _ = (1 / 2 : ℝ) * M := by ring
  have hone : 0 < 1 + e := by
    have habs := (abs_le.mp herr).1
    linarith only [habs, herrsmall]
  have hnumratio :
      0 < (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldDoubleProfileMultigraph D₁) k) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldDoubleProfileMultigraph R) k) : ℝ) := by
    rw [heq]
    exact mul_pos hmain hone
  have hdenreal : 0 < (Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph R) k) : ℝ) := by
    exact_mod_cast hc
  have hnumreal : 0 < (Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph D₁) k) : ℝ) := by
    have hmul := mul_pos hnumratio hdenreal
    have hcancel :
        ((Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldDoubleProfileMultigraph D₁) k) : ℝ) /
          (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldDoubleProfileMultigraph R) k) : ℝ)) *
        (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldDoubleProfileMultigraph R) k) : ℝ) =
          (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldDoubleProfileMultigraph D₁) k) : ℝ) := by
      field_simp
    rw [← hcancel]
    exact hmul
  have hnumNat : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldDoubleProfileMultigraph D₁) k) := by
    exact_mod_cast hnumreal
  have hD₁sub : ∀ ⦃u z : Fin n⦄, D₁.Adj u z → G₁.Adj u z := by
    intro u z huz
    exact Or.inl huz
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hnumNat
  let eFiber :=
    mckayWormaldGraphClass_doubleProfile_fiberSigmaEquiv
      i G₁ D₁ hD₁sub hiell
      (by
        simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card]
          using hidouble1) hit
  let z := eFiber p
  exact Fintype.card_pos_iff.mpr ⟨z.2.1⟩

/-- The version of `mckayWormaldLemma35_targetFiber_card_pos_of_capacity` for an edge `vw` with
`v ≠ w` in either order. -/
theorem mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
    {n d M : ℕ}
    (i : mckayWormaldClassIndex n d)
    (R : SimpleGraph (Fin n)) (v w x x' : Fin n)
    (hvw : v ≠ w) (hxxlt : x < x')
    (hRvw : ¬ R.Adj v w) (hRxx : ¬ R.Adj x x')
    (hD1xx : ¬ (R ⊔ SimpleGraph.edge v w).Adj x x')
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble1 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge x x').edgeFinset.card)
    (hidouble2 : (i.2.1.1 : ℕ) =
      (R ⊔ SimpleGraph.edge v w).edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber2 : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R ⊔ SimpleGraph.edge v w)))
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
          (fun _ : Fin n => d) ≤ M)
    (hqx : 2 ≤ d - 2 * R.degree x)
    (hqx' : 2 ≤ d - 2 * R.degree x') :
    0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i
        (R ⊔ SimpleGraph.edge x x')) := by
  rcases lt_or_gt_of_ne hvw with hvwlt | hwvlt
  · exact mckayWormaldLemma35_targetFiber_card_pos_of_capacity
      i R v w x x' hvwlt hxxlt hRvw hRxx hD1xx hiell hidouble1 hidouble2 hit
      hfiber2 hM hport hg hmass hsmall hqx hqx'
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
    have hidouble2' : (i.2.1.1 : ℕ) =
        (R ⊔ SimpleGraph.edge w v).edgeFinset.card := by
      have hcard :
          (R ⊔ SimpleGraph.edge w v).edgeFinset.card =
            (R ⊔ SimpleGraph.edge v w).edgeFinset.card := by
        simp only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card]
        rw [hgraph]
      rw [hcard]
      exact hidouble2
    have hfiber2' : 0 < Fintype.card
        (mckayWormaldDoubleLinkFiber i (R ⊔ SimpleGraph.edge w v)) := by
      simpa only [hgraph] using hfiber2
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
    exact mckayWormaldLemma35_targetFiber_card_pos_of_capacity
      i R w v x x' hwvlt hxxlt hRwv hRxx hD1xx' hiell hidouble1 hidouble2' hit
      hfiber2' hM hport hg hmass' hsmall' hqx hqx'

end
end
end Games.FeigeKilian
