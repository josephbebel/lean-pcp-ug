import ForMathlib.Order.DisjointSup
import Games.FeigeKilian.McKayWormald.SparseSupport
import Games.FeigeKilian.McKayWormald.RatioAsymptotic
import Games.FeigeKilian.McKayWormald.FixedD.ProfileEdgeAddition

/-!
# McKay--Wormald: bounded-degree and one-edge ratio corollaries

For a fixed positive degree and eventually bounded sparse data, the denominator in the error of
Lemma 3.3 of McKay and Wormald is of order `n * d`.  This file proves the resulting `O(1 / n)`
remainder (`mckayWormaldGraphClass_ratio_fixedDegree_bounded`); the enumeration theorem itself is
not stated here.  It then applies Lemma 3.3 to one prescribed edge `x x'` over a fixed double-link
graph `D`: the sparse-support target class is reindexed as a sum over the residual graph outside
`D ⊔ edge x x'` (`mckayWormaldGraphClass_sparseTarget_card_eq_sum_edgeCompletedFiber_card`), which
gives the aggregate one-edge ratio `mckayWormaldSparseFiberRatio_exists_relativeError`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped BigOperators

/-- For a fixed degree `d > 0`, the degree sum `n d` tends to infinity with `n`. -/
theorem mckayWormald_fixedDegree_sum_tendsto_atTop
    (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((∑ _v : Fin n, d) : ℝ)) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnd : Tendsto (fun n : ℕ => (n : ℝ) * (d : ℝ)) atTop atTop :=
    hn.atTop_mul_const (by exact_mod_cast hd)
  simpa using hnd

/-- An eventually bounded natural-number sequence is `o(n d)` for fixed `d > 0`. -/
theorem mckayWormald_eventuallyBounded_isLittleO_fixedDegree
    (d : ℕ) (hd : 0 < d) (a : ℕ → ℕ) (C : ℕ)
    (ha : ∀ᶠ n in (atTop : Filter ℕ), a n ≤ C) :
    (fun n => (a n : ℝ)) =o[atTop]
      (fun n => ((∑ _v : Fin n, d) : ℝ)) := by
  have hden : Tendsto
      (fun n : ℕ => ((∑ v : Fin n, d) : ℝ)) atTop atTop :=
    mckayWormald_fixedDegree_sum_tendsto_atTop d hd
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hlarge := hden.eventually_gt_atTop ((C : ℝ) / c)
  filter_upwards [ha, hlarge] with n han hn
  have han' : (a n : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast han
  have hdenpos : 0 < (∑ v : Fin n, (d : ℝ)) :=
    lt_of_le_of_lt (by positivity) hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, abs_of_pos hdenpos]
  have hprod : (C : ℝ) < (∑ v : Fin n, (d : ℝ)) * c :=
    (div_lt_iff₀ hc).mp hn
  have hC : (C : ℝ) ≤ c * (∑ v : Fin n, (d : ℝ)) := by
    nlinarith
  nlinarith

/-- An eventually bounded sequence divided by `n d` is `O(1 / n)`. -/
theorem mckayWormald_eventuallyBounded_ratio_isBigO_inv
    (d : ℕ) (hd : 0 < d) (a : ℕ → ℕ) (C : ℕ)
    (ha : ∀ᶠ n in (atTop : Filter ℕ), a n ≤ C) :
    (fun n => (a n : ℝ) / ((∑ _v : Fin n, (d : ℝ)))) =O[atTop]
      (fun n => (1 : ℝ) / (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  filter_upwards [ha, (eventually_ge_atTop (1 : ℕ))] with n han hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnreal : 0 < (n : ℝ) := by
    exact_mod_cast hnpos
  have hdreal : 1 ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hdenpos : 0 < (∑ v : Fin n, (d : ℝ)) := by
    simp [show 0 < n from hnpos, show 0 < d from hd]
  have han' : (a n : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast han
  have hdenlower :
      (n : ℝ) ≤ (∑ v : Fin n, (d : ℝ)) := by
    rw [show (∑ v : Fin n, (d : ℝ)) = (n : ℝ) * (d : ℝ) by simp]
    nlinarith
  have hleft :
      (a n : ℝ) / (∑ v : Fin n, (d : ℝ)) ≤ (a n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hnreal hdenlower
  have hright :
      (a n : ℝ) / (n : ℝ) ≤ (C : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right han' (le_of_lt hnreal)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htotal :
      (a n : ℝ) / (∑ v : Fin n, (d : ℝ)) ≤ (C : ℝ) / (n : ℝ) :=
    le_trans hleft hright
  simpa [div_eq_mul_inv] using htotal

/-- The bounded-degree specialization of Lemma 3.3 of McKay and Wormald: for fixed degree
`d > 0`, multigraphs `H`, `J` with eventually bounded edge counts and a support graph `L` with
eventually bounded maximum degree that supports `H + J`, if the class `C(L, H)` is eventually
nonempty, then the class ratio `|C(L, H + J)| / |C(L, H)|` equals the main term times `1 + r n` with `r = O(1 / n)`. -/
theorem mckayWormaldGraphClass_ratio_fixedDegree_bounded
    (d : ℕ) (hd : 0 < d)
    (L : ∀ n : ℕ, MckayWormaldSupportGraph (Fin n))
    (H J : ∀ n : ℕ, MckayWormaldMultigraph (Fin n))
    (CH CJ CL : ℕ)
    (hHbound : ∀ᶠ n in (atTop : Filter ℕ),
      mckayWormaldMultigraphEdgeCount (H n) ≤ CH)
    (hJbound : ∀ᶠ n in (atTop : Filter ℕ),
      mckayWormaldMultigraphEdgeCount (J n) ≤ CJ)
    (hLbound : ∀ᶠ n in (atTop : Filter ℕ),
      mckayWormaldSupportDegreeMaximum (L n) ≤ CL)
    (hHJsupport : ∀ᶠ n in (atTop : Filter ℕ),
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (H n) (J n)) (L n))
    (hnonempty : ∀ᶠ n in (atTop : Filter ℕ),
      0 < Fintype.card
        (mckayWormaldGraphClass (L n) (H n) (fun _ : Fin n => d))) :
    ∃ r : ℕ → ℝ,
      (fun n => r n) =O[atTop]
        (fun n => (1 : ℝ) / (n : ℝ)) ∧
      ∀ᶠ n in (atTop : Filter ℕ),
        (Fintype.card
            (mckayWormaldGraphClass (L n)
              (mckayWormaldMultigraphAdd (H n) (J n))
              (fun _ : Fin n => d)) : ℝ) /
          (Fintype.card (mckayWormaldGraphClass (L n) (H n)
              (fun _ : Fin n => d)) : ℝ) =
          mckayWormaldGraphClassRatioMainTerm (H n) (J n)
            (fun _ : Fin n => d) *
            (1 + r n) := by
  have hden : Tendsto
      (fun n : ℕ => ((∑ v : Fin n, d) : ℝ)) atTop atTop :=
    mckayWormald_fixedDegree_sum_tendsto_atTop d hd
  have hbounded :
      ∀ (a : ℕ → ℕ) (C : ℕ),
        (∀ᶠ n in (atTop : Filter ℕ), a n ≤ C) →
          (fun n => (a n : ℝ)) =o[atTop]
            (fun n => ((∑ v : Fin n, d) : ℝ)) := by
    intro a C ha
    exact mckayWormald_eventuallyBounded_isLittleO_fixedDegree d hd a C ha
  have hHsmall :
      (fun n => (mckayWormaldMultigraphEdgeCount (H n) : ℝ)) =o[atTop]
        (fun n => ((∑ v : Fin n, (fun _ : Fin n => d) v : ℝ))) := by
    simpa using hbounded
      (fun n => mckayWormaldMultigraphEdgeCount (H n)) CH hHbound
  have hJbound' :
      ∀ᶠ n in (atTop : Filter ℕ),
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
              mckayWormaldSupportDegreeMaximum (L n)) *
            mckayWormaldMultigraphEdgeCount (J n) ≤
          d * (d + CL) * CJ := by
    filter_upwards [hJbound, hLbound] with n hJn hLn
    have hk :
        mckayWormaldDegreeMaximum (fun _ : Fin n => d) ≤ d := by
      unfold mckayWormaldDegreeMaximum
      apply Finset.sup_le
      intro v hv
      exact le_rfl
    gcongr
  have hJsmall :
      (fun n =>
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin n => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L n) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J n) : ℝ)) =o[atTop]
        (fun n => ((∑ v : Fin n, (fun _ : Fin n => d) v : ℝ))) := by
    simpa [Nat.cast_mul, Nat.cast_add] using
      hbounded
        (fun n =>
          mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
              mckayWormaldSupportDegreeMaximum (L n)) *
            mckayWormaldMultigraphEdgeCount (J n))
        (d * (d + CL) * CJ) hJbound'
  rcases mckayWormaldGraphClass_ratio_littleO
      (l := (atTop : Filter ℕ))
      (n := fun n : ℕ => n)
      (k := fun n : ℕ => fun _ : Fin n => d)
      L H J hden hHsmall hJsmall hHJsupport hnonempty with
    ⟨r, hr, hratio⟩
  have herr :
      (fun n =>
        ((mckayWormaldDegreeMaximum (fun _ : Fin n => d) : ℝ) *
          ((mckayWormaldDegreeMaximum (fun _ : Fin n => d) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L n) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J n) : ℝ)) /
          ((∑ v : Fin n, (fun _ : Fin n => d) v : ℝ))) =O[atTop]
        (fun n => (1 : ℝ) / (n : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_add] using
      (show
        (fun n =>
          ((mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
                mckayWormaldSupportDegreeMaximum (L n)) *
              mckayWormaldMultigraphEdgeCount (J n) : ℕ) : ℝ) /
            ((∑ v : Fin n, (d : ℝ)))) =O[atTop]
          (fun n => (1 : ℝ) / (n : ℝ)) by
        exact mckayWormald_eventuallyBounded_ratio_isBigO_inv d hd
          (fun n =>
            mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
              (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
                mckayWormaldSupportDegreeMaximum (L n)) *
              mckayWormaldMultigraphEdgeCount (J n))
          (d * (d + CL) * CJ) hJbound')
  refine ⟨r, hr.trans herr, hratio⟩

/-- The one-edge ratio of Lemma 3.3 on the fixed-`D` residual fiber: adding the edge `x x'` to
the single-link graph `T` changes the fiber count by the main term times `1 + r`, with `|r|` at
most `4` times collision scale over `M`.  The residual graph `T` stays explicit, so its degree
statistic can still be summed afterwards. -/
theorem mckayWormaldFixedResidualFiber_exists_relativeError
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (M : ℕ)
    (D T : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') (hTx : ¬ T.Adj x x')
    (hDT : Disjoint D T)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hsource : 0 < Fintype.card
      (mckayWormaldDoubleLinkSingleLinkFiber i D T))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldFixedProfileMultigraph D T) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x')) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale
        (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') ≤ M) :
    ∃ r : ℝ,
      (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (T ⊔ SimpleGraph.edge x x')) : ℝ) /
          (Fintype.card
            (mckayWormaldDoubleLinkSingleLinkFiber i D T) : ℝ) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldFixedProfileMultigraph D T)
          (mckayWormaldSingleEdgeMultigraph x x')
          (fun _ : Fin n => d) * (1 + r) ∧
      |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') : ℝ)) / M := by
  have hsourceClass : 0 < Fintype.card
      (mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D T) (fun _ : Fin n => d)) := by
    rw [Fintype.card_congr
      (mckayWormaldGraphClass_fixedProfileEquiv i D T hiell hidouble hit hDT)]
    exact hsource
  have hsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldFixedProfileMultigraph D T)
        (mckayWormaldSingleEdgeMultigraph x x'))
      (mckayWormaldCompleteSupportGraph n) := by
    intro u v huv
    change True
    trivial
  rcases mckayWormaldGraphClass_exists_relativeError
      (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) M
      (mckayWormaldFixedProfileMultigraph D T)
      (mckayWormaldSingleEdgeMultigraph x x') hport hg hsupport hsourceClass hM
      hmass hproduct with ⟨r, hratio, herr⟩
  have hnum := Fintype.card_congr
    (mckayWormaldGraphClass_add_singleEdge_fixedProfileEquiv
      i D T x x' hiell hidouble hit hne hDx hTx hDT)
  have hden := Fintype.card_congr
    (mckayWormaldGraphClass_fixedProfileEquiv i D T hiell hidouble hit hDT)
  rw [hnum, hden] at hratio
  exact ⟨r, hratio, herr⟩

/-- The one-edge ratio of Lemma 3.3 for an edge-deleted residual graph `T`, over the
complete-support class of the profile `(D, T)`.  At the constant degree sequence this
complete-support class is empty, so the hypothesis `hsource` fails there; the neighboring-profile
comparison uses instead the sparse support carrying `D` and the selected edge, aggregated over the
outside residual graph
(`mckayWormaldGraphClass_sparseTarget_card_eq_sum_edgeCompletedFiber_card`). -/
theorem mckayWormaldFixedEdgeDeletedResidual_exists_relativeError
    {n d : ℕ} (i : mckayWormaldClassIndex n d) (M : ℕ)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (T : mckayWormaldCleanResidualGraphEdgeDeleted (d := d) D x x')
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x')
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hsource : 0 < Fintype.card
      (mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D T.1) (fun _ : Fin n => d)))
    (hM : 0 < M)
    (hmass : 2 * (mckayWormaldMultigraphEdgeCount
        (mckayWormaldFixedProfileMultigraph D T.1) +
        mckayWormaldLoopUpperCollisionScale
          (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) +
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x')) ≤ M)
    (hproduct : 2 * mckayWormaldLoopUpperCollisionScale
        (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) *
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') ≤ M) :
    ∃ r : ℝ,
      (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (T.1 ⊔ SimpleGraph.edge x x')) : ℝ) /
          (Fintype.card
            (mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
              (mckayWormaldFixedProfileMultigraph D T.1)
              (fun _ : Fin n => d)) : ℝ) =
        mckayWormaldGraphClassRatioMainTerm
          (mckayWormaldFixedProfileMultigraph D T.1)
          (mckayWormaldSingleEdgeMultigraph x x')
          (fun _ : Fin n => d) * (1 + r) ∧
      |r| ≤ 4 * ((mckayWormaldLoopUpperCollisionScale
          (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) : ℝ) *
        (mckayWormaldMultigraphEdgeCount
          (mckayWormaldSingleEdgeMultigraph x x') : ℝ)) / M := by
  have hsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldFixedProfileMultigraph D T.1)
        (mckayWormaldSingleEdgeMultigraph x x'))
      (mckayWormaldCompleteSupportGraph n) := by
    intro u v huv
    change True
    trivial
  rcases mckayWormaldGraphClass_exists_relativeError
      (mckayWormaldCompleteSupportGraph n) (fun _ : Fin n => d) M
      (mckayWormaldFixedProfileMultigraph D T.1)
      (mckayWormaldSingleEdgeMultigraph x x') hport hg hsupport hsource hM
      hmass hproduct with ⟨r, hratio, herr⟩
  have hnum := Fintype.card_congr
    (mckayWormaldGraphClass_add_singleEdge_fixedProfileEquiv
      i D T.1 x x' hiell hidouble hit hne T.2.2.1 T.2.2.2.1 T.2.1)
  rw [hnum] at hratio
  exact ⟨r, hratio, herr⟩

/-- The map from the sparse-support target class (support `D ⊔ edge x x'`, profile doubled `D`
plus the edge `x x'`) to pairs of a single-link graph `S` disjoint from `D` and containing `x x'`
and a configuration of the complete-support class of profile `(D, S)`. -/
noncomputable def target_to_fixed {n d : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (p : mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x'))
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x'))
      (fun _ : Fin n => d)) :
    Σ S : {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'},
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S.1) (fun _ : Fin n => d) := by
  let q := mckayWormaldConstantDegreePairing p.1
  let S := mckayWormaldSingleLinkGraph q
  have hcell : ∀ u v : Fin n,
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
        pairingCellMultiplicity q u v := by
    intro u v
    exact mckayWormaldConstantDegreeCellMultiplicity_eq p.1 u v
  have hprofile : ∀ u v : Fin n,
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
        if D.Adj u v then 2 else if S.Adj u v then 1 else 0 := by
    intro u v
    by_cases hD : D.Adj u v
    · have hG : (D ⊔ SimpleGraph.edge x x').Adj u v := by
        rw [SimpleGraph.sup_adj]
        exact Or.inl hD
      have hp := p.2.1 u v (Or.inr hG)
      have hEzero :
          ¬ ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) := by
        intro hE
        rcases hE with hE | hE
        · exact hDx (by simpa [hE.1, hE.2] using hD)
        · exact hDx (by
            have hDx' : D.Adj x' x := by simpa [hE.1, hE.2] using hD
            exact (D.adj_comm x x').mpr hDx')
      have hneuv : u ≠ v := SimpleGraph.ne_of_adj D hD
      have hreq :
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')) u v = 2 := by
        simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
          mckayWormaldSingleEdgeMultigraph, hD, hEzero, hneuv]
      have hcell2 :
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 2 := by
        calc
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
              pairingCellMultiplicity q u v := hcell u v
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph x x')) u v :=
            (hcell u v).symm.trans hp
          _ = 2 := hreq
      simpa [hD] using hcell2
    · by_cases huv : u = v
      · subst v
        have hp := p.2.1 u u (Or.inl rfl)
        have hEzero :
            ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
          intro hE
          rcases hE with hE | hE
          · exact hne (hE.1.symm.trans hE.2)
          · exact hne (hE.2.symm.trans hE.1)
        have hzero :
            mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u u = 0 := by
          simpa [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
            mckayWormaldSingleEdgeMultigraph, D.loopless.irrefl, hEzero] using hp
        simpa [hD, S.loopless.irrefl] using hzero
      · by_cases hG : (D ⊔ SimpleGraph.edge x x').Adj u v
        · rw [SimpleGraph.sup_adj] at hG
          rcases hG with hD' | hE
          · exact (hD hD').elim
          have hE' :=
            (SimpleGraph.edge_adj x x' u v).mp hE |>.1
          have hp := p.2.1 u v (Or.inr (by
            rw [SimpleGraph.sup_adj]
            exact Or.inr hE))
          have hreq :
              mckayWormaldRequiredCellMultiplicity
                (mckayWormaldMultigraphAdd
                  (mckayWormaldDoubleProfileMultigraph D)
                  (mckayWormaldSingleEdgeMultigraph x x')) u v = 1 := by
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
              mckayWormaldSingleEdgeMultigraph, hD, hE', huv]
          have hcell1 :
              mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 1 := by
            calc
              mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
                  pairingCellMultiplicity q u v := hcell u v
              _ = mckayWormaldRequiredCellMultiplicity
                  (mckayWormaldMultigraphAdd
                    (mckayWormaldDoubleProfileMultigraph D)
                    (mckayWormaldSingleEdgeMultigraph x x')) u v :=
                (hcell u v).symm.trans hp
              _ = 1 := hreq
          have hS : S.Adj u v := by
            apply (mckayWormaldSingleLinkGraph_adj_iff q u v).mpr
            exact ⟨huv, (hcell u v).symm.trans hcell1⟩
          simpa [hD, hS] using hcell1
        · have hL0 :
              ¬ (mckayWormaldLoopedSimpleGraphSupport
                (D ⊔ SimpleGraph.edge x x')).Adj u v := by
            intro hL
            change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v at hL
            rcases hL with huv' | hG'
            · exact huv huv'
            · exact hG hG'
          have hbound := p.2.2 u v hL0
          rw [hcell u v] at hbound
          by_cases hS : S.Adj u v
          · have hmult :=
              (mckayWormaldSingleLinkGraph_adj_iff q u v).mp hS |>.2
            have hcell1 :
                mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 1 :=
              (hcell u v).trans hmult
            simpa [hD, hS] using hcell1
          · have hneone : pairingCellMultiplicity q u v ≠ 1 := by
              intro hone
              apply hS
              exact (mckayWormaldSingleLinkGraph_adj_iff q u v).mpr
                ⟨huv, hone⟩
            have hzero : pairingCellMultiplicity q u v = 0 := by
              omega
            have hcell0 :
                mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v = 0 :=
              (hcell u v).trans hzero
            simpa [hD, hS] using hcell0
  have hDdisjoint : Disjoint D S := by
    rw [← SimpleGraph.disjoint_edgeSet]
    refine Set.disjoint_left.2 ?_
    intro e heD heS
    rcases e with ⟨u, v⟩
    have hD : D.Adj u v := (SimpleGraph.mem_edgeSet D).mp heD
    have hS : S.Adj u v := (SimpleGraph.mem_edgeSet S).mp heS
    have hmult : pairingCellMultiplicity q u v = 1 :=
      (mckayWormaldSingleLinkGraph_adj_iff q u v).mp hS |>.2
    have hcell1 := (hcell u v).trans hmult
    have hcell2 := hprofile u v
    simp [hD] at hcell2
    omega
  have hEdge : S.Adj x x' := by
    apply (mckayWormaldSingleLinkGraph_adj_iff q x x').mpr
    constructor
    · exact hne
    · have hG : (D ⊔ SimpleGraph.edge x x').Adj x x' := by
        rw [SimpleGraph.sup_adj]
        exact Or.inr ((SimpleGraph.edge_adj x x' x x').mpr
          ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
      have hp := p.2.1 x x' (Or.inr hG)
      have hreq :
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')) x x' = 1 := by
        simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
          mckayWormaldSingleEdgeMultigraph, hDx, hne]
      rw [hcell x x'] at hp
      rw [hp, hreq]
  have hclass :
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S) (fun _ : Fin n => d) := by
    refine ⟨p.1, ?_⟩
    constructor
    · intro u v huv
      calc
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) p.1 u v =
            if D.Adj u v then 2 else if S.Adj u v then 1 else 0 :=
          hprofile u v
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph D S) u v := by
          symm
          exact mckayWormaldFixedProfileMultigraph_required_eq_multiplicity D S u v
    · intro u v huv
      exact (huv trivial).elim
  exact ⟨⟨S, hDdisjoint, hEdge⟩, hclass⟩

/-- The inverse of `target_to_fixed`. -/
noncomputable def fixed_to_target {n d : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (z : Σ S : {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'},
      mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
        (mckayWormaldFixedProfileMultigraph D S.1) (fun _ : Fin n => d)) :
    mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x'))
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x'))
      (fun _ : Fin n => d) := by
  refine ⟨z.2.1, ?_⟩
  constructor
  · intro u v hL
    change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v at hL
    rcases hL with huv | hG
    · subst v
      have hfixed := z.2.2.1 u u trivial
      have hEzero :
          ¬ ((u = x ∧ u = x') ∨ (u = x' ∧ u = x)) := by
        intro hE
        rcases hE with hE | hE
        · exact hne (hE.1.symm.trans hE.2)
        · exact hne (hE.2.symm.trans hE.1)
      have htarget :
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')) u u = 0 := by
        simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
          mckayWormaldSingleEdgeMultigraph, hEzero]
      have hfixed' :
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph D z.1.1) u u = 0 := by
        simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldFixedProfileMultigraph]
      calc
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) z.2.1 u u =
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D z.1.1) u u := hfixed
        _ = 0 := hfixed'
        _ = mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldDoubleProfileMultigraph D)
              (mckayWormaldSingleEdgeMultigraph x x')) u u := htarget.symm
    · rw [SimpleGraph.sup_adj] at hG
      rcases hG with hD | hE
      · have hneuv : u ≠ v := SimpleGraph.ne_of_adj D hD
        have hEzero :
            ¬ ((u = x ∧ v = x') ∨ (u = x' ∧ v = x)) := by
          intro hE'
          rcases hE' with hE' | hE'
          · exact hDx (by simpa [hE'.1, hE'.2] using hD)
          · exact hDx (by
              have hDx' : D.Adj x' x := by simpa [hE'.1, hE'.2] using hD
              exact (D.adj_comm x x').mpr hDx')
        have hfixed :
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D z.1.1) u v = 2 := by
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldFixedProfileMultigraph, hD, hneuv]
        have htarget :
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph x x')) u v = 2 := by
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
            mckayWormaldSingleEdgeMultigraph, hD, hEzero, hneuv]
        calc
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) z.2.1 u v =
              mckayWormaldRequiredCellMultiplicity
                (mckayWormaldFixedProfileMultigraph D z.1.1) u v :=
            z.2.2.1 u v trivial
          _ = 2 := hfixed
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph x x')) u v := htarget.symm
      · have hE' := (SimpleGraph.edge_adj x x' u v).mp hE |>.1
        have hneuv : u ≠ v :=
          (SimpleGraph.edge_adj x x' u v).mp hE |>.2
        have hD : ¬ D.Adj u v := by
          intro hD
          rcases hE' with hE' | hE'
          · exact hDx (by simpa [hE'.1, hE'.2] using hD)
          · exact hDx (by
              have hDx' : D.Adj x' x := by simpa [hE'.1, hE'.2] using hD
              exact (D.adj_comm x x').mpr hDx')
        have hS : z.1.1.Adj u v := by
          rcases hE' with hE' | hE'
          · simpa [hE'.1, hE'.2] using z.1.2.2
          · have hrev : z.1.1.Adj x' x :=
              (z.1.1.adj_comm x x').mp z.1.2.2
            simpa [hE'.1, hE'.2] using hrev
        have hfixed :
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldFixedProfileMultigraph D z.1.1) u v = 1 := by
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldFixedProfileMultigraph, hD, hS, hneuv]
        have htarget :
            mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph x x')) u v = 1 := by
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, mckayWormaldDoubleProfileMultigraph,
            mckayWormaldSingleEdgeMultigraph, hD, hE', hneuv]
        calc
          mckayWormaldCellMultiplicity (fun _ : Fin n => d) z.2.1 u v =
              mckayWormaldRequiredCellMultiplicity
                (mckayWormaldFixedProfileMultigraph D z.1.1) u v :=
            z.2.2.1 u v trivial
          _ = 1 := hfixed
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldDoubleProfileMultigraph D)
                (mckayWormaldSingleEdgeMultigraph x x')) u v := htarget.symm
  · intro u v hL
    change ¬ (u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v) at hL
    have hneuv : u ≠ v := by
      intro huv
      exact hL (Or.inl huv)
    have hD : ¬ D.Adj u v := by
      intro hD
      apply hL
      right
      rw [SimpleGraph.sup_adj]
      exact Or.inl hD
    have hfixed :
        mckayWormaldRequiredCellMultiplicity
          (mckayWormaldFixedProfileMultigraph D z.1.1) u v ≤ 1 := by
      by_cases hS : z.1.1.Adj u v
      · simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldFixedProfileMultigraph, hD, hS, hneuv]
      · simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldFixedProfileMultigraph, hD, hS, hneuv]
    calc
      mckayWormaldCellMultiplicity (fun _ : Fin n => d) z.2.1 u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph D z.1.1) u v :=
        z.2.2.1 u v trivial
      _ ≤ 1 := hfixed

/-- The sparse-support target class is equivalent to the sigma type, over single-link graphs
`S` disjoint from `D` and containing `x x'`, of the complete-support classes of profile `(D, S)`. -/
noncomputable def target_fixed_equiv {n d : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    mckayWormaldGraphClass
      (mckayWormaldLoopedSimpleGraphSupport (D ⊔ SimpleGraph.edge x x'))
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x'))
      (fun _ : Fin n => d) ≃
      Σ S : {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'},
        mckayWormaldGraphClass (mckayWormaldCompleteSupportGraph n)
          (mckayWormaldFixedProfileMultigraph D S.1) (fun _ : Fin n => d) where
  toFun := target_to_fixed D x x' hne hDx
  invFun := fixed_to_target D x x' hne hDx
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨⟨S, hDS, hSE⟩, z⟩
    let q := mckayWormaldConstantDegreePairing z.1
    have hcell : ∀ u v : Fin n,
        mckayWormaldCellMultiplicity (fun _ : Fin n => d) z.1 u v =
          pairingCellMultiplicity q u v := by
      intro u v
      exact mckayWormaldConstantDegreeCellMultiplicity_eq z.1 u v
    have hpair : ∀ u v : Fin n,
        pairingCellMultiplicity q u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldFixedProfileMultigraph D S) u v := by
      intro u v
      exact (hcell u v).symm.trans (z.2.1 u v trivial)
    have hgraph :
        mckayWormaldSingleLinkGraph q = S := by
      apply SimpleGraph.ext
      funext u v
      apply propext
      rw [mckayWormaldSingleLinkGraph_adj_iff]
      constructor
      · rintro ⟨hneuv, hone⟩
        rw [hpair u v] at hone
        by_cases hD : D.Adj u v
        · simp [mckayWormaldFixedProfileMultigraph,
            mckayWormaldRequiredCellMultiplicity, hD, hneuv] at hone
        · by_cases hS : S.Adj u v
          · exact hS
          · simp [mckayWormaldFixedProfileMultigraph,
              mckayWormaldRequiredCellMultiplicity, hD, hS, hneuv] at hone
      · intro hS
        have hD : ¬ D.Adj u v := by
          intro hD
          exact (Set.disjoint_left.mp
            (SimpleGraph.disjoint_edgeSet.mpr hDS)
            ((SimpleGraph.mem_edgeSet D).mpr hD))
            ((SimpleGraph.mem_edgeSet S).mpr hS)
        have hneuv : u ≠ v := SimpleGraph.ne_of_adj S hS
        refine ⟨hneuv, ?_⟩
        rw [hpair u v]
        simp [mckayWormaldFixedProfileMultigraph,
          mckayWormaldRequiredCellMultiplicity, hD, hS, hneuv]
    have hres :
        (target_to_fixed D x x' hne hDx
          (fixed_to_target D x x' hne hDx ⟨⟨S, hDS, hSE⟩, z⟩)).1.1 = S := by
      change mckayWormaldSingleLinkGraph q = S
      exact hgraph
    apply Sigma.ext
    · apply Subtype.ext
      exact hgraph
    · apply (Subtype.heq_iff_coe_eq ?_).2
      · apply Subtype.ext
        rfl
      · intro r
        rw [hres]

/-- The sparse-support target class count is the sum of the double-link/single-link fiber counts
over single-link graphs `S` disjoint from `D` and containing `x x'`. -/
theorem target_card_eq_sum_edgeFiber_card {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x'))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSingleEdgeMultigraph x x'))
          (fun _ : Fin n => d)) =
      ∑ S : {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'},
        Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D S.1) := by
  let e :=
    (target_fixed_equiv D x x' hne hDx).trans
      (Equiv.sigmaCongrRight (fun S =>
        mckayWormaldGraphClass_fixedProfileEquiv i D S.1
          hiell hidouble hit S.2.1))
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_sigma] using hcard

lemma edgeDeleted_disjoint_selectedSupport {n : ℕ}
    (D S : SimpleGraph (Fin n)) (x x' : Fin n)
    (hDS : Disjoint D S) :
    Disjoint (D ⊔ SimpleGraph.edge x x')
      (S.deleteEdges ({s(x, x')} : Set (Sym2 (Fin n)))) := by
  change Disjoint (D ⊔ SimpleGraph.edge x x') (S \ SimpleGraph.edge x x')
  exact disjoint_sup_left.mpr ⟨hDS.mono_right sdiff_le, disjoint_sdiff_self_right⟩

lemma disjoint_selectedSupport_of_edgeDeleted {n : ℕ}
    (D R : SimpleGraph (Fin n)) (x x' : Fin n)
    (hR : Disjoint (D ⊔ SimpleGraph.edge x x') R)
    (hDx : ¬ D.Adj x x') :
    Disjoint D (R ⊔ SimpleGraph.edge x x') :=
  disjoint_sup_right.mpr
    ⟨hR.mono_left le_sup_left, (SimpleGraph.disjoint_edge (G := D)).mpr hDx⟩

/-- Deleting the edge `x x'` identifies graphs `S` disjoint from `D` and containing `x x'` with
graphs `R` disjoint from `D ⊔ edge x x'`. The inverse adds the edge back. -/
noncomputable def edgeGraphIndexEquiv {n : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'} ≃
      {R : SimpleGraph (Fin n) // Disjoint (D ⊔ SimpleGraph.edge x x') R} := by
  let e := disjointSupOrderIso ((SimpleGraph.disjoint_edge (G := D)).mpr hDx)
  exact (Equiv.subtypeEquivRight fun S =>
    and_congr Iff.rfl (by rw [SimpleGraph.edge_le_iff, or_iff_right hne])).trans e.symm.toEquiv

theorem edgeGraphIndexEquiv_completion {n : ℕ}
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x')
    (S : {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'}) :
    (edgeGraphIndexEquiv D x x' hne hDx S).1 ⊔ SimpleGraph.edge x x' = S.1 := by
  change (S.1 \ SimpleGraph.edge x x') ⊔ SimpleGraph.edge x x' = S.1
  rw [sup_comm, sup_sdiff_cancel_right ((SimpleGraph.edge_le_iff (G := S.1)).mpr (Or.inr S.2.2))]

/-- The reindexing of the fiber sigma type along `edgeGraphIndexEquiv`. -/
noncomputable def edgeFiberSigmaCongrEquiv {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    (Σ S : {S : SimpleGraph (Fin n) // Disjoint D S ∧ S.Adj x x'},
      mckayWormaldDoubleLinkSingleLinkFiber i D S.1) ≃
      (Σ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        mckayWormaldDoubleLinkSingleLinkFiber i D
          (R.1 ⊔ SimpleGraph.edge x x')) := by
  let e := edgeGraphIndexEquiv D x x' hne hDx
  exact Equiv.sigmaCongr e (fun S =>
    Equiv.cast (congrArg (fun T : SimpleGraph (Fin n) =>
      mckayWormaldDoubleLinkSingleLinkFiber i D T)
      (edgeGraphIndexEquiv_completion D x x' hne hDx S).symm))

/-- The sparse-support target class count equals the sum, over residual graphs `R` disjoint from
`D ⊔ edge x x'`, of the fiber counts with the edge `x x'` restored to `R`.  This is the finite
reindexing needed before the one-edge ratio can be applied to the aggregate source and target
classes. -/
theorem mckayWormaldGraphClass_sparseTarget_card_eq_sum_edgeCompletedFiber_card
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hne : x ≠ x') (hDx : ¬ D.Adj x x') :
    Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldLoopedSimpleGraphSupport
            (D ⊔ SimpleGraph.edge x x'))
          (mckayWormaldMultigraphAdd
            (mckayWormaldDoubleProfileMultigraph D)
            (mckayWormaldSingleEdgeMultigraph x x'))
          (fun _ : Fin n => d)) =
      ∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x')) := by
  rw [target_card_eq_sum_edgeFiber_card i D x x' hiell hidouble hit hne hDx]
  have hcard := Fintype.card_congr
    (edgeFiberSigmaCongrEquiv i D x x' hne hDx)
  simpa only [Fintype.card_sigma] using hcard

/-- The aggregate one-edge ratio of Lemma 3.3, with source and target both reindexed by the same
outside residual graph `R`: the sum of fiber counts with `x x'` restored, divided by the sum of
fiber counts without it, is the main term times `1 + r`.  This is the aggregate form of the
Section 3 comparison: the residual graph stays summed, and the prescribed edge is restored only in
the target fiber. -/
theorem mckayWormaldSparseFiberRatio_exists_relativeError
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
      (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D
            (R.1 ⊔ SimpleGraph.edge x x')) : ℝ)) /
        (∑ R : {R : SimpleGraph (Fin n) //
          Disjoint (D ⊔ SimpleGraph.edge x x') R},
        (Fintype.card
          (mckayWormaldDoubleLinkSingleLinkFiber i D R.1) : ℝ)) =
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x')
        (fun _ : Fin n => d) * (1 + r) ∧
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
  have hs : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldDoubleProfileMultigraph D)
        (mckayWormaldSingleEdgeMultigraph x x'))
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ SimpleGraph.edge x x')) := by
    intro u v huv
    change u = v ∨ (D ⊔ SimpleGraph.edge x x').Adj u v
    by_cases huv' : u = v
    · exact Or.inl huv'
    · by_cases hD : D.Adj u v
      · exact Or.inr (by
          rw [SimpleGraph.sup_adj]
          exact Or.inl hD)
      · by_cases hE : (u = x ∧ v = x') ∨ (u = x' ∧ v = x)
        · rcases hE with hE | hE
          · have huv' : u ≠ v := by
              intro huv'
              apply hne
              exact hE.1.symm.trans (huv'.trans hE.2)
            exact Or.inr (by
              rw [SimpleGraph.sup_adj]
              exact Or.inr ((SimpleGraph.edge_adj x x' u v).mpr
                ⟨Or.inl hE, huv'⟩))
          · have huv' : u ≠ v := by
              intro huv'
              apply hne
              exact (hE.1.symm.trans (huv'.trans hE.2)).symm
            exact Or.inr (by
              rw [SimpleGraph.sup_adj]
              exact Or.inr ((SimpleGraph.edge_adj x x' u v).mpr
                ⟨Or.inr hE, huv'⟩))
        · simp [mckayWormaldMultigraphAdd,
            mckayWormaldDoubleProfileMultigraph,
            mckayWormaldSingleEdgeMultigraph, hD, hE] at huv
  rcases mckayWormaldGraphClass_exists_relativeError
      (mckayWormaldLoopedSimpleGraphSupport
        (D ⊔ SimpleGraph.edge x x'))
      (fun _ : Fin n => d) M
      (mckayWormaldDoubleProfileMultigraph D)
      (mckayWormaldSingleEdgeMultigraph x x')
      hport hg hs hsource hM hmass hproduct with ⟨r, hratio, herr⟩
  refine ⟨r, ?_, herr⟩
  have hsource_card :=
    mckayWormaldGraphClass_doubleProfile_card_eq_sum_fiber_card
      i (D ⊔ SimpleGraph.edge x x') D hDG hiell hidouble hit
  have htarget_card :=
    mckayWormaldGraphClass_sparseTarget_card_eq_sum_edgeCompletedFiber_card
      i D x x' hiell hidouble hit hne hDx
  rw [htarget_card, hsource_card] at hratio
  simpa only [Nat.cast_sum] using hratio

end
end
end Games.FeigeKilian
