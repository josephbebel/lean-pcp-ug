import Games.FeigeKilian.McKayWormald.Lemma35.CapacityNonemptiness
import Games.FeigeKilian.McKayWormald.Lemma35.WAnchorRatio
import Games.FeigeKilian.McKayWormald.Lemma35.ZeroSafeAggregate

/-!
# McKay--Wormald: the `W(R)` aggregate and the selected-degree ratio in Lemma 3.5

This file completes the estimate of Lemma 3.5 of McKay--Wormald (*Asymptotic enumeration by degree
sequence of graphs with degrees `o(n^(1/2))`*) for `d`-regular pairings with no loops and no
triple links. Write `p(u) = (d - 2 deg_R u)(d - 2 deg_R u - 1)` for the residual-port weight of a
vertex, `M = nd/2` and `M₂ = n d (d - 1)`.

* For a fixed residual graph `R`, the sum of fibre sizes over `W(R)` is compared with the
  weights `p(w)`, after discarding the vertices `w` with fewer than two residual ports (whose
  fibres and main terms vanish).
* The exclusions in `W(R)` and `X(R)` are bounded, so that
  `S_X(R) / S_W(R) = M₂ / (2 p(v)) (1 + η_R)` with an explicit error
  (`mckayWormaldLemma35_sparseResidual_crossRatio_relativeError`).
* For `4 ≤ d = o(√n)` all scale hypotheses hold eventually, and the error tends to `0`.
* Summing over residual graphs and using the exact reindex of `Reindex` gives
  `n_r / n_(r-1) = (delta - r + 1) / r · 2 p / M₂ · (1 + η)`
  (`mckayWormaldSelectors_eventually_vertexDegreeFiber_ratio_relativeError`), and the telescoping
  product gives `n_r / n_0 = Q_v(r) (1 + ζ)`
  (`mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError`).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open scoped BigOperators
open scoped Topology

/-- On the vertices `w ∈ W(R)` with two residual ports, the doubled-edge main terms `A(w)` satisfy
`D · ∑ A(w) = p(v) · ∑ p(w)`, where `D = 8 (M - 2|E(R)|)(M - 2|E(R)| - 1)`. The hypothesis
`hsplit` says that every other `w ∈ W(R)` contributes a zero fibre and a zero main term. -/
theorem mckayWormaldLemma35_Wpos_mainTerm_sum_cross_product
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hsplit :
      ∀ w ∈ mckayWormaldLemma35W R,
        (2 ≤ d - 2 * R.1.degree w ∧
            0 < Fintype.card
              (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w))) ∨
          (d - 2 * R.1.degree w < 2 ∧
            Fintype.card
              (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) = 0 ∧
            mckayWormaldGraphClassRatioMainTerm
                (mckayWormaldDoubleProfileMultigraph R.1)
                (mckayWormaldDoubleEdgeMultigraph v w)
                (fun _ : Fin n => d) = 0))
    (hden :
      (8 : ℝ) *
          (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) *
        ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ) ≠ 0) :
    let Wpos := (mckayWormaldLemma35W R).filter
      (fun w => 2 ≤ d - 2 * R.1.degree w)
    let p : Fin n → ℝ := fun w =>
      ((d - 2 * R.1.degree w : ℕ) : ℝ) *
        (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
    let D : ℝ :=
      (8 : ℝ) *
          (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) *
        ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ)
    let A : Fin n → ℝ := fun w =>
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R.1)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d)
    D * (∑ w ∈ Wpos, A w) = p v * (∑ w ∈ Wpos, p w) := by
  dsimp only
  let Wpos := (mckayWormaldLemma35W R).filter
    (fun w => 2 ≤ d - 2 * R.1.degree w)
  let p : Fin n → ℝ := fun w =>
    ((d - 2 * R.1.degree w : ℕ) : ℝ) *
      (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
  let D : ℝ :=
    (8 : ℝ) *
        (((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) : ℝ) *
      ((((∑ _ : Fin n, d) / 2 - 2 * R.1.edgeFinset.card : ℕ) - 1 : ℕ) : ℝ)
  let A : Fin n → ℝ :=
    fun w =>
      mckayWormaldGraphClassRatioMainTerm
        (mckayWormaldDoubleProfileMultigraph R.1)
        (mckayWormaldDoubleEdgeMultigraph v w)
        (fun _ : Fin n => d)
  change D * (∑ w ∈ Wpos, A w) = p v * (∑ w ∈ Wpos, p w)
  have hsupport := mckayWormaldLemma35_W_capacity_split_sum_support R hsplit
  have hfull := mckayWormaldLemma35_W_mainTerm_sum_cross_product R hden
  dsimp only at hsupport hfull
  rw [hsupport.2.2, hsupport.2.1] at hfull
  exact hfull

/-- If the fibre over `R + vw₀` is nonempty for some `w₀ ∈ W(R)`, then `∑ p(w)` over the vertices
`w ∈ W(R)` with two residual ports is positive. -/
theorem mckayWormaldLemma35_Wpos_sum_pos_of_anchor
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀))) :
    let Wpos := (mckayWormaldLemma35W R).filter
      (fun w => 2 ≤ d - 2 * R.1.degree w)
    let p : Fin n → ℝ := fun w =>
      ((d - 2 * R.1.degree w : ℕ) : ℝ) *
        (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
    0 < ∑ w ∈ Wpos, p w := by
  dsimp only
  let Wpos := (mckayWormaldLemma35W R).filter
    (fun w => 2 ≤ d - 2 * R.1.degree w)
  let p : Fin n → ℝ := fun w =>
    ((d - 2 * R.1.degree w : ℕ) : ℝ) *
      (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
  change 0 < ∑ w ∈ Wpos, p w
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  have hcard₀ : (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hw₀'.2 (Ne.symm hw₀'.1)
  have hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := hcard₀.symm
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hports₀ := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀'.1) hw₀'.2 hiell hidouble₀' hit hfiber₀
  have hq₀ : 2 ≤ d - 2 * R.1.degree w₀ := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports₀.2
  have hw₀pos : w₀ ∈ Wpos := Finset.mem_filter.mpr ⟨hw₀, hq₀⟩
  have hp₀ : 0 < p w₀ := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w₀)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w₀)))
  have hnonneg : ∀ w ∈ Wpos, 0 ≤ p w := by
    intro w hw
    dsimp [p]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact Finset.sum_pos' hnonneg ⟨w₀, hw₀pos, hp₀⟩

/-- The share of one vertex `w₀` in the `W(R)` aggregate:
`N(w₀) / ∑ N(w) = p(w₀) / ∑ p(w) · (1 + η)` with `|η| ≤ ε / (1 - 2ε)`, the sums running over
the vertices of `W(R)` with two residual ports, provided the pointwise collision bounds hold at
scale `ε`. -/
theorem mckayWormaldLemma35_Wpos_reciprocal_sum_relativeError
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmass : ∀ w ∈ mckayWormaldLemma35W R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ + 3) ≤ M)
    (hsmall : ∀ w ∈ mckayWormaldLemma35W R,
      16 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ M)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hεsmall : 2 * ε < 1)
    (hεpoint : ∀ w ∈ (mckayWormaldLemma35W R).filter
        (fun w => 2 ≤ d - 2 * R.1.degree w),
      80 * (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) / M ≤ ε) :
    let Wpos := (mckayWormaldLemma35W R).filter
      (fun w => 2 ≤ d - 2 * R.1.degree w)
    let N : Fin n → ℝ := fun w =>
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun w =>
      ((d - 2 * R.1.degree w : ℕ) : ℝ) *
        (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
    ∃ η : ℝ,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w₀)) : ℝ) /
          (∑ w ∈ Wpos, N w) =
        p w₀ / (∑ w ∈ Wpos, p w) * (1 + η) ∧
      |η| ≤ ε / (1 - 2 * ε) := by
  dsimp only
  let Wpos := (mckayWormaldLemma35W R).filter
    (fun w => 2 ≤ d - 2 * R.1.degree w)
  let N : Fin n → ℝ := fun w =>
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
  let p : Fin n → ℝ := fun w =>
    ((d - 2 * R.1.degree w : ℕ) : ℝ) *
      (((d - 2 * R.1.degree w : ℕ) - 1 : ℕ) : ℝ)
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w₀))
  change ∃ η : ℝ,
    N₀ / (∑ w ∈ Wpos, N w) = p w₀ / (∑ w ∈ Wpos, p w) * (1 + η) ∧
      |η| ≤ ε / (1 - 2 * ε)
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  obtain ⟨hidouble₀, _, _, _⟩ :=
    mckayWormaldLemma35_W_double_edge_counts R v w₀ v w₀ hw₀' hw₀'
  obtain ⟨_, hqw₀, _⟩ := mckayWormaldLemma35_W_ordered_capacity_lower
    R hw₀' hw₀' hiell hit hidouble₀ hidouble₀ hfiber₀ hfiber₀
  have hw₀pos : w₀ ∈ Wpos := Finset.mem_filter.mpr ⟨hw₀, hqw₀⟩
  have hN₀ : 0 < N₀ := by
    dsimp [N₀]
    exact_mod_cast hfiber₀
  have hp : ∀ w ∈ Wpos, 0 < p w := by
    intro w hw
    have hq := (Finset.mem_filter.mp hw).2
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w)))
  have hP : 0 < p w₀ := hp w₀ hw₀pos
  have hPsum : 0 < ∑ w ∈ Wpos, p w := by
    have h := mckayWormaldLemma35_Wpos_sum_pos_of_anchor
      R w₀ hw₀ hiell hit hfiber₀
    dsimp only at h
    exact h
  have hfiberNat : ∀ w ∈ Wpos, 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) := by
    intro w hw
    have hwW : w ∈ mckayWormaldLemma35W R := (Finset.mem_filter.mp hw).1
    have hqw : 2 ≤ d - 2 * R.1.degree w := (Finset.mem_filter.mp hw).2
    have hw' : w ≠ v ∧ ¬ R.1.Adj v w := (Finset.mem_filter.mp hwW).2
    have hgraphComm :
        (R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀ =
          (R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge v w := by
      ext u z
      simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
    have hmassRaw :
        2 * (2 * R.1.edgeFinset.card +
          2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) + 3) ≤ M := by
      simpa only [mckayWormaldLemma35_W_commonGamma, hgraphComm] using
        hmass w hwW
    have hsmallRaw :
        16 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) ≤ M := by
      simpa only [mckayWormaldLemma35_W_commonGamma, hgraphComm] using
        hsmall w hwW
    by_cases hww₀ : w = w₀
    · subst w
      exact hfiber₀
    · exact mckayWormaldLemma35_W_targetFiber_card_pos_of_anchor
        R w₀ w hw₀'.1 hw'.1 hw₀'.2 hw'.2 hiell hidouble₀ hit hfiber₀ hM hport hg
        hmassRaw hsmallRaw hqw
  have hN : ∀ w ∈ Wpos, 0 < N w := by
    intro w hw
    change 0 < (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)
    exact_mod_cast (hfiberNat w hw)
  have hpoint : ∀ w ∈ Wpos, ∃ δ : ℝ,
      N₀ / N w = p w₀ / p w * (1 + δ) ∧
        |δ| ≤ ε := by
    intro w hw
    have hwW : w ∈ mckayWormaldLemma35W R := (Finset.mem_filter.mp hw).1
    have hNw := hN w hw
    have hfiberw := hfiberNat w hw
    by_cases hww₀ : w = w₀
    · subst w
      refine ⟨0, ?_, ?_⟩
      · rw [show N₀ = N w₀ by rfl, div_self (ne_of_gt hNw),
          div_self (ne_of_gt hP)]
        norm_num
      · rw [abs_zero]
        exact hε0
    · obtain ⟨δ, hEq, hδ⟩ := mckayWormaldLemma35_W_fixedResidual_anchor_ratio
        R w₀ w (Ne.symm hww₀) hw₀ hwW hiell hit hfiber₀ hfiberw hM hport hg
        (hmass w hwW) (hsmall w hwW)
      refine ⟨δ, ?_, ?_⟩
      · simpa only [N₀, N, p, mckayWormaldLemma35_W_fiberCard,
          mckayWormaldLemma35_W_weight] using hEq
      · exact hδ.trans (hεpoint w hw)
  exact mckayWormaldLemma35_reciprocal_sum_relativeError
    Wpos N p N₀ (p w₀) ε hN hp hN₀ hP hPsum hε0 hεsmall hpoint

/-- The quotient `P_X / (p(v) P_W)` of the weighted `X(R)` and `W(R)` sums equals
`T / (2 p(v)) · (1 + ζ)`, where `T = ∑_u p(u)`, with `|ζ| ≤ (T E_W + E_X) / (T P_W)` for the
explicit exclusion remainders `E_W`, `E_X`. -/
theorem mckayWormaldLemma35_residualPort_mainTerm_quotient_factorization
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hav : 0 <
      (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v : ℝ))
    (hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    ∃ ζ : ℝ,
      P_X / (a v * P_W) = T / (2 * a v) * (1 + ζ) ∧
        |ζ| ≤ (T * E_W + E_X) / (T * P_W) := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  change ∃ ζ : ℝ,
    P_X / (a v * P_W) = T / (2 * a v) * (1 + ζ) ∧
      |ζ| ≤ (T * E_W + E_X) / (T * P_W)
  have hPW' : 0 < P_W := by
    simpa only [P_W, a] using hPW
  have hXbound :
      0 ≤ T ^ 2 - 2 * P_X ∧ T ^ 2 - 2 * P_X ≤ E_X := by
    have hXraw := mckayWormaldLemma35_X_residualPortFactor_exclusion_bound R
    constructor
    · simpa only [a, T, P_X] using hXraw.1
    · simpa only [a, T, P_X, E_X] using hXraw.2
  have hWbound :
      0 ≤ P_W ∧ 0 ≤ T - P_W ∧ T - P_W ≤ E_W := by
    simpa only [a, T, P_W, E_W] using
      (mckayWormaldLemma35_W_residualPortFactor_exclusion_bound R)
  have hT : 0 < T := by linarith [hPW', hWbound.2.1]
  have hden : 0 < T * P_W := mul_pos hT hPW'
  let ζ : ℝ := 2 * P_X / (T * P_W) - 1
  have hζrepr :
      ζ = (T * (T - P_W) - (T ^ 2 - 2 * P_X)) / (T * P_W) := by
    dsimp [ζ]
    field_simp [ne_of_gt hden]
    ring
  have hnum :
      |T * (T - P_W) - (T ^ 2 - 2 * P_X)| ≤ T * E_W + E_X := by
    calc
      |T * (T - P_W) - (T ^ 2 - 2 * P_X)| =
          |T * (T - P_W) + (-(T ^ 2 - 2 * P_X))| := by ring_nf
      _ ≤ |T * (T - P_W)| + |-(T ^ 2 - 2 * P_X)| := abs_add_le _ _
      _ = |T * (T - P_W)| + |T ^ 2 - 2 * P_X| := by rw [abs_neg]
      _ = T * (T - P_W) + (T ^ 2 - 2 * P_X) := by
        rw [abs_of_nonneg (mul_nonneg hT.le hWbound.2.1),
          abs_of_nonneg hXbound.1]
      _ ≤ T * E_W + E_X := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hWbound.2.2 hT.le) hXbound.2
  refine ⟨ζ, ?_, ?_⟩
  · have hdenv : 0 < 2 * a v := mul_pos (by norm_num) hav
    have hζone : 1 + ζ = 2 * P_X / (T * P_W) := by
      dsimp [ζ]
      ring
    rw [hζone]
    field_simp [ne_of_gt hav, ne_of_gt hT, ne_of_gt hPW']
  · rw [hζrepr, abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right hnum hden.le

/-- If `T² - 2P ≤ E < T²`, then `T² / (2P) ≤ T² / (T² - E)`. -/
theorem mckayWormaldLemma35_X_exclusion_factor_le_of_strict
    {T P E : ℝ}
    (hrem : T ^ 2 - 2 * P ≤ E)
    (hE : E < T ^ 2) :
    T ^ 2 / (2 * P) ≤ T ^ 2 / (T ^ 2 - E) := by
  have hden : 0 < T ^ 2 - E := by linarith
  have hle : T ^ 2 - E ≤ 2 * P := by linarith
  exact div_le_div_of_nonneg_left (sq_nonneg T) hden hle

/-- If `0 ≤ T` and `T - P ≤ E < T`, then `T / P ≤ T / (T - E)`. -/
theorem mckayWormaldLemma35_W_exclusion_factor_le_of_strict
    {T P E : ℝ}
    (hT : 0 ≤ T)
    (hrem : T - P ≤ E)
    (hE : E < T) :
    T / P ≤ T / (T - E) := by
  have hden : 0 < T - E := by linarith
  have hle : T - E ≤ P := by linarith
  exact div_le_div_of_nonneg_left hT hden hle

/-- If `1 ≤ d` and `2 deg_R u ≤ d` for every vertex `u`, then `T = ∑_u p(u) = M₂ (1 + ρ)` with
`|ρ| ≤ (16d - 4)|E(R)| / M₂`. -/
theorem mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 1 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    ∃ ρ : ℝ,
      T = M2 * (1 + ρ) ∧
        |ρ| ≤ ((16 * (d : ℝ) - 4) * (R.1.edgeFinset.card : ℝ)) / M2 := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let Q : ℝ := ∑ u : Fin n, (R.1.degree u : ℝ) * (R.1.degree u : ℝ)
  change ∃ ρ : ℝ,
    T = M2 * (1 + ρ) ∧
      |ρ| ≤ ((16 * (d : ℝ) - 4) * e) / M2
  have hM2' : 0 < M2 := by
    simpa only [M2] using hM2
  have hmass :
      T = M2 - (8 * (d : ℝ) - 4) * e + 4 * Q := by
    simpa only [a, T, M2, e, Q] using
      (mckayWormaldLemma35_residualPortFactor_total_eq_regularM2_minus_residualCorrection
        R hcap)
  have hdeg :
      (∑ u : Fin n, (R.1.degree u : ℝ)) = 2 * e := by
    dsimp [e]
    exact_mod_cast R.1.sum_degrees_eq_twice_card_edges
  have he0 : 0 ≤ e := by
    dsimp [e]
    positivity
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.sum_nonneg (fun u _ => mul_self_nonneg _)
  have hQle : Q ≤ 2 * (d : ℝ) * e := by
    calc
      Q ≤ ∑ u : Fin n, (d : ℝ) * (R.1.degree u : ℝ) := by
        dsimp [Q]
        apply Finset.sum_le_sum
        intro u hu
        have hcapu := hcap u
        have hdu : R.1.degree u ≤ d := by omega
        have hdu' : (R.1.degree u : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast hdu
        exact mul_le_mul_of_nonneg_right hdu'
          (by exact_mod_cast (Nat.zero_le (R.1.degree u)))
      _ = (d : ℝ) * ∑ u : Fin n, (R.1.degree u : ℝ) := by
        rw [Finset.mul_sum]
      _ = (d : ℝ) * (2 * e) := by rw [hdeg]
      _ = 2 * (d : ℝ) * e := by ring
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : 0 ≤ (8 * (d : ℝ) - 4) * e := by
    exact mul_nonneg (by nlinarith) he0
  have hCabs :
      |(8 * (d : ℝ) - 4) * e - 4 * Q| ≤
        (16 * (d : ℝ) - 4) * e := by
    calc
      |(8 * (d : ℝ) - 4) * e - 4 * Q| =
          |(8 * (d : ℝ) - 4) * e + (-(4 * Q))| := by ring_nf
      _ ≤ |(8 * (d : ℝ) - 4) * e| + |-(4 * Q)| := abs_add_le _ _
      _ = (8 * (d : ℝ) - 4) * e + 4 * Q := by
        rw [abs_of_nonneg hA0, abs_neg,
          abs_of_nonneg (mul_nonneg (by norm_num) hQ0)]
      _ ≤ (8 * (d : ℝ) - 4) * e + 4 * (2 * (d : ℝ) * e) := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hQle
          (show (0 : ℝ) ≤ 4 by norm_num))
      _ = (16 * (d : ℝ) - 4) * e := by ring
  let C : ℝ := (8 * (d : ℝ) - 4) * e - 4 * Q
  have hTC : T = M2 - C := by
    calc
      T = M2 - (8 * (d : ℝ) - 4) * e + 4 * Q := hmass
      _ = M2 - C := by dsimp [C]; ring
  have hCabs' : |C| ≤ (16 * (d : ℝ) - 4) * e := by
    simpa only [C] using hCabs
  let ρ : ℝ := -C / M2
  refine ⟨ρ, ?_, ?_⟩
  · dsimp [ρ]
    rw [hTC]
    field_simp [ne_of_gt hM2']
    ring
  · dsimp [ρ]
    calc
      |(-C) / M2| = |C| / M2 := by
        rw [abs_div, abs_neg, abs_of_pos hM2']
      _ ≤ ((16 * (d : ℝ) - 4) * e) / M2 :=
        div_le_div_of_nonneg_right hCabs' hM2'.le

/-- Under the scale bounds `32 d |E(R)| ≤ M₂` and `256 d³ ≤ M₂`, the `X(R)` exclusion remainder
`E_X` is smaller than `T²`. -/
theorem mckayWormaldLemma35_X_exclusion_strict_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 1 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscale : 32 * (d : ℝ) * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegree : 256 * (d : ℝ) ^ 3 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
    E_X < T ^ 2 := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let e : ℝ := R.1.edgeFinset.card
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T + 2 * e * ((d : ℝ) ^ 2) ^ 2
  change E_X < T ^ 2
  have hM2' : 0 < M2 := by
    simpa only [M2] using hM2
  have hscale' : 32 * (d : ℝ) * e ≤ M2 := by
    simpa only [e, M2] using hscale
  have hdegree' : 256 * (d : ℝ) ^ 3 ≤ M2 := by
    simpa only [M2] using hdegree
  obtain ⟨rho, hTeq, hρ⟩ :=
    mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
      R hd hcap hM2
  have hTeq' : T = M2 * (1 + rho) := by
    simpa only [a, T, M2] using hTeq
  have hρ' : |rho| ≤ (16 * (d : ℝ) - 4) * e / M2 := by
    simpa only [M2, e] using hρ
  have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
  have hd3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
  have hcoef : 16 * (d : ℝ) - 4 ≤ 16 * (d : ℝ) := by linarith
  have hcoef0 : 0 ≤ 16 * (d : ℝ) - 4 := by
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have he : 0 ≤ e := by
    dsimp [e]
    positivity
  have hrem : (16 * (d : ℝ) - 4) * e ≤ 16 * (d : ℝ) * e :=
    mul_le_mul_of_nonneg_right hcoef he
  have hratio : (16 * (d : ℝ) - 4) * e / M2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hM2').2
    nlinarith
  have hrho'' : |rho| ≤ (1 : ℝ) / 2 := hρ'.trans hratio
  have hρlow : -(1 : ℝ) / 2 ≤ rho := by
    have h := neg_le_of_abs_le hrho''
    linarith
  have hρup : rho ≤ (1 : ℝ) / 2 :=
    (le_abs_self rho).trans hrho''
  have hTlow : M2 / 2 ≤ T := by
    rw [hTeq']
    nlinarith
  have hTup : T ≤ 3 * M2 / 2 := by
    rw [hTeq']
    nlinarith
  have hfirst :
      3 * (d : ℝ) ^ 2 * T ≤ (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 := by
    have h := mul_le_mul_of_nonneg_left hTup
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hd2)
    nlinarith
  have hepart :
      2 * e * (d : ℝ) ^ 4 ≤ M2 * (d : ℝ) ^ 3 / 16 := by
    have h := mul_le_mul_of_nonneg_left hscale'
      (div_nonneg hd3 (by norm_num : (0 : ℝ) ≤ 16))
    nlinarith
  have hEupper :
      3 * (d : ℝ) ^ 2 * T + 2 * e * (d : ℝ) ^ 4 ≤
        (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 + M2 * (d : ℝ) ^ 3 / 16 :=
    add_le_add hfirst hepart
  have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h := mul_le_mul_of_nonneg_left hdreal (sq_nonneg (d : ℝ))
    nlinarith
  have hM2d2 : 256 * (d : ℝ) ^ 2 ≤ M2 := by
    nlinarith [hdegree', hd23]
  have hfirstM2 :
      (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 ≤ (9 / 512 : ℝ) * M2 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hM2d2
      (div_nonneg hM2'.le (by norm_num : (0 : ℝ) ≤ 256))
    nlinarith
  have hthirdM2 : M2 * (d : ℝ) ^ 3 / 16 ≤
      (1 / 4096 : ℝ) * M2 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdegree'
      (div_nonneg hM2'.le (by norm_num : (0 : ℝ) ≤ 4096))
    nlinarith
  have hprod : 0 ≤ (T - M2 / 2) * (T + M2 / 2) := by
    have hleft : 0 ≤ T - M2 / 2 := by linarith
    have hright : 0 ≤ T + M2 / 2 := by linarith
    exact mul_nonneg hleft hright
  have hTlowSq : M2 ^ 2 / 4 ≤ T ^ 2 := by
    nlinarith only [hprod]
  have hM2sq : 0 < M2 ^ 2 := sq_pos_of_pos hM2'
  dsimp [E_X]
  nlinarith only [hEupper, hfirstM2, hthirdM2, hTlowSq, hM2sq]

/-- Under the same scale bounds, `T² / (2 P_X) ≤ 2`. -/
theorem mckayWormaldLemma35_X_exclusion_factor_le_two_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 1 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscale : 32 * (d : ℝ) * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegree : 256 * (d : ℝ) ^ 3 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2
    T ^ 2 / (2 * P_X) ≤ 2 := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2
  let e : ℝ := R.1.edgeFinset.card
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * e * ((d : ℝ) ^ 2) ^ 2
  change T ^ 2 / (2 * P_X) ≤ 2
  have hrem : T ^ 2 - 2 * P_X ≤ E_X := by
    simpa only [a, T, P_X, E_X] using
      (mckayWormaldLemma35_X_residualPortFactor_exclusion_bound R).2
  have hM2' : 0 < M2 := by
    simpa only [M2] using hM2
  have hscale' : 32 * (d : ℝ) * e ≤ M2 := by
    simpa only [e, M2] using hscale
  have hdegree' : 256 * (d : ℝ) ^ 3 ≤ M2 := by
    simpa only [M2] using hdegree
  obtain ⟨rho, hTeq, hρ⟩ :=
    mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
      R hd hcap hM2
  have hTeq' : T = M2 * (1 + rho) := by
    simpa only [a, T, M2] using hTeq
  have hρ' : |rho| ≤ (16 * (d : ℝ) - 4) * e / M2 := by
    simpa only [M2, e] using hρ
  have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
  have hd3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
  have hcoef : 16 * (d : ℝ) - 4 ≤ 16 * (d : ℝ) := by linarith
  have hcoef0 : 0 ≤ 16 * (d : ℝ) - 4 := by
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have he : 0 ≤ e := by
    dsimp [e]
    positivity
  have hremMass : (16 * (d : ℝ) - 4) * e ≤ 16 * (d : ℝ) * e :=
    mul_le_mul_of_nonneg_right hcoef he
  have hratio : (16 * (d : ℝ) - 4) * e / M2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hM2').2
    nlinarith
  have hrho'' : |rho| ≤ (1 : ℝ) / 2 := hρ'.trans hratio
  have hρlow : -(1 : ℝ) / 2 ≤ rho := by
    have h := neg_le_of_abs_le hrho''
    linarith
  have hTlow : M2 / 2 ≤ T := by
    rw [hTeq']
    nlinarith
  have hTup : T ≤ 3 * M2 / 2 := by
    rw [hTeq']
    have hρup : rho ≤ (1 : ℝ) / 2 :=
      (le_abs_self rho).trans hrho''
    nlinarith
  have hfirst :
      3 * (d : ℝ) ^ 2 * T ≤ (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 := by
    have h := mul_le_mul_of_nonneg_left hTup
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hd2)
    nlinarith
  have hepart :
      2 * e * (d : ℝ) ^ 4 ≤ M2 * (d : ℝ) ^ 3 / 16 := by
    have h := mul_le_mul_of_nonneg_left hscale'
      (div_nonneg hd3 (by norm_num : (0 : ℝ) ≤ 16))
    nlinarith
  have hEupper :
      3 * (d : ℝ) ^ 2 * T + 2 * e * (d : ℝ) ^ 4 ≤
        (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 + M2 * (d : ℝ) ^ 3 / 16 :=
    add_le_add hfirst hepart
  have hd23 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h := mul_le_mul_of_nonneg_left hdreal (sq_nonneg (d : ℝ))
    nlinarith
  have hM2d2 : 256 * (d : ℝ) ^ 2 ≤ M2 := by
    nlinarith [hdegree', hd23]
  have hfirstM2 :
      (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 ≤ (9 / 512 : ℝ) * M2 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hM2d2
      (by positivity : (0 : ℝ) ≤ 9 * M2 / 512)
    calc
      (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 =
          (9 * M2 / 512) * (256 * (d : ℝ) ^ 2) := by ring
      _ ≤ (9 * M2 / 512) * M2 := by
        exact h
      _ = (9 / 512 : ℝ) * M2 ^ 2 := by ring
  have hthirdM2 : M2 * (d : ℝ) ^ 3 / 16 ≤
      (1 / 4096 : ℝ) * M2 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hdegree'
      (by positivity : (0 : ℝ) ≤ M2 / 4096)
    calc
      M2 * (d : ℝ) ^ 3 / 16 =
          (M2 / 4096) * (256 * (d : ℝ) ^ 3) := by ring
      _ ≤ (M2 / 4096) * M2 := by
        exact h
      _ = (1 / 4096 : ℝ) * M2 ^ 2 := by ring
  have hprod : 0 ≤ (T - M2 / 2) * (T + M2 / 2) := by
    have hleft : 0 ≤ T - M2 / 2 := by linarith
    have hright : 0 ≤ T + M2 / 2 := by linarith
    exact mul_nonneg hleft hright
  have hTlowSq : M2 ^ 2 / 4 ≤ T ^ 2 := by
    nlinarith only [hprod]
  have hEhalf : E_X ≤ T ^ 2 / 2 := by
    dsimp [E_X]
    calc
      3 * (d : ℝ) ^ 2 * T + 2 * e * ((d : ℝ) ^ 2) ^ 2 ≤
      (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 + M2 * (d : ℝ) ^ 3 / 16 := by
        calc
          3 * (d : ℝ) ^ 2 * T + 2 * e * ((d : ℝ) ^ 2) ^ 2 =
              3 * (d : ℝ) ^ 2 * T + 2 * e * (d : ℝ) ^ 4 := by ring
          _ ≤ (9 / 2 : ℝ) * (d : ℝ) ^ 2 * M2 + M2 * (d : ℝ) ^ 3 / 16 :=
            hEupper
      _ ≤ (9 / 512 : ℝ) * M2 ^ 2 +
          (1 / 4096 : ℝ) * M2 ^ 2 :=
        add_le_add hfirstM2 hthirdM2
      _ ≤ M2 ^ 2 / 8 := by
        nlinarith [sq_nonneg M2]
      _ ≤ T ^ 2 / 2 := by
        calc
          M2 ^ 2 / 8 = (M2 ^ 2 / 4) * (1 / 2 : ℝ) := by ring
          _ ≤ T ^ 2 * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hTlowSq (by norm_num)
          _ = T ^ 2 / 2 := by ring
  have hTpos : 0 < T := by
    have : 0 < M2 / 2 := by positivity
    linarith
  have hE : E_X < T ^ 2 := by
    have hT2 : 0 < T ^ 2 := sq_pos_of_pos hTpos
    calc
      E_X ≤ T ^ 2 / 2 := hEhalf
      _ < T ^ 2 := by nlinarith only [hT2]
  have hfactor := mckayWormaldLemma35_X_exclusion_factor_le_of_strict hrem hE
  have hquot : T ^ 2 / (T ^ 2 - E_X) ≤ 2 := by
    have hden : 0 < T ^ 2 - E_X := by linarith only [hE]
    apply (div_le_iff₀ hden).2
    nlinarith only [hEhalf]
  exact hfactor.trans hquot

/-- Under the scale bounds `32 d² |E(R)| ≤ M₂` and `8 d² ≤ M₂`, the `W(R)` exclusion remainder
`E_W = (deg_R v + 1) d²` is smaller than `T`. -/
theorem mckayWormaldLemma35_W_exclusion_strict_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 1 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscale : 32 * (d : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegree : 8 * (d : ℝ) ^ 2 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    E_W < T := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let e : ℝ := R.1.edgeFinset.card
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  change E_W < T
  have hM2' : 0 < M2 := by
    simpa only [M2] using hM2
  have hscale' : 32 * (d : ℝ) ^ 2 * e ≤ M2 := by
    simpa only [e, M2] using hscale
  have hdegree' : 8 * (d : ℝ) ^ 2 ≤ M2 := by
    simpa only [M2] using hdegree
  obtain ⟨rho, hTeq, hρ⟩ :=
    mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
      R hd hcap hM2
  have hTeq' : T = M2 * (1 + rho) := by
    simpa only [a, T, M2] using hTeq
  have hρ' : |rho| ≤ (16 * (d : ℝ) - 4) * e / M2 := by
    simpa only [M2, e] using hρ
  have he : 0 ≤ e := by
    dsimp [e]
    positivity
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 ≤ (d : ℝ) := by linarith
  have hdd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h := mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ d - 1)
    nlinarith
  have hde : (d : ℝ) * e ≤ (d : ℝ) ^ 2 * e :=
    mul_le_mul_of_nonneg_right hdd2 he
  have hscaleWeak : 32 * (d : ℝ) * e ≤ M2 := by
    nlinarith [hscale', hde]
  have hcoef : 16 * (d : ℝ) - 4 ≤ 16 * (d : ℝ) := by linarith
  have hrem : (16 * (d : ℝ) - 4) * e ≤ 16 * (d : ℝ) * e :=
    mul_le_mul_of_nonneg_right hcoef he
  have hratio : (16 * (d : ℝ) - 4) * e / M2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hM2').2
    nlinarith
  have hrho'' : |rho| ≤ (1 : ℝ) / 2 := hρ'.trans hratio
  have hρlow : -(1 : ℝ) / 2 ≤ rho := by
    have h := neg_le_of_abs_le hrho''
    linarith
  have hTlow : M2 / 2 ≤ T := by
    rw [hTeq']
    nlinarith
  have hdeg : (R.1.degree v : ℝ) ≤ e := by
    have hdeg' : (R.1.degree v : ℝ) ≤ (R.1.edgeFinset.card : ℝ) := by
      exact_mod_cast (SimpleGraph.degree_le_card_edgeFinset R.1 v)
    simpa only [e] using hdeg'
  have hEbound : E_W ≤ (e + 1) * (d : ℝ) ^ 2 := by
    dsimp [E_W]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [add_comm] using add_le_add_right hdeg 1) (sq_nonneg _)
  have hepart : e * (d : ℝ) ^ 2 ≤ M2 / 32 := by
    have h := mul_le_mul_of_nonneg_left hscale'
      (by norm_num : (0 : ℝ) ≤ 1 / 32)
    nlinarith
  have hdegreePart : (d : ℝ) ^ 2 ≤ M2 / 8 := by
    nlinarith
  have hEupper : E_W ≤ (5 / 32 : ℝ) * M2 := by
    have hsum : (e + 1) * (d : ℝ) ^ 2 ≤ M2 / 32 + M2 / 8 := by
      calc
        (e + 1) * (d : ℝ) ^ 2 = e * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by ring
        _ ≤ M2 / 32 + M2 / 8 := add_le_add hepart hdegreePart
    nlinarith [hEbound, hsum]
  nlinarith [hEupper, hTlow, hM2']

/-- Under the same scale bounds, `T / P_W ≤ 2`. -/
theorem mckayWormaldLemma35_W_exclusion_factor_le_two_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 1 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscale : 32 * (d : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegree : 8 * (d : ℝ) ^ 2 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
    T / P_W ≤ 2 := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
  let e : ℝ := R.1.edgeFinset.card
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  change T / P_W ≤ 2
  have hrem : T - P_W ≤ E_W := by
    simpa only [a, T, P_W, E_W] using
      (mckayWormaldLemma35_W_residualPortFactor_exclusion_bound R).2.2
  have hM2' : 0 < M2 := by
    simpa only [M2] using hM2
  have hscale' : 32 * (d : ℝ) ^ 2 * e ≤ M2 := by
    simpa only [e, M2] using hscale
  have hdegree' : 8 * (d : ℝ) ^ 2 ≤ M2 := by
    simpa only [M2] using hdegree
  obtain ⟨rho, hTeq, hρ⟩ :=
    mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
      R hd hcap hM2
  have hTeq' : T = M2 * (1 + rho) := by
    simpa only [a, T, M2] using hTeq
  have hρ' : |rho| ≤ (16 * (d : ℝ) - 4) * e / M2 := by
    simpa only [M2, e] using hρ
  have hcoef : 16 * (d : ℝ) - 4 ≤ 16 * (d : ℝ) := by linarith
  have he : 0 ≤ e := by
    dsimp [e]
    positivity
  have hratio : (16 * (d : ℝ) - 4) * e / M2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hM2').2
    have hremMass := mul_le_mul_of_nonneg_right hcoef he
    nlinarith
  have hrho'' : |rho| ≤ (1 : ℝ) / 2 := hρ'.trans hratio
  have hρlow : -(1 : ℝ) / 2 ≤ rho := by
    have h := neg_le_of_abs_le hrho''
    linarith
  have hTlow : M2 / 2 ≤ T := by
    rw [hTeq']
    nlinarith
  have hTpos : 0 < T := by
    have : 0 < M2 / 2 := by positivity
    linarith
  have hdeg : (R.1.degree v : ℝ) ≤ e := by
    have hdeg' : (R.1.degree v : ℝ) ≤ (R.1.edgeFinset.card : ℝ) := by
      exact_mod_cast (SimpleGraph.degree_le_card_edgeFinset R.1 v)
    simpa only [e] using hdeg'
  have hEbound : E_W ≤ (e + 1) * (d : ℝ) ^ 2 := by
    dsimp [E_W]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [add_comm] using add_le_add_right hdeg 1) (sq_nonneg _)
  have hepart : e * (d : ℝ) ^ 2 ≤ M2 / 32 := by
    have h := mul_le_mul_of_nonneg_left hscale'
      (by norm_num : (0 : ℝ) ≤ 1 / 32)
    nlinarith
  have hdegreePart : (d : ℝ) ^ 2 ≤ M2 / 8 := by
    nlinarith
  have hEupper : E_W ≤ (5 / 32 : ℝ) * M2 := by
    have hsum : (e + 1) * (d : ℝ) ^ 2 ≤ M2 / 32 + M2 / 8 := by
      calc
        (e + 1) * (d : ℝ) ^ 2 = e * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by ring
        _ ≤ M2 / 32 + M2 / 8 := add_le_add hepart hdegreePart
    nlinarith [hEbound, hsum]
  have hEhalf : E_W ≤ T / 2 := by
    calc
      E_W ≤ (5 / 32 : ℝ) * M2 := hEupper
      _ ≤ M2 / 4 := by nlinarith [hM2']
      _ ≤ T / 2 := by nlinarith [hTlow]
  have hE : E_W < T := by
    nlinarith only [hEhalf, hTpos]
  have hfactor := mckayWormaldLemma35_W_exclusion_factor_le_of_strict
    hTpos.le hrem hE
  have hquot : T / (T - E_W) ≤ 2 := by
    have hden : 0 < T - E_W := by linarith only [hE]
    apply (div_le_iff₀ hden).2
    nlinarith only [hEhalf]
  exact hfactor.trans hquot

/-- Under the scale bounds, the exclusion error `(T E_W + E_X) / (T P_W)` of
`mckayWormaldLemma35_residualPort_mainTerm_quotient_factorization` is at most
`7 d³ / M₂ + 16 |E(R)| d⁴ / M₂²`. -/
theorem mckayWormaldLemma35_main_exclusion_error_le_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 4 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscale : 32 * (d : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegree : 8 * (d : ℝ) ^ 2 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    let e : ℝ := R.1.edgeFinset.card
    let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
    ε_main ≤ 7 * (d : ℝ) ^ 3 / M2 +
      16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
  change ε_main ≤ 7 * (d : ℝ) ^ 3 / M2 +
    16 * e * (d : ℝ) ^ 4 / M2 ^ 2
  have hM2' : 0 < M2 := by
    simpa only [M2] using hM2
  have hscale' : 32 * (d : ℝ) ^ 2 * e ≤ M2 := by
    simpa only [e, M2] using hscale
  have hdegree' : 8 * (d : ℝ) ^ 2 ≤ M2 := by
    simpa only [M2] using hdegree
  have hPW' : 0 < P_W := by
    simpa only [P_W] using hPW
  have hfactorRaw :=
    mckayWormaldLemma35_W_exclusion_factor_le_two_of_scale
      R (by omega : 1 ≤ d) hcap hM2 hscale hdegree
  have hfactor : T / P_W ≤ 2 := by
    simpa only [a, T, P_W] using hfactorRaw
  obtain ⟨rho, hTeq, hρ⟩ :=
    mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
      R (by omega : 1 ≤ d) hcap hM2
  have hTeq' : T = M2 * (1 + rho) := by
    simpa only [a, T, M2] using hTeq
  have hρ' : |rho| ≤ (16 * (d : ℝ) - 4) * e / M2 := by
    simpa only [M2, e] using hρ
  have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 ≤ e := by
    dsimp [e]
    exact_mod_cast (Nat.zero_le R.1.edgeFinset.card)
  have hdele : (d : ℝ) * e ≤ (d : ℝ) ^ 2 * e := by
    have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (d : ℝ)]
    exact mul_le_mul_of_nonneg_right hdle he
  have hrem₁ : (16 * (d : ℝ) - 4) * e ≤ 16 * (d : ℝ) * e := by
    have hcoef : 16 * (d : ℝ) - 4 ≤ 16 * (d : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right hcoef he
  have hrem₂ : 16 * (d : ℝ) * e ≤ 16 * (d : ℝ) ^ 2 * e := by
    have h := mul_le_mul_of_nonneg_left hdele
      (by norm_num : (0 : ℝ) ≤ 16)
    nlinarith
  have hrem : (16 * (d : ℝ) - 4) * e ≤ M2 / 2 := by
    nlinarith [hscale', hrem₁, hrem₂]
  have hratio : (16 * (d : ℝ) - 4) * e / M2 ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hM2').2
    nlinarith [hrem]
  have hrho'' : |rho| ≤ (1 : ℝ) / 2 := hρ'.trans hratio
  have hρlow : -(1 : ℝ) / 2 ≤ rho := by
    have h := neg_le_of_abs_le hrho''
    linarith
  have hTlow : M2 / 2 ≤ T := by
    rw [hTeq']
    nlinarith
  have hTpos : 0 < T := by
    have hhalf : 0 < M2 / 2 := by positivity
    linarith
  have hdegcap : 2 * (R.1.degree v : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hcap v
  have hdegplus : (R.1.degree v : ℝ) + 1 ≤ (d : ℝ) := by
    nlinarith
  have hEW0 : 0 ≤ E_W := by
    dsimp [E_W]
    positivity
  have hEWle : E_W ≤ (d : ℝ) ^ 3 := by
    dsimp [E_W]
    calc
      ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2 ≤
          (d : ℝ) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hdegplus (sq_nonneg _)
      _ = (d : ℝ) ^ 3 := by ring
  have hEX0 : 0 ≤ E_X := by
    dsimp [E_X]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hTpos.le)
      (mul_nonneg (mul_nonneg (by norm_num) he) (sq_nonneg _))
  have hB0 : 0 ≤ E_W + E_X / T := by
    exact add_nonneg hEW0 (div_nonneg hEX0 hTpos.le)
  have hfactor' : T ≤ 2 * P_W := by
    exact (div_le_iff₀ hPW').mp hfactor
  have hinv : 1 / P_W ≤ 2 / T := by
    apply (div_le_iff₀ hPW').2
    calc
      1 ≤ (2 * P_W) / T := (le_div_iff₀ hTpos).2 (by simpa using hfactor')
      _ = (2 / T) * P_W := by ring
  have hrewrite : ε_main = (E_W + E_X / T) * (1 / P_W) := by
    dsimp [ε_main]
    field_simp [ne_of_gt hTpos, ne_of_gt hPW']
  have hupper : ε_main ≤ (E_W + E_X / T) * (2 / T) := by
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hinv hB0
  have hTlowSq : M2 ^ 2 / 4 ≤ T ^ 2 := by
    have hprod : 0 ≤ (T - M2 / 2) * (T + M2 / 2) := by
      exact mul_nonneg (by linarith) (by nlinarith [hM2'])
    nlinarith only [hprod]
  have hEWterm : 2 * E_W / T ≤ 4 * (d : ℝ) ^ 3 / M2 := by
    have hnum : 2 * E_W ≤ 2 * (d : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hEWle (by norm_num)
    calc
      2 * E_W / T ≤ 2 * (d : ℝ) ^ 3 / T :=
        div_le_div_of_nonneg_right hnum hTpos.le
      _ ≤ 2 * (d : ℝ) ^ 3 / (M2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hTlow
      _ = 4 * (d : ℝ) ^ 3 / M2 := by
        field_simp [ne_of_gt hM2']
        norm_num
  have hEXsplit : 2 * E_X / T ^ 2 =
      6 * (d : ℝ) ^ 2 / T + 4 * e * (d : ℝ) ^ 4 / T ^ 2 := by
    dsimp [E_X]
    field_simp [ne_of_gt hTpos]
    ring
  have hEXfirst : 6 * (d : ℝ) ^ 2 / T ≤
      12 * (d : ℝ) ^ 2 / M2 := by
    calc
      6 * (d : ℝ) ^ 2 / T ≤ 6 * (d : ℝ) ^ 2 / (M2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hTlow
      _ = 12 * (d : ℝ) ^ 2 / M2 := by
        field_simp [ne_of_gt hM2']
        norm_num
  have hEXsecond : 4 * e * (d : ℝ) ^ 4 / T ^ 2 ≤
      16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
    calc
      4 * e * (d : ℝ) ^ 4 / T ^ 2 ≤
          4 * e * (d : ℝ) ^ 4 / (M2 ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hTlowSq
      _ = 16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
        field_simp [ne_of_gt hM2']
        ring
  have hdegreeTerm : 12 * (d : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 3 := by
    have hnonneg : 0 ≤ 3 * (d : ℝ) ^ 2 * ((d : ℝ) - 4) := by positivity
    calc
      12 * (d : ℝ) ^ 2 =
          3 * (d : ℝ) ^ 3 - 3 * (d : ℝ) ^ 2 * ((d : ℝ) - 4) := by ring
      _ ≤ 3 * (d : ℝ) ^ 3 := by linarith only [hnonneg]
  have hdegreeTerm' : 12 * (d : ℝ) ^ 2 / M2 ≤
      3 * (d : ℝ) ^ 3 / M2 :=
    div_le_div_of_nonneg_right hdegreeTerm hM2'.le
  calc
    ε_main ≤ (E_W + E_X / T) * (2 / T) := hupper
    _ = 2 * E_W / T + 2 * E_X / T ^ 2 := by
      field_simp [ne_of_gt hTpos]
    _ ≤ 4 * (d : ℝ) ^ 3 / M2 +
        12 * (d : ℝ) ^ 2 / M2 +
        16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
      rw [hEXsplit]
      calc
        2 * E_W / T +
              (6 * (d : ℝ) ^ 2 / T +
                4 * e * (d : ℝ) ^ 4 / T ^ 2) ≤
            4 * (d : ℝ) ^ 3 / M2 +
              (12 * (d : ℝ) ^ 2 / M2 +
                16 * e * (d : ℝ) ^ 4 / M2 ^ 2) :=
          add_le_add hEWterm (add_le_add hEXfirst hEXsecond)
        _ = 4 * (d : ℝ) ^ 3 / M2 +
              12 * (d : ℝ) ^ 2 / M2 +
              16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by ring
    _ ≤ 7 * (d : ℝ) ^ 3 / M2 +
        16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
      calc
        4 * (d : ℝ) ^ 3 / M2 +
              12 * (d : ℝ) ^ 2 / M2 +
              16 * e * (d : ℝ) ^ 4 / M2 ^ 2 ≤
              4 * (d : ℝ) ^ 3 / M2 +
              3 * (d : ℝ) ^ 3 / M2 +
              16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
          calc
            4 * (d : ℝ) ^ 3 / M2 +
                  12 * (d : ℝ) ^ 2 / M2 +
                  16 * e * (d : ℝ) ^ 4 / M2 ^ 2 =
                4 * (d : ℝ) ^ 3 / M2 +
                  (12 * (d : ℝ) ^ 2 / M2 +
                    16 * e * (d : ℝ) ^ 4 / M2 ^ 2) := by ring
            _ ≤ 4 * (d : ℝ) ^ 3 / M2 +
                  (3 * (d : ℝ) ^ 3 / M2 +
                    16 * e * (d : ℝ) ^ 4 / M2 ^ 2) :=
              add_le_add (le_refl _)
                (add_le_add_left hdegreeTerm'
                  (16 * e * (d : ℝ) ^ 4 / M2 ^ 2))
            _ = 4 * (d : ℝ) ^ 3 / M2 +
                  3 * (d : ℝ) ^ 3 / M2 +
                  16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by ring
    _ = 7 * (d : ℝ) ^ 3 / M2 +
              16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by ring

/-- A single bound `4|E(R)| + 1280 g (g + ell) + 6 ≤ M`, with `g` the maximum degree and `ell` the
maximum degree of the looped support of `R`, implies all the pointwise collision hypotheses used
for `X(R)` and `W(R)`, and the bounds on `ε_W = 320 g (g + ell) / M`. -/
theorem mckayWormaldLemma35_sparseResidual_uniform_error_inputs_of_scale
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hM : 0 < M)
    (hbudget :
      4 * R.1.edgeFinset.card +
          1280 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldLoopedSimpleGraphSupport R.1))) +
        6 ≤ M) :
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let q : ℕ := g * (g + ell)
    let ε_W : ℝ := 320 * (q : ℝ) / M
    (2 * R.1.edgeFinset.card + 2 ≤ M) ∧
      (∀ xx ∈ mckayWormaldLemma35X R,
        2 * (2 * R.1.edgeFinset.card +
          2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) + 3) ≤ M) ∧
      (∀ xx ∈ mckayWormaldLemma35X R,
        16 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) ≤ M) ∧
      (∀ w ∈ mckayWormaldLemma35W R,
        2 * (2 * R.1.edgeFinset.card +
          2 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ + 3) ≤ M) ∧
      (∀ w ∈ mckayWormaldLemma35W R,
        16 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ M) ∧
      0 ≤ ε_W ∧ 2 * ε_W < 1 ∧
      (∀ w ∈ (mckayWormaldLemma35W R).filter
          (fun w => 2 ≤ d - 2 * R.1.degree w),
        80 * (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) / M ≤ ε_W) := by
  dsimp only
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let q : ℕ := g * (g + ell)
  let ε_W : ℝ := 320 * (q : ℝ) / M
  have hbudget' : 4 * R.1.edgeFinset.card + 1280 * q + 6 ≤ M := by
    simpa only [g, ell, q] using hbudget
  have hcollisionX : ∀ xx : Fin n × Fin n,
      mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ 4 * q := by
    intro xx
    have h := mckayWormaldLemma35_X_collisionScale_le_four_degreeScale
      R.1 v w₀ xx.1 xx.2 hg
    simpa only [g, ell, q] using h
  have hcollisionW : ∀ w : Fin n,
      mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ 4 * q := by
    intro w
    have h := mckayWormaldLemma35_X_collisionScale_le_four_degreeScale
      R.1 v w v w₀ hg
    simpa only [mckayWormaldLemma35_W_commonGamma, g, ell, q] using h
  have hscale : 2 * R.1.edgeFinset.card + 2 ≤ M := by
    omega
  have hmassX : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M := by
    intro xx hxx
    have hγ := hcollisionX xx
    omega
  have hsmallX : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M := by
    intro xx hxx
    have hγ := hcollisionX xx
    omega
  have hmassW : ∀ w ∈ mckayWormaldLemma35W R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ + 3) ≤ M := by
    intro w hw
    have hγ := hcollisionW w
    omega
  have hsmallW : ∀ w ∈ mckayWormaldLemma35W R,
      16 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ M := by
    intro w hw
    have hγ := hcollisionW w
    omega
  have hMreal : (0 : ℝ) < M := by
    exact_mod_cast hM
  have hqreal : 0 ≤ (q : ℝ) := by positivity
  have hqMreal : 1280 * (q : ℝ) ≤ M := by
    exact_mod_cast (show 1280 * q ≤ M by omega)
  have hεW0 : 0 ≤ ε_W := by
    dsimp [ε_W]
    exact div_nonneg (by positivity) hMreal.le
  have hεWsmall : 2 * ε_W < 1 := by
    dsimp [ε_W]
    calc
      2 * (320 * (q : ℝ) / M) = 640 * (q : ℝ) / M := by ring
      _ < 1 := by
        apply (div_lt_iff₀ hMreal).2
        nlinarith
  have hεpoint : ∀ w ∈ (mckayWormaldLemma35W R).filter
      (fun w => 2 ≤ d - 2 * R.1.degree w),
      80 * (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) / M ≤ ε_W := by
    intro w hw
    have hγ := hcollisionW w
    have hγreal :
        (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) ≤ 4 * (q : ℝ) := by
      exact_mod_cast hγ
    dsimp [ε_W]
    apply (div_le_div_of_nonneg_right ?_ hMreal.le)
    nlinarith
  exact ⟨hscale, hmassX, hsmallX, hmassW, hsmallW, hεW0, hεWsmall, hεpoint⟩

/-- The total relative error of the fixed-residual cross-ratio, composed from the `X(R)` error, the
`W(R)` error, the exclusion error and the mass error, is at most
`3a + (b + b²) + 3a(b + b²)` for the explicit scales `a` and `b`. -/
theorem mckayWormaldLemma35_sparseResidual_error_total_le_of_scale
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 4 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM : 0 < M)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscaleX : 32 * (d : ℝ) * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegreeX : 256 * (d : ℝ) ^ 3 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hscaleMain : 32 * (d : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegreeMain : 8 * (d : ℝ) ^ 2 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hbudget :
      1280 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
        (mckayWormaldDegreeMaximum (fun _ : Fin n => d) +
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport R.1))) ≤ M)
    (hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) :
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let q : ℕ := g * (g + ell)
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    let e : ℝ := R.1.edgeFinset.card
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * e * ((d : ℝ) ^ 2) ^ 2
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    let a : ℝ := 640 * (q : ℝ) / M
    let b : ℝ := 7 * (d : ℝ) ^ 3 / M2 +
      16 * e * (d : ℝ) ^ 4 / M2 ^ 2 +
      ((16 * (d : ℝ) - 4) * e) / M2
    let ε_X : ℝ :=
      (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
        (T ^ 2 / (2 * P_X))
    let ε_W : ℝ := 320 * (q : ℝ) / M
    let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
    let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
    let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
    let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
    let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
    let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
    ε_total ≤ 3 * a + (b + b ^ 2) + 3 * a * (b + b ^ 2) := by
  dsimp only
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let q : ℕ := g * (g + ell)
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * e * ((d : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  let a : ℝ := 640 * (q : ℝ) / M
  let b : ℝ := 7 * (d : ℝ) ^ 3 / M2 +
    16 * e * (d : ℝ) ^ 4 / M2 ^ 2 +
    ((16 * (d : ℝ) - 4) * e) / M2
  let ε_X : ℝ :=
    (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
      (T ^ 2 / (2 * P_X))
  let ε_W : ℝ := 320 * (q : ℝ) / M
  let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
  let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
  let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
  let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
  let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
  let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
  change ε_total ≤ 3 * a + (b + b ^ 2) + 3 * a * (b + b ^ 2)
  have hp_eq_port : ∀ u : Fin n, p u =
      (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u : ℝ) := by
    intro u
    by_cases hq : 1 ≤ d - 2 * R.1.degree u
    · dsimp [p, mckayWormaldLemma35ResidualPortFactor]
      norm_num [Nat.cast_descFactorial_two, Nat.cast_mul]
      rw [Nat.cast_sub hq]
      ring
    · have hq0 : d - 2 * R.1.degree u = 0 := by omega
      simp [p, mckayWormaldLemma35ResidualPortFactor, hq0]
  have hsumPortT :
      (∑ u : Fin n,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u : ℝ)) = T := by
    dsimp [T]
    apply Finset.sum_congr rfl
    intro u hu
    exact (hp_eq_port u).symm
  have hsumPortW :
      (∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) = P_W := by
    dsimp [P_W]
    apply Finset.sum_congr rfl
    intro w hw
    exact (hp_eq_port w).symm
  have hP_W : 0 < P_W := by
    rw [← hsumPortW]
    exact hPW
  have hp_nonneg : ∀ u : Fin n, 0 ≤ p u := by
    intro u
    dsimp [p]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hP_X : 0 ≤ P_X := by
    dsimp [P_X]
    apply Finset.sum_nonneg
    intro xx hxx
    exact mul_nonneg (hp_nonneg xx.1) (hp_nonneg xx.2)
  have hT : 0 ≤ T := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro u hu
    exact hp_nonneg u
  have hMreal : (0 : ℝ) < M := by
    exact_mod_cast hM
  have hM2real : (0 : ℝ) < M2 := by
    simpa only [M2] using hM2
  have hqMreal : 1280 * (q : ℝ) ≤ M := by
    exact_mod_cast (show 1280 * q ≤ M by simpa only [q] using hbudget)
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (by positivity) hMreal.le
  have hεW0 : 0 ≤ ε_W := by
    dsimp [ε_W]
    exact div_nonneg (by positivity) hMreal.le
  have hεWsmall : 2 * ε_W < 1 := by
    dsimp [ε_W]
    calc
      2 * (320 * (q : ℝ) / M) = 640 * (q : ℝ) / M := by ring
      _ < 1 := by
        apply (div_lt_iff₀ hMreal).2
        nlinarith
  have hεWquarter : ε_W ≤ (1 : ℝ) / 4 := by
    dsimp [ε_W]
    apply (div_le_iff₀ hMreal).2
    nlinarith [hqMreal]
  have hεWden : 0 < 1 - 2 * ε_W := by linarith
  have hεW' : 0 ≤ ε_W / (1 - 2 * ε_W) :=
    div_nonneg hεW0 hεWden.le
  have hεW'le : ε_W / (1 - 2 * ε_W) ≤ a := by
    have haε : a = 2 * ε_W := by
      dsimp [a, ε_W]
      ring
    rw [haε]
    apply (div_le_iff₀ hεWden).2
    nlinarith [hεWquarter, hεW0]
  have hXfactorRaw :=
    mckayWormaldLemma35_X_exclusion_factor_le_two_of_scale
      R (by omega : 1 ≤ d) hcap hM2 hscaleX hdegreeX
  have hXfactor : T ^ 2 / (2 * P_X) ≤ 2 := by
    dsimp only at hXfactorRaw
    rw [hsumPortT] at hXfactorRaw
    have hsumPortX :
        (∑ xx ∈ mckayWormaldLemma35X R,
          (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.1 : ℝ) *
            (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.2 : ℝ)) = P_X := by
      dsimp [P_X]
      apply Finset.sum_congr rfl
      intro xx hxx
      rw [(hp_eq_port xx.1).symm, (hp_eq_port xx.2).symm]
    rw [hsumPortX] at hXfactorRaw
    exact hXfactorRaw
  have hεX0 : 0 ≤ ε_X := by
    dsimp [ε_X]
    exact mul_nonneg
      (div_nonneg (by positivity) hMreal.le)
      (div_nonneg (sq_nonneg T) (mul_nonneg (by norm_num) hP_X))
  have hεXle : ε_X ≤ a := by
    have hcoef : 0 ≤
        80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M := by
      exact div_nonneg (by positivity) hMreal.le
    have hfactorCoeff :
        80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M * 2 = a := by
      dsimp [a, q]
      norm_num
      ring
    calc
      ε_X ≤
          (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) * 2 := by
        dsimp [ε_X]
        exact mul_le_mul_of_nonneg_left hXfactor hcoef
      _ = a := hfactorCoeff
  have hεprodLe : ε_prod ≤ 3 * a := by
    have hprod : ε_X * (ε_W / (1 - 2 * ε_W)) ≤ a * a := by
      exact mul_le_mul hεXle hεW'le hεW' ha0
    dsimp [ε_prod]
    calc
      ε_X + ε_W / (1 - 2 * ε_W) +
            ε_X * (ε_W / (1 - 2 * ε_W)) ≤
          a + a + a * a := by
        exact add_le_add (add_le_add hεXle hεW'le) hprod
      _ ≤ 3 * a := by
        have ha1 : a ≤ 1 := by
          dsimp [a]
          apply (div_le_iff₀ hMreal).2
          nlinarith [hqMreal]
        nlinarith [sq_nonneg a]
  have hmainRaw :=
    mckayWormaldLemma35_main_exclusion_error_le_of_scale
      R hd hcap hM2 hscaleMain hdegreeMain hPW
  have hmain : ε_main ≤
      7 * (d : ℝ) ^ 3 / M2 + 16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
    dsimp only at hmainRaw
    rw [hsumPortT, hsumPortW] at hmainRaw
    simpa only [ε_main, E_X, E_W, M2, e] using hmainRaw
  have he : 0 ≤ e := by
    dsimp [e]
    exact_mod_cast (Nat.zero_le R.1.edgeFinset.card)
  have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hE_W_nonneg : 0 ≤ E_W := by
    dsimp [E_W]
    positivity
  have hE_X_nonneg : 0 ≤ E_X := by
    dsimp [E_X]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hT)
      (mul_nonneg (mul_nonneg (by norm_num) he) (sq_nonneg _))
  have hεmain0 : 0 ≤ ε_main := by
    dsimp [ε_main]
    exact div_nonneg
      (add_nonneg (mul_nonneg hT hE_W_nonneg) hE_X_nonneg)
      (mul_nonneg hT hP_W.le)
  have hεmass0 : 0 ≤ ε_mass := by
    dsimp [ε_mass]
    exact div_nonneg
      (mul_nonneg (by linarith) he) hM2real.le
  have hmainBound0 : 0 ≤
      7 * (d : ℝ) ^ 3 / M2 + 16 * e * (d : ℝ) ^ 4 / M2 ^ 2 := by
    exact add_nonneg
      (div_nonneg (by positivity) hM2real.le)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) he) (by positivity))
        (sq_nonneg M2))
  have hmassBound0 : 0 ≤ ((16 * (d : ℝ) - 4) * e) / M2 := by
    exact hεmass0
  let m : ℝ :=
    7 * (d : ℝ) ^ 3 / M2 + 16 * e * (d : ℝ) ^ 4 / M2 ^ 2
  let z : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
  have hm0 : 0 ≤ m := by
    dsimp [m]
    exact hmainBound0
  have hz0 : 0 ≤ z := by
    dsimp [z]
    exact hmassBound0
  have hb_eq : b = m + z := by
    rfl
  have hmainMassLe : ε_mainMass ≤ b + b ^ 2 := by
    have hmassEq : ε_mass = ((16 * (d : ℝ) - 4) * e) / M2 := by
      rfl
    have hlin : ε_main + ε_mass ≤ m + z := by
      dsimp [m, z]
      rw [hmassEq]
      exact add_le_add hmain (le_refl _)
    have hmul : ε_main * ε_mass ≤ m * z := by
      dsimp [m, z]
      rw [hmassEq]
      exact mul_le_mul hmain (le_refl _) hz0 hm0
    have hprod : m * z ≤ (m + z) ^ 2 := by
      have hmz : 0 ≤ m * z := mul_nonneg hm0 hz0
      have hnonneg : 0 ≤ m ^ 2 + m * z + z ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg m) hmz) (sq_nonneg z)
      calc
        m * z ≤ m * z + (m ^ 2 + m * z + z ^ 2) := by linarith
        _ = (m + z) ^ 2 := by ring
    rw [hb_eq]
    dsimp [ε_mainMass]
    calc
      ε_main + ε_mass + ε_main * ε_mass ≤ (m + z) + m * z :=
        add_le_add hlin hmul
      _ ≤ (m + z) + (m + z) ^ 2 :=
        add_le_add (le_refl (m + z)) hprod
  have hεmainMass0 : 0 ≤ ε_mainMass := by
    dsimp [ε_mainMass]
    exact add_nonneg (add_nonneg hεmain0 hεmass0)
      (mul_nonneg hεmain0 hεmass0)
  have hmul : ε_prod * ε_mainMass ≤ 3 * a * (b + b ^ 2) := by
    exact mul_le_mul hεprodLe hmainMassLe hεmainMass0
      (by positivity : 0 ≤ 3 * a)
  dsimp [ε_total]
  calc
    ε_prod + ε_mainMass + ε_prod * ε_mainMass ≤
        3 * a + (b + b ^ 2) + 3 * a * (b + b ^ 2) := by
      exact add_le_add (add_le_add hεprodLe hmainMassLe) hmul

/-- If `2560 (N₂ + d + 2) ≤ n` and the class has at most `N₂` double links, then `M = nd/2` is
positive, there are `2M` ports, and `1280 g (g + ell) ≤ M`. -/
theorem mckayWormaldLemma35_selector_port_budget_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 2560 * (mckayWormaldN2 n d + d + 2) ≤ n) :
    let M : ℕ := n * d / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    0 < M ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M ∧
      1280 * (g * (g + ell)) ≤ M := by
  dsimp only
  let M : ℕ := n * d / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  have hprodpos : 0 < n * d := Nat.mul_pos hn (by omega)
  have hprod2 : 2 ≤ n * d := by
    have hprod4 : 1 * 4 ≤ n * d := Nat.mul_le_mul (by omega) hd
    omega
  have hMpos : 0 < M := by
    dsimp [M]
    exact Nat.div_pos hprod2 (by norm_num)
  have hMcard :
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M := by
    have hcard :
        Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = n * d := by
      simp [mckayWormaldPort, Fintype.card_sigma]
    rw [hcard]
    obtain ⟨k, hk⟩ := hpar
    dsimp [M]
    omega
  have hg : g = d := by
    dsimp [g]
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
  have he : R.1.edgeFinset.card ≤ mckayWormaldN2 n d := by
    have hindex : R.1.edgeFinset.card + 1 = (i.2.1.1 : ℕ) := R.2.1
    omega
  have hell : ell ≤ R.1.edgeFinset.card + 2 := by
    dsimp [ell]
    apply Finset.sup_le
    intro u hu
    rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
    have hdeg := SimpleGraph.degree_le_card_edgeFinset R.1 u
    omega
  have hell' : ell ≤ mckayWormaldN2 n d + 2 := by
    exact hell.trans (Nat.add_le_add_right he 2)
  have hq : g * (g + ell) ≤ d * (d + mckayWormaldN2 n d + 2) := by
    calc
      g * (g + ell) = d * (d + ell) := by rw [hg]
      _ ≤ d * (d + (mckayWormaldN2 n d + 2)) := by
        exact Nat.mul_le_mul_left d (Nat.add_le_add_left hell' d)
      _ = d * (d + mckayWormaldN2 n d + 2) := by ring
  have hselector' :
      2560 * (mckayWormaldN2 n d + d + 2) * d ≤ n * d := by
    have h := Nat.mul_le_mul_right d hselector
    simpa [Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have hq' : 2560 * (g * (g + ell)) ≤ n * d := by
    calc
      2560 * (g * (g + ell)) ≤
          2560 * (d * (d + mckayWormaldN2 n d + 2)) :=
        Nat.mul_le_mul_left 2560 hq
      _ = 2560 * (mckayWormaldN2 n d + d + 2) * d := by ring
      _ ≤ n * d := hselector'
  have hbudget : 1280 * (g * (g + ell)) ≤ M := by
    obtain ⟨k, hk⟩ := hpar
    dsimp [M]
    omega
  exact ⟨hMpos, hMcard, hbudget⟩

/-- If `10240 (N₂ + d + 2) ≤ n` and the class has at most `N₂` double links, then `M = nd/2` is
positive, there are `2M` ports, and `4|E(R)| + 1280 g (g + ell) + 6 ≤ M`. -/
theorem mckayWormaldLemma35_selector_full_budget_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n) :
    let M : ℕ := n * d / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    0 < M ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M ∧
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤ M := by
  dsimp only
  let M : ℕ := n * d / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let S : ℕ := mckayWormaldN2 n d + d + 2
  have hselector' : 2560 * (mckayWormaldN2 n d + d + 2) ≤ n := by
    omega
  have hbase : 0 < M ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M ∧
      1280 * (g * (g + ell)) ≤ M := by
    simpa only [M, g, ell] using
      (mckayWormaldLemma35_selector_port_budget_of_scale
        R hn hd hpar hi hselector')
  have hg : g = d := by
    dsimp [g]
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
  have he : R.1.edgeFinset.card ≤ mckayWormaldN2 n d := by
    have hindex : R.1.edgeFinset.card + 1 = (i.2.1.1 : ℕ) := R.2.1
    omega
  have hell : ell ≤ R.1.edgeFinset.card + 2 := by
    dsimp [ell]
    apply Finset.sup_le
    intro u hu
    rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
    have hdeg := SimpleGraph.degree_le_card_edgeFinset R.1 u
    omega
  have hell' : ell ≤ mckayWormaldN2 n d + 2 := by
    exact hell.trans (Nat.add_le_add_right he 2)
  have hq : g * (g + ell) ≤ d * (d + mckayWormaldN2 n d + 2) := by
    calc
      g * (g + ell) = d * (d + ell) := by rw [hg]
      _ ≤ d * (d + (mckayWormaldN2 n d + 2)) := by
        exact Nat.mul_le_mul_left d (Nat.add_le_add_left hell' d)
      _ = d * (d + mckayWormaldN2 n d + 2) := by ring
  have hqS : g * (g + ell) ≤ d * S := by
    calc
      g * (g + ell) ≤ d * (d + mckayWormaldN2 n d + 2) := hq
      _ = d * S := by ring
  have hselectorD : 10240 * S * d ≤ n * d := by
    have h := Nat.mul_le_mul_right d hselector
    simpa only [S, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have hselectorD' : 10240 * (d * S) ≤ n * d := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hselectorD
  have hMscale : 5120 * (d * S) ≤ M := by
    obtain ⟨k, hk⟩ := hpar
    dsimp [M]
    omega
  have hS : 6 ≤ S := by
    dsimp [S]
    omega
  have heS : R.1.edgeFinset.card ≤ S := by
    exact he.trans (by
      dsimp [S]
      omega)
  have hepart : 4 * R.1.edgeFinset.card + 6 ≤ 5 * S := by
    omega
  have hqpart : 1280 * (g * (g + ell)) ≤ 1280 * (d * S) :=
    Nat.mul_le_mul_left 1280 hqS
  have hbudgetUpper :
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤
        (1280 * d + 5) * S := by
    calc
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 =
          (4 * R.1.edgeFinset.card + 6) + 1280 * (g * (g + ell)) := by omega
      _ ≤ 5 * S + 1280 * (d * S) := add_le_add hepart hqpart
      _ = (1280 * d + 5) * S := by ring
  have hcoef : 1280 * d + 5 ≤ 5120 * d := by
    omega
  have hcoefS := Nat.mul_le_mul_right S hcoef
  have hfull :
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤ M := by
    calc
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤
          (1280 * d + 5) * S := hbudgetUpper
      _ ≤ (5120 * d) * S := hcoefS
      _ = 5120 * (d * S) := by ring
      _ ≤ M := hMscale
  exact ⟨hbase.1, hbase.2.1, hfull⟩

/-- Real-number inequalities bounding the two error scales `640 q / M` and
`7d³/M₂ + 16 e d⁴/M₂² + (16d - 4) e / M₂` by `1280 S / n` and `128 (d + S) / n`. -/
theorem mckayWormaldLemma35_selector_error_scales_real
    {n d S M M2 e q : ℝ}
    (hn : 0 < n)
    (hn1 : 1 ≤ n)
    (hd : 4 ≤ d)
    (hM : 0 < M)
    (hMrel : 2 * M = n * d)
    (hM2rel : M2 = n * d * (d - 1))
    (hq : 0 ≤ q)
    (hqS : q ≤ d * S)
    (he : 0 ≤ e)
    (heS : e ≤ S) :
    640 * q / M ≤ 1280 * S / n ∧
      7 * d ^ 3 / M2 + 16 * e * d ^ 4 / M2 ^ 2 +
          (16 * d - 4) * e / M2 ≤ 128 * (d + S) / n := by
  have hdpos : 0 < d := by nlinarith
  have hdmpos : 0 < d - 1 := by nlinarith
  have hM2pos : 0 < M2 := by
    rw [hM2rel]
    positivity
  have hS0 : 0 ≤ S := by nlinarith
  have hhalf : d / 2 ≤ d - 1 := by nlinarith
  have hM2lower : n * d ^ 2 / 2 ≤ M2 := by
    rw [hM2rel]
    have h := mul_le_mul_of_nonneg_left hhalf
      (by positivity : 0 ≤ n * d)
    nlinarith
  have hM2lowerPos : 0 < n * d ^ 2 / 2 := by positivity
  have hM2sq : (n * d ^ 2 / 2) ^ 2 ≤ M2 ^ 2 := by
    nlinarith [sq_nonneg (M2 - n * d ^ 2 / 2)]
  have hA : 640 * q / M ≤ 1280 * S / n := by
    apply (div_le_div_iff₀ hM hn).2
    have hqscaled := mul_le_mul_of_nonneg_right hqS (by positivity : 0 ≤ n)
    nlinarith [hMrel]
  have hterm1 : 7 * d ^ 3 / M2 ≤ 14 * d / n := by
    have hraw := div_le_div_of_nonneg_left (by positivity : 0 ≤ 7 * d ^ 3)
      hM2lowerPos hM2lower
    calc
      7 * d ^ 3 / M2 ≤ 7 * d ^ 3 / (n * d ^ 2 / 2) := hraw
      _ = 14 * d / n := by
        field_simp [ne_of_gt hn, ne_of_gt hdpos]
        ring
  have hterm2 : 16 * e * d ^ 4 / M2 ^ 2 ≤ 64 * S / n ^ 2 := by
    have hraw := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ 16 * e * d ^ 4)
      (sq_pos_of_pos hM2lowerPos) hM2sq
    calc
      16 * e * d ^ 4 / M2 ^ 2 ≤
          16 * e * d ^ 4 / (n * d ^ 2 / 2) ^ 2 := hraw
      _ = 64 * e / n ^ 2 := by
        field_simp [ne_of_gt hn, ne_of_gt hdpos]
        ring
      _ ≤ 64 * S / n ^ 2 := by
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hterm3 : (16 * d - 4) * e / M2 ≤ 8 * S / n := by
    have hcoef0 : 0 ≤ 16 * d - 4 := by nlinarith
    have hnum0 : 0 ≤ (16 * d - 4) * e := mul_nonneg hcoef0 he
    have hnum : (16 * d - 4) * e ≤ 16 * d * e := by
      nlinarith
    have hrawden := div_le_div_of_nonneg_left hnum0
      hM2lowerPos hM2lower
    have hrawnum := div_le_div_of_nonneg_right hnum hM2lowerPos.le
    calc
      (16 * d - 4) * e / M2 ≤
          (16 * d - 4) * e / (n * d ^ 2 / 2) := hrawden
      _ ≤ 16 * d * e / (n * d ^ 2 / 2) := hrawnum
      _ = 32 * e / (n * d) := by
        field_simp [ne_of_gt hn, ne_of_gt hdpos]
        ring
      _ ≤ 8 * e / n := by
        apply (div_le_div_iff₀ (mul_pos hn hdpos) hn).2
        have hde : 32 * e ≤ 8 * e * d := by
          have h := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 8 * e)
          nlinarith
        have hden := mul_le_mul_of_nonneg_right hde hn.le
        nlinarith
      _ ≤ 8 * S / n := by
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  constructor
  · exact hA
  · have hterm2' : 64 * S / n ^ 2 ≤ 64 * S / n := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    calc
      7 * d ^ 3 / M2 + 16 * e * d ^ 4 / M2 ^ 2 +
          (16 * d - 4) * e / M2 ≤ 14 * d / n + 64 * S / n ^ 2 +
            8 * S / n := by
        exact add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ 14 * d / n + 64 * S / n + 8 * S / n :=
        add_le_add (add_le_add (le_refl _) hterm2') (le_refl _)
      _ = (14 * d + 72 * S) / n := by
        field_simp [ne_of_gt hn]
        ring
      _ ≤ 128 * (d + S) / n := by
        apply div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- If `10240 (N₂ + d + 2) ≤ n`, the error scales `a` and `b` of a residual graph are at most
`A = 1280 S / n` and `B = 128 (d + S) / n`, with `S = N₂ + d + 2`. -/
theorem mckayWormaldLemma35_selector_error_scales_of_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n) :
    let M : ℕ := n * d / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let q : ℕ := g * (g + ell)
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    let e : ℝ := R.1.edgeFinset.card
    let a : ℝ := 640 * (q : ℝ) / M
    let b : ℝ := 7 * (d : ℝ) ^ 3 / M2 +
      16 * e * (d : ℝ) ^ 4 / M2 ^ 2 +
      ((16 * (d : ℝ) - 4) * e) / M2
    let S : ℝ := ((mckayWormaldN2 n d + d + 2 : ℕ) : ℝ)
    let A : ℝ := 1280 * S / (n : ℝ)
    let B : ℝ := 128 * ((d : ℝ) + S) / (n : ℝ)
    a ≤ A ∧ b ≤ B := by
  dsimp only
  let M : ℕ := n * d / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let q : ℕ := g * (g + ell)
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let a : ℝ := 640 * (q : ℝ) / M
  let b : ℝ := 7 * (d : ℝ) ^ 3 / M2 +
    16 * e * (d : ℝ) ^ 4 / M2 ^ 2 +
    ((16 * (d : ℝ) - 4) * e) / M2
  let S : ℝ := ((mckayWormaldN2 n d + d + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d : ℝ) + S) / (n : ℝ)
  have hbase : 0 < M ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M ∧
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤ M := by
    simpa only [M, g, ell] using
      (mckayWormaldLemma35_selector_full_budget_of_scale R hn hd hpar hi hselector)
  have hg : g = d := by
    dsimp [g]
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
  have heNat : R.1.edgeFinset.card ≤ mckayWormaldN2 n d := by
    have hindex : R.1.edgeFinset.card + 1 = (i.2.1.1 : ℕ) := R.2.1
    omega
  have hell : ell ≤ R.1.edgeFinset.card + 2 := by
    dsimp [ell]
    apply Finset.sup_le
    intro u hu
    rw [mckayWormaldLoopedSimpleGraphSupport_degree_eq]
    have hdeg := SimpleGraph.degree_le_card_edgeFinset R.1 u
    omega
  have hell' : ell ≤ mckayWormaldN2 n d + 2 := by
    exact hell.trans (Nat.add_le_add_right heNat 2)
  have hqNat : q ≤ d * (mckayWormaldN2 n d + d + 2) := by
    calc
      q = g * (g + ell) := rfl
      _ = d * (d + ell) := by rw [hg]
      _ ≤ d * (d + (mckayWormaldN2 n d + 2)) := by
        exact Nat.mul_le_mul_left d (Nat.add_le_add_left hell' d)
      _ = d * (d + mckayWormaldN2 n d + 2) := by ring
      _ = d * (mckayWormaldN2 n d + d + 2) := by ring
  have hqreal : (q : ℝ) ≤ (d : ℝ) * S := by
    dsimp [S]
    exact_mod_cast hqNat
  have hqreal0 : 0 ≤ (q : ℝ) := by positivity
  have heNat' : R.1.edgeFinset.card ≤ mckayWormaldN2 n d + d + 2 := by
    omega
  have heReal : e ≤ S := by
    dsimp [e, S]
    exact_mod_cast heNat'
  have he0 : 0 ≤ e := by
    dsimp [e]
    positivity
  have hMnat : n * d = 2 * M := by
    obtain ⟨k, hk⟩ := hpar
    dsimp [M]
    omega
  have hMrel : 2 * (M : ℝ) = (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hMnat.symm
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnreal1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hdreal : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hbase.1
  have hM2rel : M2 = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    rfl
  have hscale := mckayWormaldLemma35_selector_error_scales_real
    hnreal hnreal1 hdreal hMreal hMrel hM2rel hqreal0 hqreal he0 heReal
  exact hscale

/-- The error expression `3a + (b + b²) + 3a(b + b²)` is monotone in `a, b ≥ 0`. -/
theorem mckayWormaldLemma35_error_endpoint_mono
    {a b A B : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ A) (hb : b ≤ B) :
    3 * a + (b + b ^ 2) + 3 * a * (b + b ^ 2) ≤
      3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2) := by
  have hA0 : 0 ≤ A := ha0.trans ha
  have hB0 : 0 ≤ B := hb0.trans hb
  have hbSq : b ^ 2 ≤ B ^ 2 := by
    nlinarith [sq_nonneg (B - b)]
  have hbsum : b + b ^ 2 ≤ B + B ^ 2 := by
    nlinarith
  have hprod : a * (b + b ^ 2) ≤ A * (B + B ^ 2) := by
    exact mul_le_mul ha hbsum (by positivity) hA0
  nlinarith

/-- Under `10240 (N₂ + d + 2) ≤ n`, the total fixed-residual error is at most
`3A + (B + B²) + 3A(B + B²)`, uniformly in the residual graph. -/
theorem mckayWormaldLemma35_sparseResidual_error_total_le_of_selector_scale
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hpar : 2 ∣ n * d)
    (hi : (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hscale : 32 * (d : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hdegree : 256 * (d : ℝ) ^ 3 ≤
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ))
    (hselector : 10240 * (mckayWormaldN2 n d + d + 2) ≤ n) :
    let M : ℕ := n * d / 2
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let q : ℕ := g * (g + ell)
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    let e : ℝ := R.1.edgeFinset.card
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * e * ((d : ℝ) ^ 2) ^ 2
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    let ε_X : ℝ :=
      (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
        (T ^ 2 / (2 * P_X))
    let ε_W : ℝ := 320 * (q : ℝ) / M
    let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
    let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
    let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
    let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
    let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
    let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
    let S : ℝ := ((mckayWormaldN2 n d + d + 2 : ℕ) : ℝ)
    let A : ℝ := 1280 * S / (n : ℝ)
    let B : ℝ := 128 * ((d : ℝ) + S) / (n : ℝ)
    ε_total ≤ 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2) := by
  dsimp only
  let M : ℕ := n * d / 2
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let q : ℕ := g * (g + ell)
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * e * ((d : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  let a : ℝ := 640 * (q : ℝ) / M
  let b : ℝ := 7 * (d : ℝ) ^ 3 / M2 +
    16 * e * (d : ℝ) ^ 4 / M2 ^ 2 +
    ((16 * (d : ℝ) - 4) * e) / M2
  let ε_X : ℝ :=
    (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
      (T ^ 2 / (2 * P_X))
  let ε_W : ℝ := 320 * (q : ℝ) / M
  let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
  let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
  let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
  let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
  let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
  let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
  let S : ℝ := ((mckayWormaldN2 n d + d + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d : ℝ) + S) / (n : ℝ)
  change ε_total ≤ 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  have hbase : 0 < M ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M ∧
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤ M := by
    simpa only [M, g, ell] using
      (mckayWormaldLemma35_selector_full_budget_of_scale
        R hn hd hpar hi hselector)
  have hM : 0 < M := hbase.1
  have hbudget : 1280 * (g * (g + ell)) ≤ M := by
    omega
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hM2 : 0 < M2 := by
    have hdpos : (0 : ℝ) < d := by linarith
    dsimp [M2]
    exact mul_pos (mul_pos hnreal hdpos) (by linarith)
  have he0 : 0 ≤ e := by
    dsimp [e]
    positivity
  have hscaleX : 32 * (d : ℝ) * e ≤ M2 := by
    have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hdle
      (by positivity : (0 : ℝ) ≤ 32 * e)
    calc
      32 * (d : ℝ) * e = (d : ℝ) * (32 * e) := by ring
      _ ≤ (d : ℝ) ^ 2 * (32 * e) := hmul
      _ = 32 * (d : ℝ) ^ 2 * e := by ring
      _ ≤ M2 := hscale
  have hdegreeMain : 8 * (d : ℝ) ^ 2 ≤ M2 := by
    have hone : (1 : ℝ) ≤ 32 * (d : ℝ) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hone
      (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ) ^ 2)
    calc
      8 * (d : ℝ) ^ 2 = (8 * (d : ℝ) ^ 2) * 1 := by ring
      _ ≤ (8 * (d : ℝ) ^ 2) * (32 * (d : ℝ)) := hmul
      _ = 256 * (d : ℝ) ^ 3 := by ring
      _ ≤ M2 := hdegree
  have hfinite :=
    mckayWormaldLemma35_sparseResidual_error_total_le_of_scale
      R hd hcap hM hM2 hscaleX hdegree hscale hdegreeMain hbudget hPW
  change ε_total ≤ 3 * a + (b + b ^ 2) + 3 * a * (b + b ^ 2) at hfinite
  have hab : a ≤ A ∧ b ≤ B := by
    simpa only [M, g, ell, q, M2, e, a, b, S, A, B] using
      (mckayWormaldLemma35_selector_error_scales_of_scale
        R hn hd hpar hi hselector)
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (by positivity) hMreal.le
  have hb0 : 0 ≤ b := by
    have hcoef0 : 0 ≤ 16 * (d : ℝ) - 4 := by
      nlinarith
    dsimp [b]
    exact add_nonneg
      (add_nonneg
        (div_nonneg (by positivity : (0 : ℝ) ≤ 7 * (d : ℝ) ^ 3) hM2.le)
        (div_nonneg
          (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) he0)
            (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 4))
          (sq_nonneg M2)))
      (div_nonneg (mul_nonneg hcoef0 he0) hM2.le)
  exact hfinite.trans
    (mckayWormaldLemma35_error_endpoint_mono ha0 hb0 hab.1 hab.2)

/-- For `4 ≤ d = o(√n)`, eventually `2560 (N₂ + d + 2) ≤ n`. -/
theorem mckayWormaldSelectors_eventually_port_budget_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      2560 * (mckayWormaldN2 n (d n) + d n + 2) ≤ n := by
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hdn := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let A : ℕ → ℕ := fun n =>
    (mckayWormaldN2 n (d n) + 1) + d n + 1
  have hsum : Tendsto
      (fun n : ℕ => ((A n : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hsum' : Tendsto
        (fun n : ℕ =>
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) +
            (d n : ℝ) / (n : ℝ) + ((n : ℝ))⁻¹)
        Filter.atTop (𝓝 0) := by
      convert hN2.add hdn |>.add hinv using 1 ; simp
    apply hsum'.congr'
    filter_upwards [] with n
    dsimp [A]
    push_cast
    ring
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      ((A n : ℕ) : ℝ) / (n : ℝ) < (1 / 2560 : ℝ) :=
    (tendsto_order.1 hsum).2 _ (by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hs hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hreal := (div_lt_iff₀ hnreal).mp hs
  have hreal' : (2560 : ℝ) * (A n : ℝ) < (n : ℝ) := by
    nlinarith
  have hnat : 2560 * A n < n := by exact_mod_cast hreal'
  dsimp [A] at hnat
  omega

/-- For `4 ≤ d = o(√n)`, eventually `10240 (N₂ + d + 2) ≤ n`. -/
theorem mckayWormaldSelectors_eventually_full_budget_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      10240 * (mckayWormaldN2 n (d n) + d n + 2) ≤ n := by
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hdn := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let A : ℕ → ℕ := fun n =>
    (mckayWormaldN2 n (d n) + 1) + d n + 1
  have hsum : Tendsto
      (fun n : ℕ => ((A n : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hsum' : Tendsto
        (fun n : ℕ =>
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) +
            (d n : ℝ) / (n : ℝ) + ((n : ℝ))⁻¹)
        Filter.atTop (𝓝 0) := by
      convert hN2.add hdn |>.add hinv using 1 ; simp
    apply hsum'.congr'
    filter_upwards [] with n
    dsimp [A]
    push_cast
    ring
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      ((A n : ℕ) : ℝ) / (n : ℝ) < (1 / 10240 : ℝ) :=
    (tendsto_order.1 hsum).2 _ (by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hs hn
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hreal := (div_lt_iff₀ hnreal).mp hs
  have hreal' : (10240 : ℝ) * (A n : ℝ) < (n : ℝ) := by
    nlinarith
  have hnat : 10240 * A n < n := by exact_mod_cast hreal'
  dsimp [A] at hnat
  omega

/-- For `4 ≤ d = o(√n)`, the error bound `3A + (B + B²) + 3A(B + B²)` tends to `0`. -/
theorem mckayWormaldSelectors_error_endpoint_tendsto_zero
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    Tendsto
      (fun n : ℕ =>
        let S : ℕ := mckayWormaldN2 n (d n) + d n + 2
        let A : ℝ := 1280 * (S : ℝ) / (n : ℝ)
        let B : ℝ := 128 * ((d n : ℝ) + (S : ℝ)) / (n : ℝ)
        3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2))
      Filter.atTop (𝓝 0) := by
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hdn := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let S : ℕ → ℕ := fun n => mckayWormaldN2 n (d n) + d n + 2
  have hS : Tendsto
      (fun n : ℕ => ((S n : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have hS' : Tendsto
        (fun n : ℕ =>
          ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ) +
            (d n : ℝ) / (n : ℝ) + ((n : ℝ))⁻¹)
        Filter.atTop (𝓝 0) := by
      convert hN2.add hdn |>.add hinv using 1 ; simp
    apply hS'.congr'
    filter_upwards [] with n
    dsimp [S]
    push_cast
    ring
  let A : ℕ → ℝ := fun n => 1280 * (S n : ℝ) / (n : ℝ)
  let B : ℕ → ℝ := fun n => 128 * ((d n : ℝ) + (S n : ℝ)) / (n : ℝ)
  have hA : Tendsto A Filter.atTop (𝓝 0) := by
    dsimp [A]
    have h :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1280 : ℝ))
        Filter.atTop (𝓝 1280)).mul hS
    convert h using 1
    · funext n
      ring
    · norm_num
  have hBbase : Tendsto
      (fun n : ℕ => ((d n : ℝ) + (S n : ℝ)) / (n : ℝ))
      Filter.atTop (𝓝 0) := by
    have h' : Tendsto
        (fun n : ℕ => (d n : ℝ) / (n : ℝ) + (S n : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 0) := by
      simpa only [add_zero] using hdn.add hS
    apply h'.congr'
    filter_upwards [] with n
    field_simp
  have hB : Tendsto B Filter.atTop (𝓝 0) := by
    dsimp [B]
    have h :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (128 : ℝ))
        Filter.atTop (𝓝 128)).mul hBbase
    convert h using 1
    · funext n
      ring
    · norm_num
  have hBsq : Tendsto (fun n : ℕ => (B n) ^ 2) Filter.atTop (𝓝 0) := by
    have h := hB.mul hB
    convert h using 1
    · funext n
      ring
    · norm_num
  have hBsum : Tendsto (fun n : ℕ => B n + B n ^ 2) Filter.atTop (𝓝 0) := by
    have h := hB.add hBsq
    simpa only [add_zero] using h
  have hA3 : Tendsto (fun n : ℕ => 3 * A n) Filter.atTop (𝓝 0) := by
    have h :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (3 : ℝ))
        Filter.atTop (𝓝 3)).mul hA
    convert h using 1
    norm_num
  have hAprod : Tendsto (fun n : ℕ => 3 * A n * (B n + B n ^ 2))
      Filter.atTop (𝓝 0) := by
    have h := hA3.mul hBsum
    simpa only [mul_zero] using h
  have hEndpoint : Tendsto
      (fun n : ℕ => 3 * A n + (B n + B n ^ 2) +
        3 * A n * (B n + B n ^ 2))
      Filter.atTop (𝓝 0) := by
    have h := hA3.add (hBsum.add hAprod)
    convert h using 1 <;> norm_num [add_assoc]
  apply hEndpoint.congr'
  filter_upwards [] with n
  dsimp [A, B, S]

/-- For `4 ≤ d = o(√n)`, eventually every residual graph of a class with at most `N₂` double links
satisfies `32 d² |E(R)| ≤ M₂` and `256 d³ ≤ M₂`. -/
theorem mckayWormaldLemma35_eventually_residual_scale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ)
          (R : mckayWormaldLemma35ResidualGraph i v r),
          32 * (d n : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
              (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) ∧
            256 * (d n : ℝ) ^ 3 ≤
              (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
  have hN2 := mckayWormaldN2_plus_one_div_n_tendsto_zero d hd hdegree
  have hdn := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hN2small : ∀ᶠ n : ℕ in Filter.atTop,
      (((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) <
        (1 / 64 : ℝ) :=
    (tendsto_order.1 hN2).2 (1 / 64 : ℝ) (by norm_num)
  have hdsmall : ∀ᶠ n : ℕ in Filter.atTop,
      ((d n : ℝ) / (n : ℝ)) < (1 / 1024 : ℝ) :=
    (tendsto_order.1 hdn).2 (1 / 1024 : ℝ) (by norm_num)
  filter_upwards [hd, hN2small, hdsmall, eventually_gt_atTop (0 : ℕ)] with
    n hdn hN2s hds hn
  intro i hi v r R
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
  have hdpos : (0 : ℝ) < d n := by linarith
  have heIndex : R.1.edgeFinset.card + 1 ≤ mckayWormaldN2 n (d n) := by
    rw [R.2.1]
    exact hi
  have heN : R.1.edgeFinset.card ≤ mckayWormaldN2 n (d n) := by omega
  have hN2upper :
      ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) < (n : ℝ) / 64 := by
    have h := (div_lt_iff₀ hnreal).mp hN2s
    nlinarith
  have heReal : (R.1.edgeFinset.card : ℝ) ≤ (n : ℝ) / 64 := by
    have hecast : (R.1.edgeFinset.card : ℝ) ≤
        ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ_of_le heN) (Nat.le_refl _))
    have hN2upper' :
        ((mckayWormaldN2 n (d n) + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 64 :=
      hN2upper.le
    exact hecast.trans hN2upper'
  have hdUpper : 1024 * (d n : ℝ) < (n : ℝ) := by
    have h := (div_lt_iff₀ hnreal).mp hds
    nlinarith
  have hhalf : (d n : ℝ) / 2 ≤ (d n : ℝ) - 1 := by
    nlinarith
  have hscaleFirst :
      32 * (d n : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
        32 * (d n : ℝ) ^ 2 * ((n : ℝ) / 64) := by
    have h := mul_le_mul_of_nonneg_left heReal
      (by positivity : (0 : ℝ) ≤ 32 * (d n : ℝ) ^ 2)
    nlinarith
  have hscaleSecond :
      (n : ℝ) * (d n : ℝ) ^ 2 / 2 ≤
        (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hhalf
      (by positivity : (0 : ℝ) ≤ (n : ℝ) * (d n : ℝ))
    nlinarith
  have hscale :
      32 * (d n : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
        (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    calc
      32 * (d n : ℝ) ^ 2 * (R.1.edgeFinset.card : ℝ) ≤
          32 * (d n : ℝ) ^ 2 * ((n : ℝ) / 64) := hscaleFirst
      _ = (n : ℝ) * (d n : ℝ) ^ 2 / 2 := by ring
      _ ≤ (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := hscaleSecond
  have hd512 : 512 * (d n : ℝ) ≤ (n : ℝ) := by
    nlinarith [hdUpper]
  have hdegreeFirst :
      256 * (d n : ℝ) ^ 2 ≤ (n : ℝ) * (d n : ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_right hd512
      (by positivity : (0 : ℝ) ≤ (d n : ℝ) / 2)
    nlinarith
  have hdegreeSecond :
      (n : ℝ) * (d n : ℝ) / 2 ≤
        (n : ℝ) * ((d n : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hhalf
      (by positivity : (0 : ℝ) ≤ (n : ℝ))
    nlinarith
  have hdegreeReduced :
      256 * (d n : ℝ) ^ 2 ≤ (n : ℝ) * ((d n : ℝ) - 1) :=
    hdegreeFirst.trans hdegreeSecond
  have hdegree :
      256 * (d n : ℝ) ^ 3 ≤
        (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_right hdegreeReduced
      (by positivity : (0 : ℝ) ≤ d n)
    nlinarith
  exact ⟨hscale, hdegree⟩

/-- For `4 ≤ d = o(√n)`, eventually the total fixed-residual error bound of
`mckayWormaldLemma35_sparseResidual_error_total_le_of_selector_scale` holds for every residual
graph of every class with at most `N₂` double links. -/
theorem mckayWormaldSelectors_eventually_sparseResidual_error_total_le
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ)
          (R : mckayWormaldLemma35ResidualGraph i v r),
          (∀ u : Fin n, 2 * R.1.degree u ≤ d n) →
          (0 <
            ∑ w ∈ mckayWormaldLemma35W R,
              (mckayWormaldLemma35ResidualPortFactor (d := d n) R.1 w : ℝ)) →
          let M : ℕ := n * d n / 2
          let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d n)
          let ell : ℕ := mckayWormaldSupportDegreeMaximum
            (mckayWormaldLoopedSimpleGraphSupport R.1)
          let q : ℕ := g * (g + ell)
          let p : Fin n → ℝ := fun u =>
            ((d n - 2 * R.1.degree u : ℕ) : ℝ) *
              (((d n - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
          let T : ℝ := ∑ u : Fin n, p u
          let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
          let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
          let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
          let e : ℝ := R.1.edgeFinset.card
          let E_X : ℝ :=
            3 * (d n : ℝ) ^ 2 * T +
              2 * e * ((d n : ℝ) ^ 2) ^ 2
          let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d n : ℝ) ^ 2
          let ε_X : ℝ :=
            (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
              (T ^ 2 / (2 * P_X))
          let ε_W : ℝ := 320 * (q : ℝ) / M
          let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
          let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
          let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
          let ε_mass : ℝ := ((16 * (d n : ℝ) - 4) * e) / M2
          let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
          let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
          let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
          let A : ℝ := 1280 * S / (n : ℝ)
          let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
          ε_total ≤ 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2) := by
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hscale := mckayWormaldLemma35_eventually_residual_scale d hd hdegree
  filter_upwards [hbudget, hscale, hd, hpar, eventually_gt_atTop (0 : ℕ)] with
    n hbudget hscale hdn hpar hn
  intro i hi v r R hcap hPW
  have hscaleR := hscale i hi v r R
  exact mckayWormaldLemma35_sparseResidual_error_total_le_of_selector_scale
    R hn hdn hpar hi hcap hscaleR.1 hscaleR.2 hPW hbudget

/-- The quotient `P_X / (p(v) P_W)` equals `M₂ / (2 p(v)) · (1 + θ)`, with `θ` bounded by the
composition of the exclusion error and the mass error. -/
theorem mckayWormaldLemma35_residualPort_mainTerm_relative_to_regularM2
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hd : 1 ≤ d)
    (hcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
    (hav : 0 <
      (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v : ℝ))
    (hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) :
    let a : Fin n → ℝ := fun u =>
      mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
    let T : ℝ := ∑ u : Fin n, a u
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    let e : ℝ := R.1.edgeFinset.card
    let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
    let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
    ∃ θ : ℝ,
      P_X / (a v * P_W) = M2 / (2 * a v) * (1 + θ) ∧
        |θ| ≤ ε_main + ε_mass + ε_main * ε_mass := by
  dsimp only
  let a : Fin n → ℝ := fun u =>
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u
  let T : ℝ := ∑ u : Fin n, a u
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, a xx.1 * a xx.2
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, a w
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * (R.1.edgeFinset.card : ℝ) * ((d : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
  let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
  change ∃ θ : ℝ,
    P_X / (a v * P_W) = M2 / (2 * a v) * (1 + θ) ∧
      |θ| ≤ ε_main + ε_mass + ε_main * ε_mass
  obtain ⟨ζ, hζeq, hζbound⟩ :=
    mckayWormaldLemma35_residualPort_mainTerm_quotient_factorization R hav hPW
  obtain ⟨ρ, hρeq, hρbound⟩ :=
    mckayWormaldLemma35_residualPortFactor_total_relative_to_regularM2
      R hd hcap hM2
  have hζeq' : P_X / (a v * P_W) = T / (2 * a v) * (1 + ζ) := by
    simpa only [a, T, P_X, P_W, E_X, E_W] using hζeq
  have hζbound' : |ζ| ≤ ε_main := by
    simpa only [ε_main, T, P_W, E_X, E_W] using hζbound
  have hρeq' : T = M2 * (1 + ρ) := by
    simpa only [a, T, M2] using hρeq
  have hρbound' : |ρ| ≤ ε_mass := by
    simpa only [ε_mass, M2, e] using hρbound
  have hεmain : 0 ≤ ε_main := le_trans (abs_nonneg ζ) hζbound'
  have hεmass : 0 ≤ ε_mass := le_trans (abs_nonneg ρ) hρbound'
  refine ⟨ζ + ρ + ζ * ρ, ?_, ?_⟩
  · calc
      P_X / (a v * P_W) = T / (2 * a v) * (1 + ζ) := hζeq'
      _ = M2 / (2 * a v) * (1 + (ζ + ρ + ζ * ρ)) := by
        rw [hρeq']
        field_simp [ne_of_gt hav]
        ring
  · calc
      |ζ + ρ + ζ * ρ| ≤ |ζ + ρ| + |ζ * ρ| := abs_add_le _ _
      _ ≤ (|ζ| + |ρ|) + |ζ| * |ρ| := by
        rw [abs_mul]
        exact add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (ε_main + ε_mass) + |ζ| * |ρ| := by
        exact add_le_add (add_le_add hζbound' hρbound') (le_refl _)
      _ ≤ (ε_main + ε_mass) + ε_main * ε_mass := by
        exact add_le_add (le_refl _) (by
          calc
            |ζ| * |ρ| ≤ ε_main * |ρ| :=
              mul_le_mul_of_nonneg_right hζbound' (abs_nonneg _)
            _ ≤ ε_main * ε_mass :=
              mul_le_mul_of_nonneg_left hρbound' hεmain)
      _ = ε_main + ε_mass + ε_main * ε_mass := by ring

/-- Composition of relative errors: from `S_X / N₀ = P_X / (p_v p_w₀) (1 + δ_X)` and
`N₀ / S_W = p_w₀ / P_W (1 + η_W)` one gets `S_X / S_W = P_X / (p_v P_W) (1 + η_R)` with
`|η_R| ≤ ε_X + ε_W + ε_X ε_W`. -/
theorem mckayWormaldLemma35_X_to_Wpos_relativeError
    {S_X S_W N₀ P_X P_W p_v p_w₀ ε_X ε_W : ℝ}
    (hN₀ : 0 < N₀) (hS_W : 0 < S_W)
    (hP_W : 0 < P_W) (hp_v : 0 < p_v) (hp_w₀ : 0 < p_w₀)
    (hX : ∃ δ_X : ℝ,
      S_X / N₀ = P_X / (p_v * p_w₀) * (1 + δ_X) ∧
        |δ_X| ≤ ε_X)
    (hW : ∃ η_W : ℝ,
      N₀ / S_W = p_w₀ / P_W * (1 + η_W) ∧
        |η_W| ≤ ε_W)
    (hεX : 0 ≤ ε_X) :
    ∃ η_R : ℝ,
      S_X / S_W = P_X / (p_v * P_W) * (1 + η_R) ∧
        |η_R| ≤ ε_X + ε_W + ε_X * ε_W := by
  obtain ⟨δ_X, hXeq, hδ_X⟩ := hX
  obtain ⟨η_W, hWeq, hη_W⟩ := hW
  refine ⟨δ_X + η_W + δ_X * η_W, ?_, ?_⟩
  · calc
      S_X / S_W = (S_X / N₀) * (N₀ / S_W) := by
        field_simp [ne_of_gt hN₀, ne_of_gt hS_W]
      _ = (P_X / (p_v * p_w₀) * (1 + δ_X)) *
          (p_w₀ / P_W * (1 + η_W)) := by rw [hXeq, hWeq]
      _ = P_X / (p_v * P_W) *
          (1 + (δ_X + η_W + δ_X * η_W)) := by
        field_simp [ne_of_gt hp_v, ne_of_gt hp_w₀, ne_of_gt hP_W]
        ring
  · calc
      |δ_X + η_W + δ_X * η_W| ≤
          |δ_X + η_W| + |δ_X * η_W| := abs_add_le _ _
      _ ≤ (|δ_X| + |η_W|) + |δ_X| * |η_W| := by
        rw [abs_mul]
        exact add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (ε_X + ε_W) + |δ_X| * |η_W| := by
        exact add_le_add (add_le_add hδ_X hη_W) (le_refl _)
      _ ≤ (ε_X + ε_W) + ε_X * ε_W := by
        exact add_le_add (le_refl _) (by
          calc
            |δ_X| * |η_W| ≤ ε_X * |η_W| :=
              mul_le_mul_of_nonneg_right hδ_X (abs_nonneg _)
            _ ≤ ε_X * ε_W :=
              mul_le_mul_of_nonneg_left hη_W hεX)
      _ = ε_X + ε_W + ε_X * ε_W := by ring

/-- For a sparse residual graph and a nonempty fibre over `R + vw₀`, the ratio of the `X(R)` fibre
sum to the `W(R)` fibre sum (over vertices with two residual ports) is
`P_X / (p(v) P_W) · (1 + η_R)`, with an explicit error. -/
theorem mckayWormaldLemma35_X_to_Wpos_relativeError_of_sparseResidual
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hd : 4 ≤ d)
    (hn : 1 + 4 * R.1.edgeFinset.card ≤ n)
    (hpair : R.1.edgeFinset.card <
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmassX : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmallX : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M)
    (hmassW : ∀ w ∈ mckayWormaldLemma35W R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ + 3) ≤ M)
    (hsmallW : ∀ w ∈ mckayWormaldLemma35W R,
      16 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ M)
    (ε_W : ℝ) (hεW0 : 0 ≤ ε_W) (hεWsmall : 2 * ε_W < 1)
    (hεpoint : ∀ w ∈ (mckayWormaldLemma35W R).filter
        (fun w => 2 ≤ d - 2 * R.1.degree w),
      80 * (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) / M ≤ ε_W) :
    let Wpos := (mckayWormaldLemma35W R).filter
      (fun w => 2 ≤ d - 2 * R.1.degree w)
    let N_X : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N_W : Fin n → ℝ := fun w =>
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let S_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N_X xx
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
    let S_W : ℝ := ∑ w ∈ Wpos, N_W w
    let P_W : ℝ := ∑ w ∈ Wpos, p w
    let ε_X : ℝ :=
      (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
        (T ^ 2 / (2 * P_X))
    ∃ η_R : ℝ,
      S_X / S_W = P_X / (p v * P_W) * (1 + η_R) ∧
        |η_R| ≤ ε_X + ε_W / (1 - 2 * ε_W) +
          ε_X * (ε_W / (1 - 2 * ε_W)) := by
  dsimp only
  let Wpos := (mckayWormaldLemma35W R).filter
    (fun w => 2 ≤ d - 2 * R.1.degree w)
  let N_X : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N_W : Fin n → ℝ := fun w =>
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w₀))
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let S_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N_X xx
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let S_W : ℝ := ∑ w ∈ Wpos, N_W w
  let P_W : ℝ := ∑ w ∈ Wpos, p w
  let ε_X : ℝ :=
    (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
      (T ^ 2 / (2 * P_X))
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  have hcard₀ : (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hw₀'.2 (Ne.symm hw₀'.1)
  have hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := hcard₀.symm
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hports₀ := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀'.1) hw₀'.2 hiell hidouble₀' hit hfiber₀
  have hqv : 2 ≤ d - 2 * R.1.degree v := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports₀.1
  have hqw₀ : 2 ≤ d - 2 * R.1.degree w₀ := by
    apply Nat.descFactorial_pos.mp
    simpa only [mckayWormaldLemma35ResidualPortFactor] using hports₀.2
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hpw₀ : 0 < p w₀ := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree w₀)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree w₀)))
  have hN₀ : 0 < N₀ := by
    dsimp [N₀]
    exact_mod_cast hfiber₀
  have hPraw : 0 < ∑ xx ∈ mckayWormaldLemma35X R,
      (((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ)) *
      (((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ)) := by
    simpa using
      (mckayWormaldLemma35_X_weight_sum_pos_of_sparseResidual R hd hn hpair)
  have hP_X : 0 < P_X := by
    simpa [P_X, p] using hPraw
  have hWposmem : w₀ ∈ Wpos := Finset.mem_filter.mpr ⟨hw₀, hqw₀⟩
  have hP_W : 0 < P_W := by
    simpa [P_W, p] using
      (mckayWormaldLemma35_Wpos_sum_pos_of_anchor R w₀ hw₀ hiell hit hfiber₀)
  have hfiberNat : ∀ w ∈ Wpos, 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w)) := by
    intro w hw
    have hwW : w ∈ mckayWormaldLemma35W R := (Finset.mem_filter.mp hw).1
    have hqw : 2 ≤ d - 2 * R.1.degree w := (Finset.mem_filter.mp hw).2
    have hw' : w ≠ v ∧ ¬ R.1.Adj v w := (Finset.mem_filter.mp hwW).2
    have hgraphComm :
        (R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀ =
          (R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge v w := by
      ext u z
      simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
    have hmassRaw :
        2 * (2 * R.1.edgeFinset.card +
          2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) + 3) ≤ M := by
      simpa only [mckayWormaldLemma35_W_commonGamma, hgraphComm] using
        hmassW w hwW
    have hsmallRaw :
        16 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) ≤ M := by
      simpa only [mckayWormaldLemma35_W_commonGamma, hgraphComm] using
        hsmallW w hwW
    exact mckayWormaldLemma35_W_targetFiber_card_pos_of_anchor
      R w₀ w hw₀'.1 hw'.1 hw₀'.2 hw'.2 hiell hidouble₀ hit hfiber₀ hM hport hg
      hmassRaw hsmallRaw hqw
  have hN_W : ∀ w ∈ Wpos, 0 < N_W w := by
    intro w hw
    change 0 < (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)
    exact_mod_cast hfiberNat w hw
  have hS_W : 0 < S_W := by
    apply Finset.sum_pos'
    · intro w hw
      exact (hN_W w hw).le
    · exact ⟨w₀, hWposmem, hN_W w₀ hWposmem⟩
  have hX : ∃ δ_X : ℝ,
      S_X / N₀ = P_X / (p v * p w₀) * (1 + δ_X) ∧
        |δ_X| ≤ ε_X := by
    obtain ⟨δ_X, hEq, hδ⟩ :=
      mckayWormaldLemma35_X_zeroSafe_relativeError_of_positiveNumerator_ne
        R w₀ (Ne.symm hw₀'.1) hw₀'.2 hiell hidouble₀ hit hfiber₀ hM hport hg hscale
        hmassX hsmallX hPraw
    refine ⟨δ_X, ?_, ?_⟩
    · change (∑ xx ∈ mckayWormaldLemma35X R, N_X xx) / N₀ =
        P_X / (p v * p w₀) * (1 + δ_X)
      rw [Finset.sum_div]
      simpa only [N_X, N₀, P_X, p] using hEq
    · simpa only [ε_X, T, P_X, p, g, ell] using hδ
  have hW : ∃ η_W : ℝ,
      N₀ / S_W = p w₀ / P_W * (1 + η_W) ∧
        |η_W| ≤ ε_W / (1 - 2 * ε_W) := by
    obtain ⟨η_W, hEq, hη⟩ :=
      mckayWormaldLemma35_Wpos_reciprocal_sum_relativeError
        R w₀ hw₀ hiell hit hfiber₀ hM hport hg hmassW hsmallW ε_W hεW0 hεWsmall
        hεpoint
    refine ⟨η_W, ?_, ?_⟩
    · simpa only [Wpos, N_W, N₀, p, S_W, P_W] using hEq
    · exact hη
  have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
  have hεX : 0 ≤ ε_X := by
    have hcoef : 0 ≤ 80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M := by
      apply div_nonneg
      · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · exact hMreal.le
    have hden : 0 ≤ 2 * P_X := mul_nonneg (by norm_num) hP_X.le
    have hquot : 0 ≤ T ^ 2 / (2 * P_X) :=
      div_nonneg (sq_nonneg T) hden
    dsimp [ε_X]
    exact mul_nonneg hcoef hquot
  obtain ⟨η_R, hηeq, hηbound⟩ :=
    mckayWormaldLemma35_X_to_Wpos_relativeError
      hN₀ hS_W hP_W hpv hpw₀ hX hW hεX
  exact ⟨η_R, hηeq, hηbound⟩

/-- The fixed-residual cross-ratio of Lemma 3.5: for a sparse residual graph `R` and a nonempty
fibre over `R + vw₀`, `S_X / S_W = M₂ / (2 p(v)) · (1 + η_R)` with `|η_R| ≤ ε_total`. -/
theorem mckayWormaldLemma35_sparseResidual_crossRatio_relativeError
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hd : 4 ≤ d)
    (hn : 1 + 4 * R.1.edgeFinset.card ≤ n)
    (hpair : R.1.edgeFinset.card <
      (n - 1 - 4 * R.1.edgeFinset.card).choose 2)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber₀ : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)))
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hscale : 2 * R.1.edgeFinset.card + 2 ≤ M)
    (hmassX : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmallX : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M)
    (hmassW : ∀ w ∈ mckayWormaldLemma35W R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ + 3) ≤ M)
    (hsmallW : ∀ w ∈ mckayWormaldLemma35W R,
      16 * mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ ≤ M)
    (ε_W : ℝ) (hεW0 : 0 ≤ ε_W) (hεWsmall : 2 * ε_W < 1)
    (hεpoint : ∀ w ∈ (mckayWormaldLemma35W R).filter
        (fun w => 2 ≤ d - 2 * R.1.degree w),
      80 * (mckayWormaldLemma35_W_commonGamma d R.1 v w v w₀ : ℝ) / M ≤ ε_W)
    (hM2 : 0 < (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) :
    let N_X : (Fin n × Fin n) → ℝ := fun xx =>
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
    let N_W : Fin n → ℝ := fun w =>
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w))
    let p : Fin n → ℝ := fun u =>
      ((d - 2 * R.1.degree u : ℕ) : ℝ) *
        (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
    let T : ℝ := ∑ u : Fin n, p u
    let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
    let ell : ℕ := mckayWormaldSupportDegreeMaximum
      (mckayWormaldLoopedSimpleGraphSupport R.1)
    let S_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N_X xx
    let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
    let S_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, N_W w
    let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
    let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    let e : ℝ := R.1.edgeFinset.card
    let E_X : ℝ :=
      3 * (d : ℝ) ^ 2 * T +
        2 * e * ((d : ℝ) ^ 2) ^ 2
    let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
    let ε_X : ℝ :=
      (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
        (T ^ 2 / (2 * P_X))
    let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
    let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
    let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
    let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
    let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
    let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
    ∃ η_R : ℝ,
      S_X / S_W = M2 / (2 * p v) * (1 + η_R) ∧
        |η_R| ≤ ε_total := by
  dsimp only
  let Wpos := (mckayWormaldLemma35W R).filter
    (fun w => 2 ≤ d - 2 * R.1.degree w)
  let N_X : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N_W : Fin n → ℝ := fun w =>
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
  let N₀ : ℝ := Fintype.card (mckayWormaldDoubleLinkFiber i
    (R.1 ⊔ SimpleGraph.edge v w₀))
  let p : Fin n → ℝ := fun u =>
    ((d - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let S_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N_X xx
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let S_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, N_W w
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
  let M2 : ℝ := (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let E_X : ℝ :=
    3 * (d : ℝ) ^ 2 * T +
      2 * e * ((d : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d : ℝ) ^ 2
  let ε_X : ℝ :=
    (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
      (T ^ 2 / (2 * P_X))
  let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
  let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
  let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
  let ε_mass : ℝ := ((16 * (d : ℝ) - 4) * e) / M2
  let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
  let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
  change ∃ η_R : ℝ,
    S_X / S_W = M2 / (2 * p v) * (1 + η_R) ∧
      |η_R| ≤ ε_total
  have hdcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d := by
    let D : SimpleGraph (Fin n) := R.1 ⊔ SimpleGraph.edge v w₀
    set_option linter.style.haveILetI false in
      letI : DecidableRel D.Adj := fun a b => Classical.propDecidable _
    have hcard : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
      simpa [D] using hfiber₀
    have hcapD :=
      mckayWormaldLemma35_capacity_of_doubleLinkFiber_card_pos
        i D hiell hit hcard
    intro u
    have hcapDu := hcapD u
    have hdeg : R.1.degree u ≤ D.degree u :=
      SimpleGraph.degree_le_of_le (by
        dsimp [D]
        exact le_sup_left)
    exact (Nat.mul_le_mul_left 2 hdeg).trans hcapDu
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  have hcard₀ : (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hw₀'.2 (Ne.symm hw₀'.1)
  have hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := hcard₀.symm
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hports₀ := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀'.1) hw₀'.2 hiell hidouble₀' hit hfiber₀
  have hqv : 2 ≤ d - 2 * R.1.degree v :=
    Nat.descFactorial_pos.mp hports₀.1
  have hpv : 0 < p v := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega : 0 < d - 2 * R.1.degree v)
      (Nat.sub_pos_of_lt (by omega : 1 < d - 2 * R.1.degree v)))
  have hav : 0 <
      (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v : ℝ) := by
    exact_mod_cast hports₀.1
  have hp_eq_port : ∀ u : Fin n, p u =
      (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u : ℝ) := by
    intro u
    by_cases hq : 1 ≤ d - 2 * R.1.degree u
    · dsimp [p, mckayWormaldLemma35ResidualPortFactor]
      norm_num [Nat.cast_descFactorial_two, Nat.cast_mul]
      rw [Nat.cast_sub hq]
      ring
    · have hq0 : d - 2 * R.1.degree u = 0 := by omega
      simp [p, mckayWormaldLemma35ResidualPortFactor, hq0]
  have hmassW' : ∀ w ∈ mckayWormaldLemma35W R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M := by
    intro w hw
    have hgraphComm :
        (R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀ =
          (R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge v w := by
      ext u z
      simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
    simpa only [mckayWormaldLemma35_W_commonGamma, hgraphComm] using
      hmassW w hw
  have hsmallW' : ∀ w ∈ mckayWormaldLemma35W R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M := by
    intro w hw
    have hgraphComm :
        (R.1 ⊔ SimpleGraph.edge v w) ⊔ SimpleGraph.edge v w₀ =
          (R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge v w := by
      ext u z
      simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
    simpa only [mckayWormaldLemma35_W_commonGamma, hgraphComm] using
      hsmallW w hw
  have hsplit := mckayWormaldLemma35_W_capacity_split_of_anchor
    R w₀ hw₀ hfiber₀ hiell hit hM hport hg hmassW' hsmallW'
  have hsupport := mckayWormaldLemma35_W_capacity_split_sum_support R hsplit
  dsimp only at hsupport
  have hSWeq : S_W = ∑ w ∈ Wpos, N_W w := by
    simpa only [S_W, Wpos, N_W] using hsupport.1
  have hPWeq : P_W = ∑ w ∈ Wpos, p w := by
    simpa only [P_W, Wpos, p] using hsupport.2.1
  have hP_Wpos : 0 < ∑ w ∈ Wpos, p w := by
    simpa only [Wpos, p] using
      (mckayWormaldLemma35_Wpos_sum_pos_of_anchor R w₀ hw₀ hiell hit hfiber₀)
  have hP_W : 0 < P_W := by
    rw [hPWeq]
    exact hP_Wpos
  have hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ) := by
    have hP_W' : 0 < ∑ w ∈ mckayWormaldLemma35W R, p w := by
      simpa only [P_W] using hP_W
    rw [← show (∑ w ∈ mckayWormaldLemma35W R, p w) =
        ∑ w ∈ mckayWormaldLemma35W R,
          (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ) by
      apply Finset.sum_congr rfl
      intro w hw
      exact hp_eq_port w]
    exact hP_W'
  have hPraw : 0 < ∑ xx ∈ mckayWormaldLemma35X R,
      (((d - 2 * R.1.degree xx.1 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.1 : ℕ) - 1 : ℕ) : ℝ)) *
      (((d - 2 * R.1.degree xx.2 : ℕ) : ℝ) *
        (((d - 2 * R.1.degree xx.2 : ℕ) - 1 : ℕ) : ℝ)) := by
    simpa using
      (mckayWormaldLemma35_X_weight_sum_pos_of_sparseResidual R hd hn hpair)
  have hP_X : 0 < P_X := by
    simpa [P_X, p] using hPraw
  obtain ⟨η_prod, hprodEq, hprodBound⟩ :=
    mckayWormaldLemma35_X_to_Wpos_relativeError_of_sparseResidual
      R w₀ hw₀ hd hn hpair hiell hit hfiber₀ hM hport hg hscale hmassX hsmallX
      hmassW hsmallW ε_W hεW0 hεWsmall hεpoint
  have hprodEq' :
      S_X / (∑ w ∈ Wpos, N_W w) =
        P_X / (p v * (∑ w ∈ Wpos, p w)) * (1 + η_prod) := by
    simpa only [Wpos, N_X, N_W, p, T, g, ell, S_X, P_X] using hprodEq
  have hprodEq'' :
      S_X / S_W = P_X / (p v * P_W) * (1 + η_prod) := by
    rw [hSWeq, hPWeq]
    exact hprodEq'
  have hεX : 0 ≤ ε_X := by
    have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
    have hcoef : 0 ≤ 80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M := by
      apply div_nonneg
      · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · exact hMreal.le
    have hden : 0 ≤ 2 * P_X := mul_nonneg (by norm_num) hP_X.le
    have hquot : 0 ≤ T ^ 2 / (2 * P_X) :=
      div_nonneg (sq_nonneg T) hden
    dsimp [ε_X]
    exact mul_nonneg hcoef hquot
  have hεW' : 0 ≤ ε_W' := by
    have hden : 0 < 1 - 2 * ε_W := by linarith
    exact div_nonneg hεW0 hden.le
  have hεprod : 0 ≤ ε_prod := by
    dsimp [ε_prod]
    exact add_nonneg (add_nonneg hεX hεW') (mul_nonneg hεX hεW')
  have hθ := mckayWormaldLemma35_residualPort_mainTerm_relative_to_regularM2
    R (by omega) hdcap hM2 hav hPW
  obtain ⟨θ, hθeq, hθbound⟩ := hθ
  have hsumPortT :
      (∑ u : Fin n,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 u : ℝ)) = T := by
    dsimp [T]
    apply Finset.sum_congr rfl
    intro u hu
    exact (hp_eq_port u).symm
  have hsumPortW :
      (∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) = P_W := by
    dsimp [P_W]
    apply Finset.sum_congr rfl
    intro w hw
    exact (hp_eq_port w).symm
  have hsumPortX :
      (∑ xx ∈ mckayWormaldLemma35X R,
        (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.1 : ℝ) *
          (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.2 : ℝ)) = P_X := by
    dsimp [P_X]
    apply Finset.sum_congr rfl
    intro xx hxx
    rw [(hp_eq_port xx.1).symm, (hp_eq_port xx.2).symm]
  have hθeq' :
      P_X / (p v * P_W) = M2 / (2 * p v) * (1 + θ) := by
    have hθeq0 := hθeq
    change
      (∑ xx ∈ mckayWormaldLemma35X R,
          (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.1 : ℝ) *
            (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 xx.2 : ℝ)) /
        ((mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v : ℝ) *
          ∑ w ∈ mckayWormaldLemma35W R,
            (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 w : ℝ)) =
      M2 / (2 * (mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v : ℝ)) *
        (1 + θ) at hθeq0
    rw [hsumPortX, hsumPortW,
      ← hp_eq_port v] at hθeq0
    exact hθeq0
  have hθbound' :
      |θ| ≤ ε_main + ε_mass + ε_main * ε_mass := by
    rw [hsumPortT, hsumPortW] at hθbound
    simpa only [ε_main, ε_mass, ε_mainMass, E_X, E_W, M2, e] using hθbound
  have hT : 0 < T := by
    have hp_nonneg : ∀ u : Fin n, 0 ≤ p u := by
      intro u
      dsimp [p]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    dsimp [T]
    apply Finset.sum_pos'
    · intro u hu
      exact hp_nonneg u
    · exact ⟨v, Finset.mem_univ _, hpv⟩
  have hεmain : 0 ≤ ε_main := by
    have hEW : 0 ≤ E_W := by
      have hdeg : 0 ≤ (R.1.degree v : ℝ) := by
        exact_mod_cast (Nat.zero_le (R.1.degree v))
      have hdeg' : 0 ≤ (R.1.degree v : ℝ) + 1 := by linarith
      dsimp [E_W]
      exact mul_nonneg hdeg' (sq_nonneg _)
    have hEX : 0 ≤ E_X := by
      have he : 0 ≤ e := by
        dsimp [e]
        exact_mod_cast (Nat.zero_le R.1.edgeFinset.card)
      have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
      have hd2sq : 0 ≤ ((d : ℝ) ^ 2) ^ 2 := sq_nonneg _
      dsimp [E_X]
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hd2) hT.le)
        (mul_nonneg (mul_nonneg (by norm_num) he) hd2sq)
    dsimp [ε_main]
    exact div_nonneg
      (add_nonneg (mul_nonneg hT.le hEW) hEX)
      (mul_nonneg hT.le hP_W.le)
  have hεmass : 0 ≤ ε_mass := by
    have he : 0 ≤ e := by
      dsimp [e]
      exact_mod_cast (Nat.zero_le R.1.edgeFinset.card)
    have hdreal : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hcoef : 0 ≤ 16 * (d : ℝ) - 4 := by linarith
    dsimp [ε_mass]
    exact div_nonneg (mul_nonneg hcoef he) hM2.le
  have hεmainMass : 0 ≤ ε_mainMass := by
    dsimp [ε_mainMass]
    exact add_nonneg (add_nonneg hεmain hεmass)
      (mul_nonneg hεmain hεmass)
  have hεprodBound : |η_prod| ≤ ε_prod := by
    simpa only [ε_prod, ε_W', ε_X, T, g, ell, P_X, p] using hprodBound
  have hεtotal : 0 ≤ ε_total := by
    dsimp [ε_total]
    exact add_nonneg (add_nonneg hεprod hεmainMass)
      (mul_nonneg hεprod hεmainMass)
  refine ⟨η_prod + θ + η_prod * θ, ?_, ?_⟩
  · calc
      S_X / S_W = P_X / (p v * P_W) * (1 + η_prod) := hprodEq''
      _ = (M2 / (2 * p v) * (1 + θ)) * (1 + η_prod) := by rw [hθeq']
      _ = M2 / (2 * p v) * (1 + (η_prod + θ + η_prod * θ)) := by
        field_simp [ne_of_gt hpv]
        ring
  · calc
      |η_prod + θ + η_prod * θ| ≤
          |η_prod + θ| + |η_prod * θ| := abs_add_le _ _
      _ ≤ (|η_prod| + |θ|) + |η_prod| * |θ| := by
        rw [abs_mul]
        exact add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (ε_prod + ε_mainMass) + |η_prod| * |θ| := by
        exact add_le_add (add_le_add hεprodBound hθbound') (le_refl _)
      _ ≤ (ε_prod + ε_mainMass) + ε_prod * ε_mainMass := by
        exact add_le_add (le_refl _) (by
          calc
            |η_prod| * |θ| ≤ ε_prod * |θ| :=
              mul_le_mul_of_nonneg_right hεprodBound (abs_nonneg _)
            _ ≤ ε_prod * ε_mainMass :=
              mul_le_mul_of_nonneg_left hθbound' hεprod)
      _ = ε_total := by
        dsimp [ε_total]

/-- For `4 ≤ d = o(√n)`, eventually the fixed-residual cross-ratio estimate
`S_X / S_W = M₂ / (2 p(v)) · (1 + η_R)`, `|η_R| ≤ 3A + (B + B²) + 3A(B + B²)`, holds for every
residual graph with a nonempty fibre over some `R + vw₀`. -/
theorem mckayWormaldSelectors_eventually_sparseResidual_crossRatio_relativeError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ)
          (R : mckayWormaldLemma35ResidualGraph i v r)
          (w₀ : Fin n),
          w₀ ∈ mckayWormaldLemma35W R →
          (i.1.1 : ℕ) = 0 →
          (i.2.2.1 : ℕ) = 0 →
          0 < Fintype.card
            (mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge v w₀)) →
          let N_X : (Fin n × Fin n) → ℝ := fun xx =>
            (Fintype.card (mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
          let N_W : Fin n → ℝ := fun w =>
            Fintype.card (mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge v w))
          let p : Fin n → ℝ := fun u =>
            ((d n - 2 * R.1.degree u : ℕ) : ℝ) *
              (((d n - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
          let S_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N_X xx
          let S_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, N_W w
          let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
          let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
          let A : ℝ := 1280 * S / (n : ℝ)
          let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
          ∃ η_R : ℝ,
            S_X / S_W = M2 / (2 * p v) * (1 + η_R) ∧
              |η_R| ≤ 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2) := by
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hscale := mckayWormaldLemma35_eventually_residual_scale d hd hdegree
  filter_upwards [hbudget, hscale, hd, hpar, eventually_gt_atTop (0 : ℕ)] with
    n hbudget hscale hdn hpar hn
  intro i hi v r R w₀ hw₀ hiell hit hfiber₀
  have hsparse := mckayWormaldLemma35_sparse_capacity_premises_of_selector_bound
    R hi (by omega : 8 * (mckayWormaldN2 n (d n) + 1) ≤ n)
  have hnSparse := hsparse.1
  have hpair := hsparse.2
  dsimp only
  let M : ℕ := n * d n / 2
  let N_X : (Fin n × Fin n) → ℝ := fun xx =>
    (Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let N_W : Fin n → ℝ := fun w =>
    Fintype.card (mckayWormaldDoubleLinkFiber i
      (R.1 ⊔ SimpleGraph.edge v w))
  let p : Fin n → ℝ := fun u =>
    ((d n - 2 * R.1.degree u : ℕ) : ℝ) *
      (((d n - 2 * R.1.degree u : ℕ) - 1 : ℕ) : ℝ)
  let T : ℝ := ∑ u : Fin n, p u
  let g : ℕ := mckayWormaldDegreeMaximum (fun _ : Fin n => d n)
  let ell : ℕ := mckayWormaldSupportDegreeMaximum
    (mckayWormaldLoopedSimpleGraphSupport R.1)
  let S_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, N_X xx
  let P_X : ℝ := ∑ xx ∈ mckayWormaldLemma35X R, p xx.1 * p xx.2
  let S_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, N_W w
  let P_W : ℝ := ∑ w ∈ mckayWormaldLemma35W R, p w
  let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
  let e : ℝ := R.1.edgeFinset.card
  let E_X : ℝ :=
    3 * (d n : ℝ) ^ 2 * T +
      2 * e * ((d n : ℝ) ^ 2) ^ 2
  let E_W : ℝ := ((R.1.degree v : ℝ) + 1) * (d n : ℝ) ^ 2
  let q : ℕ := g * (g + ell)
  let ε_W : ℝ := 320 * (q : ℝ) / M
  let ε_X : ℝ :=
    (80 * ((4 * (g * (g + ell)) : ℕ) : ℝ) / M) *
      (T ^ 2 / (2 * P_X))
  let ε_W' : ℝ := ε_W / (1 - 2 * ε_W)
  let ε_prod : ℝ := ε_X + ε_W' + ε_X * ε_W'
  let ε_main : ℝ := (T * E_W + E_X) / (T * P_W)
  let ε_mass : ℝ := ((16 * (d n : ℝ) - 4) * e) / M2
  let ε_mainMass : ℝ := ε_main + ε_mass + ε_main * ε_mass
  let ε_total : ℝ := ε_prod + ε_mainMass + ε_prod * ε_mainMass
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  have hbase : 0 < M ∧
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d n)) = 2 * M ∧
      4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤ M := by
    simpa only [M, g, ell] using
      (mckayWormaldLemma35_selector_full_budget_of_scale
        R hn hdn hpar hi hbudget)
  have hM : 0 < M := hbase.1
  have hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d n)) = 2 * M :=
    hbase.2.1
  have hfull : 4 * R.1.edgeFinset.card + 1280 * (g * (g + ell)) + 6 ≤ M :=
    hbase.2.2
  have hgEq : g = d n := by
    dsimp [g]
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d n) ⟨0, hn⟩
  have hg : 1 ≤ g := by
    rw [hgEq]
    omega
  have hinputs :=
    mckayWormaldLemma35_sparseResidual_uniform_error_inputs_of_scale
      R w₀ hg hM hfull
  dsimp only at hinputs
  rcases hinputs with
    ⟨hscaleM, hmassX, hsmallX, hmassW, hsmallW, hεW0, hεWsmall, hεpoint⟩
  have hM2 : 0 < M2 := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hdreal : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
    dsimp [M2]
    exact mul_pos (mul_pos hnreal (by positivity)) (by linarith)
  have hdcap : ∀ u : Fin n, 2 * R.1.degree u ≤ d n := by
    let D : SimpleGraph (Fin n) := R.1 ⊔ SimpleGraph.edge v w₀
    set_option linter.style.haveILetI false in
      letI : DecidableRel D.Adj := fun a b => Classical.propDecidable _
    have hcard : 0 < Fintype.card (mckayWormaldDoubleLinkFiber i D) := by
      simpa [D] using hfiber₀
    have hcapD :=
      mckayWormaldLemma35_capacity_of_doubleLinkFiber_card_pos
        i D hiell hit hcard
    intro u
    have hcapDu := hcapD u
    have hdeg : R.1.degree u ≤ D.degree u :=
      SimpleGraph.degree_le_of_le (by
        dsimp [D]
        exact le_sup_left)
    exact (Nat.mul_le_mul_left 2 hdeg).trans hcapDu
  have hw₀' : w₀ ≠ v ∧ ¬ R.1.Adj v w₀ :=
    (Finset.mem_filter.mp hw₀).2
  have hcard₀ : (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hw₀'.2 (Ne.symm hw₀'.1)
  have hidouble₀ : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := hcard₀.symm
  have hidouble₀' : (i.2.1.1 : ℕ) =
      (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
        (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge v w₀)
          Sym2.instFintype
          (fun a b => propDecidable ((R.1 ⊔ SimpleGraph.edge v w₀).Adj a b)))).card := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidouble₀
  have hports₀ := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R (Ne.symm hw₀'.1) hw₀'.2 hiell hidouble₀' hit hfiber₀
  have hPW : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        (mckayWormaldLemma35ResidualPortFactor (d := d n) R.1 w : ℝ) := by
    apply Finset.sum_pos'
    · intro w hw
      exact_mod_cast
        (Nat.zero_le (mckayWormaldLemma35ResidualPortFactor (d := d n) R.1 w))
    · exact ⟨w₀, hw₀, by exact_mod_cast hports₀.2⟩
  have hscaleR := hscale i hi v r R
  have hεbound :=
    mckayWormaldLemma35_sparseResidual_error_total_le_of_selector_scale
      R hn hdn hpar hi hdcap hscaleR.1 hscaleR.2 hPW hbudget
  change ε_total ≤ 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2) at hεbound
  have hcross :=
    mckayWormaldLemma35_sparseResidual_crossRatio_relativeError
      R w₀ hw₀ hdn hnSparse hpair hiell hit hfiber₀ hM hport hg hscaleM
      hmassX hsmallX hmassW hsmallW (320 * (q : ℝ) / M) hεW0 hεWsmall
      hεpoint hM2
  change ∃ η_R : ℝ,
    S_X / S_W = M2 / (2 * p v) * (1 + η_R) ∧
      |η_R| ≤ ε_total at hcross
  obtain ⟨η_R, hηeq, hηbound⟩ := hcross
  refine ⟨η_R, hηeq, hηbound.trans hεbound⟩

/-- The weight `p(v)` of the selected vertex is the same for all residual graphs in
`mckayWormaldLemma35ResidualGraph i v r`. -/
theorem mckayWormaldLemma35_residualPortFactor_eq_of_sameResidualClass
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R R' : mckayWormaldLemma35ResidualGraph i v r) :
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v =
      mckayWormaldLemma35ResidualPortFactor (d := d) R'.1 v := by
  have hR : R.1.degree v + 1 = r := by
    simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R.2.2
  have hR' : R'.1.degree v + 1 = r := by
    simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R'.2.2
  have hdegree : R.1.degree v = R'.1.degree v := by omega
  simp [mckayWormaldLemma35ResidualPortFactor, hdegree]

/-- On `mckayWormaldLemma35ResidualGraph i v r`, the selected vertex has weight
`p(v) = (d - 2(r - 1))(d - 2(r - 1) - 1)`. -/
theorem mckayWormaldLemma35_residualPortFactor_eq_selectedDegree
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) :
    mckayWormaldLemma35ResidualPortFactor (d := d) R.1 v =
      Nat.descFactorial (d - 2 * (r - 1)) 2 := by
  have hR : R.1.degree v + 1 = r := by
    simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R.2.2
  have hdegree : R.1.degree v = r - 1 := by omega
  simp [mckayWormaldLemma35ResidualPortFactor, hdegree]

/-- If the fibre over `R + ab` is nonempty, both `a` and `b` have positive residual-port weight.
The residual-graph type is indexed by `v`, but the conclusion does not depend on it; the proof
re-indexes the same graph at `a`. -/
theorem mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos_at_edge
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (a b : Fin n) (hab : a ≠ b) (hRab : ¬ R.1.Adj a b)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble :
      (i.2.1.1 : ℕ) =
        (@SimpleGraph.edgeFinset (Fin n) (R.1 ⊔ SimpleGraph.edge a b)
          (@SimpleGraph.fintypeEdgeSet (Fin n) (R.1 ⊔ SimpleGraph.edge a b)
            Sym2.instFintype
            (fun x y => propDecidable
              ((R.1 ⊔ SimpleGraph.edge a b).Adj x y)))).card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hfiber : 0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge a b))) :
    0 < mckayWormaldLemma35ResidualPortFactor (d := d) R.1 a ∧
      0 < mckayWormaldLemma35ResidualPortFactor (d := d) R.1 b := by
  let R' : mckayWormaldLemma35ResidualGraph i a
      (mckayWormaldCanonicalDegree R.1 a + 1) :=
    ⟨R.1, R.2.1, by
      rw [mckayWormaldCanonicalDegree_eq_simpleGraph_degree]⟩
  have h := mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos
    R' hab hRab hiell hidouble hit hfiber
  exact h

/-- If the degree-`r` fibre at `v` is nonempty, then `v` has at least two residual ports in every
residual graph `R` of `mckayWormaldLemma35ResidualGraph i v r`. -/
theorem mckayWormaldLemma35_residual_selectedDegree_capacity_of_vertexFiber_pos
    {n d : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hnr : 0 <
      (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card) :
    2 ≤ d - 2 * R.1.degree v := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hnr
  have hdouble :
      mckayWormaldDoubleLinkCellDegree p.1.1 v = r :=
    (Finset.mem_filter.mp hp).2
  have hloop : mckayWormaldLoopPairCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_loopCount_eq i p]
    exact_mod_cast hiell
  have htriple : mckayWormaldTripleLinkCount p.1.1 = 0 := by
    rw [mckayWormaldConfigurationClass_tripleLinkCount_eq i p]
    exact_mod_cast hit
  have hclean :=
    mckayWormald_cleanSingleLinkCellDegree_add_two_mul_doubleLinkCellDegree_eq
      p.1.2 hloop htriple v
  have hR : R.1.degree v + 1 = r := by
    simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R.2.2
  omega

/-- If the `X(R)` fibre sum is positive and `v`, `w₀` both have two residual ports, the fibre over
`R + vw₀` is nonempty. The proof applies the two-edge switching positivity theorem with an
`X(R)` edge as the source. -/
theorem mckayWormaldLemma35_W_targetFiber_card_pos_of_positiveX
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r) (w₀ : Fin n)
    (hw₀ : w₀ ∈ mckayWormaldLemma35W R)
    (hqw₀ : 2 ≤ d - 2 * R.1.degree w₀)
    (hqv : 2 ≤ d - 2 * R.1.degree v)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmassX : ∀ xx ∈ mckayWormaldLemma35X R,
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) + 3) ≤ M)
    (hsmallX : ∀ xx ∈ mckayWormaldLemma35X R,
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
          (fun _ : Fin n => d) ≤ M)
    (hXpos : 0 <
      ∑ xx ∈ mckayWormaldLemma35X R,
        Fintype.card (mckayWormaldDoubleLinkFiber i
          (R.1 ⊔ SimpleGraph.edge xx.1 xx.2))) :
    0 < Fintype.card
      (mckayWormaldDoubleLinkFiber i (R.1 ⊔ SimpleGraph.edge v w₀)) := by
  obtain ⟨xx, hxx, hfiberX⟩ := (Finset.sum_pos_iff).mp hXpos
  have hxxdata := (Finset.mem_filter.mp hxx).2
  rcases hxxdata with ⟨hxxlt, hxv, hx'v, hRxx⟩
  have hw₀data := (Finset.mem_filter.mp hw₀).2
  have hcardX : (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hRxx (ne_of_lt hxxlt)
  have hidoubleX : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).edgeFinset.card := hcardX.symm
  have hcardW : (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card =
      R.1.edgeFinset.card + 1 :=
    SimpleGraph.card_edgeFinset_sup_edge R.1 hw₀data.2 (Ne.symm hw₀data.1)
  have hidoubleW : (i.2.1.1 : ℕ) =
      (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
    calc
      (i.2.1.1 : ℕ) = R.1.edgeFinset.card + 1 := R.2.1.symm
      _ = (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := hcardW.symm
  have hD1 : ¬ (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).Adj v w₀ := by
    intro h
    rw [SimpleGraph.sup_adj] at h
    rcases h with hR | hE
    · exact hw₀data.2 hR
    · rcases (SimpleGraph.edge_adj xx.1 xx.2 v w₀).mp hE |>.1 with hE | hE
      · exact hxv hE.1.symm
      · exact hx'v hE.1.symm
  have hportsX :=
    mckayWormaldLemma35_residualPortFactor_pos_of_fiber_card_pos_at_edge
      R xx.1 xx.2 (ne_of_lt hxxlt) hRxx hiell
      (by
        simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using hidoubleX)
      hit hfiberX
  have hqx : 2 ≤ d - 2 * R.1.degree xx.1 := by
    exact Nat.descFactorial_pos.mp hportsX.1
  have hqx' : 2 ≤ d - 2 * R.1.degree xx.2 := by
    exact Nat.descFactorial_pos.mp hportsX.2
  have hgraphComm :
      (R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge xx.1 xx.2 =
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀ := by
    ext a b
    simp [SimpleGraph.sup_adj, or_assoc, or_left_comm, or_comm]
  have hmassCommon :
      2 * (2 * R.1.edgeFinset.card +
        2 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge xx.1 xx.2))
          (fun _ : Fin n => d) + 3) ≤ M := by
    simpa only [hgraphComm] using hmassX xx hxx
  have hsmallCommon :
      16 * mckayWormaldLoopUpperCollisionScale
          (mckayWormaldLoopedSimpleGraphSupport
            ((R.1 ⊔ SimpleGraph.edge v w₀) ⊔ SimpleGraph.edge xx.1 xx.2))
          (fun _ : Fin n => d) ≤ M := by
    simpa only [hgraphComm] using hsmallX xx hxx
  rcases lt_or_gt_of_ne (Ne.symm hw₀data.1) with hvw₀lt | hw₀vlt
  · exact mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
      i R.1 xx.1 xx.2 v w₀ (ne_of_lt hxxlt) hvw₀lt hRxx hw₀data.2 hD1
      hiell hidoubleW hidoubleX hit hfiberX hM hport hg hmassCommon hsmallCommon
      hqv hqw₀
  · have hRvw₀' : ¬ R.1.Adj w₀ v := by
      intro h
      exact hw₀data.2 ((R.1.adj_comm w₀ v).mp h)
    have hD1' : ¬ (R.1 ⊔ SimpleGraph.edge xx.1 xx.2).Adj w₀ v := by
      intro h
      exact hD1 ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2).adj_comm w₀ v |>.mp h)
    have hgraphW : R.1 ⊔ SimpleGraph.edge w₀ v =
        R.1 ⊔ SimpleGraph.edge v w₀ := by
      rw [SimpleGraph.edge_comm w₀ v]
    have hcardW' :
        (R.1 ⊔ SimpleGraph.edge w₀ v).edgeFinset.card =
          (R.1 ⊔ SimpleGraph.edge v w₀).edgeFinset.card := by
      simpa only [SimpleGraph.edgeFinset_card, Fintype.card_eq_nat_card] using
        congrArg (fun G : SimpleGraph (Fin n) => Nat.card G.edgeSet) hgraphW
    have hidoubleW' : (i.2.1.1 : ℕ) =
        (R.1 ⊔ SimpleGraph.edge w₀ v).edgeFinset.card :=
      hidoubleW.trans hcardW'.symm
    have htarget :
        0 < Fintype.card
          (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge w₀ v)) :=
      mckayWormaldLemma35_targetFiber_card_pos_of_capacity_ne
        i R.1 xx.1 xx.2 w₀ v (ne_of_lt hxxlt) hw₀vlt hRxx hRvw₀' hD1'
        hiell hidoubleW' hidoubleX hit hfiberX hM hport hg
        (by simpa only [hgraphW] using hmassCommon)
        (by simpa only [hgraphW] using hsmallCommon)
        hqw₀ hqv
    simpa only [hgraphW] using htarget

/-- Under the collision bounds, if the `W(R)` fibre sum vanishes then so does the `X(R)` fibre sum.
This lets the cross-residual sum ignore residual graphs with zero `W(R)` mass. -/
theorem mckayWormaldLemma35_X_sum_card_eq_zero_of_W_sum_card_eq_zero
    {n d M : ℕ} {i : mckayWormaldClassIndex n d} {v : Fin n} {r : ℕ}
    (R : mckayWormaldLemma35ResidualGraph i v r)
    (hcapacity : ∃ w₀ : Fin n, w₀ ∈ mckayWormaldLemma35W R ∧
      2 ≤ d - 2 * R.1.degree w₀)
    (hqv : 2 ≤ d - 2 * R.1.degree v)
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hM : 0 < M)
    (hport : Fintype.card (mckayWormaldPort (fun _ : Fin n => d)) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d))
    (hmassX : ∀ w₀ ∈ mckayWormaldLemma35W R,
      2 ≤ d - 2 * R.1.degree w₀ →
      ∀ xx ∈ mckayWormaldLemma35X R,
        2 * (2 * R.1.edgeFinset.card +
          2 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) + 3) ≤ M)
    (hsmallX : ∀ w₀ ∈ mckayWormaldLemma35W R,
      2 ≤ d - 2 * R.1.degree w₀ →
      ∀ xx ∈ mckayWormaldLemma35X R,
        16 * mckayWormaldLoopUpperCollisionScale
            (mckayWormaldLoopedSimpleGraphSupport
              ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔ SimpleGraph.edge v w₀))
            (fun _ : Fin n => d) ≤ M)
    (hWzero : ∑ w ∈ mckayWormaldLemma35W R,
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w)) = 0) :
    ∑ xx ∈ mckayWormaldLemma35X R,
      Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) = 0 := by
  by_contra hXzero
  have hXpos : 0 <
      ∑ xx ∈ mckayWormaldLemma35X R,
        Fintype.card (mckayWormaldDoubleLinkFiber i
          (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) :=
    Nat.pos_of_ne_zero hXzero
  obtain ⟨w₀, hw₀, hqw₀⟩ := hcapacity
  have hWpos := mckayWormaldLemma35_W_targetFiber_card_pos_of_positiveX
    R w₀ hw₀ hqw₀ hqv hiell hit hM hport hg
    (hmassX w₀ hw₀ hqw₀) (hsmallX w₀ hw₀ hqw₀) hXpos
  have hWposSum : 0 <
      ∑ w ∈ mckayWormaldLemma35W R,
        Fintype.card (mckayWormaldDoubleLinkFiber i
          (R.1 ⊔ SimpleGraph.edge v w)) :=
    (Finset.sum_pos_iff).mpr ⟨w₀, hw₀, hWpos⟩
  omega

/-- If `S_X(R) / S_W(R) = K (1 + δ_R)` with `|δ_R| ≤ ε` and `S_W(R) > 0` for every `R`, then
`∑ S_X / ∑ S_W = K (1 + δ)` with `|δ| ≤ ε`. -/
theorem mckayWormaldLemma35_uniform_residual_sum_relativeError
    {α : Type*} [Fintype α]
    (S_X S_W : α → ℝ) (K ε : ℝ)
    (hS_W : ∀ R, 0 < S_W R)
    (hSsum : 0 < ∑ R, S_W R)
    (hpoint : ∀ R, ∃ δ_R : ℝ,
      S_X R / S_W R = K * (1 + δ_R) ∧ |δ_R| ≤ ε) :
    ∃ δ : ℝ,
      (∑ R, S_X R) / (∑ R, S_W R) = K * (1 + δ) ∧
        |δ| ≤ ε := by
  choose δ hδeq hδbound using hpoint
  let δbar : ℝ := (∑ R, S_W R * δ R) / (∑ R, S_W R)
  have hsum_abs :
      |∑ R, S_W R * δ R| ≤ ∑ R, S_W R * |δ R| := by
    calc
      |∑ R, S_W R * δ R| ≤ ∑ R, |S_W R * δ R| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ R, S_W R * |δ R| := by
        apply Finset.sum_congr rfl
        intro R hR
        rw [abs_mul, abs_of_pos (hS_W R)]
  have hweighted :
      (∑ R, S_W R * |δ R|) ≤ ε * (∑ R, S_W R) := by
    calc
      (∑ R, S_W R * |δ R|) ≤ ∑ R, S_W R * ε := by
        apply Finset.sum_le_sum
        intro R hR
        exact mul_le_mul_of_nonneg_left (hδbound R) (hS_W R).le
      _ = ε * (∑ R, S_W R) := by
        rw [← Finset.sum_mul]
        ring
  have hδbar : |δbar| ≤ ε := by
    dsimp [δbar]
    rw [abs_div, abs_of_pos hSsum]
    apply (div_le_iff₀ hSsum).2
    exact hsum_abs.trans hweighted
  have hsumX :
      (∑ R, S_X R) = K * (∑ R, S_W R) * (1 + δbar) := by
    calc
      (∑ R, S_X R) = ∑ R, K * S_W R * (1 + δ R) := by
        apply Finset.sum_congr rfl
        intro R hR
        calc
          S_X R = (K * (1 + δ R)) * S_W R :=
            (div_eq_iff (ne_of_gt (hS_W R))).mp (hδeq R)
          _ = K * S_W R * (1 + δ R) := by ring
      _ = K * (∑ R, S_W R * (1 + δ R)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro R hR
        ring
      _ = K * ((∑ R, S_W R) + ∑ R, S_W R * δ R) := by
        congr 1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro R hR
        ring
      _ = K * (∑ R, S_W R) * (1 + δbar) := by
        dsimp [δbar]
        field_simp [ne_of_gt hSsum]
  refine ⟨δbar, ?_, hδbar⟩
  rw [hsumX]
  field_simp [ne_of_gt hSsum]

/-- The version of `mckayWormaldLemma35_uniform_residual_sum_relativeError` in which `S_W(R) ≥ 0`,
the pointwise estimate is only required where `S_W(R) > 0`, and `S_X(R) = 0` where `S_W(R) = 0`. -/
theorem mckayWormaldLemma35_uniform_residual_sum_relativeError_of_support
    {α : Type*} [Fintype α]
    (S_X S_W : α → ℝ) (K ε : ℝ)
    (hS_W_nonneg : ∀ R, 0 ≤ S_W R)
    (hSsum : 0 < ∑ R, S_W R)
    (hzero : ∀ R, S_W R = 0 → S_X R = 0)
    (hpoint : ∀ R, 0 < S_W R → ∃ δ_R : ℝ,
      S_X R / S_W R = K * (1 + δ_R) ∧ |δ_R| ≤ ε) :
    ∃ δ : ℝ,
      (∑ R, S_X R) / (∑ R, S_W R) = K * (1 + δ) ∧
        |δ| ≤ ε := by
  have hε : 0 ≤ ε := by
    obtain ⟨R, _, hRpos⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun R _ => hS_W_nonneg R)).mp hSsum
    obtain ⟨δ_R, hδeq, hδbound⟩ := hpoint R hRpos
    exact (abs_nonneg δ_R).trans hδbound
  have hpoint' : ∀ R, ∃ δ_R : ℝ,
      S_X R = K * S_W R * (1 + δ_R) ∧ |δ_R| ≤ ε := by
    intro R
    by_cases hpos : 0 < S_W R
    · obtain ⟨δ_R, hδeq, hδbound⟩ := hpoint R hpos
      refine ⟨δ_R, ?_, hδbound⟩
      have hscaled := (div_eq_iff (ne_of_gt hpos)).mp hδeq
      calc
        S_X R = (K * (1 + δ_R)) * S_W R := hscaled
        _ = K * S_W R * (1 + δ_R) := by ring
    · have hWzero : S_W R = 0 := by
        apply le_antisymm
        · exact le_of_not_gt hpos
        · exact hS_W_nonneg R
      have hXzero := hzero R hWzero
      refine ⟨0, ?_, ?_⟩
      · simp [hWzero, hXzero]
      · simp [hε]
  choose δ hδeq hδbound using hpoint'
  let δbar : ℝ := (∑ R, S_W R * δ R) / (∑ R, S_W R)
  have hsum_abs :
      |∑ R, S_W R * δ R| ≤ ∑ R, S_W R * |δ R| := by
    calc
      |∑ R, S_W R * δ R| ≤ ∑ R, |S_W R * δ R| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ R, S_W R * |δ R| := by
        apply Finset.sum_congr rfl
        intro R hR
        rw [abs_mul, abs_of_nonneg (hS_W_nonneg R)]
  have hweighted :
      (∑ R, S_W R * |δ R|) ≤ ε * (∑ R, S_W R) := by
    calc
      (∑ R, S_W R * |δ R|) ≤ ∑ R, S_W R * ε := by
        apply Finset.sum_le_sum
        intro R hR
        exact mul_le_mul_of_nonneg_left (hδbound R) (hS_W_nonneg R)
      _ = ε * (∑ R, S_W R) := by
        rw [← Finset.sum_mul]
        ring
  have hδbar : |δbar| ≤ ε := by
    dsimp [δbar]
    rw [abs_div, abs_of_pos hSsum]
    apply (div_le_iff₀ hSsum).2
    exact hsum_abs.trans hweighted
  have hsumX :
      (∑ R, S_X R) = K * (∑ R, S_W R) * (1 + δbar) := by
    calc
      (∑ R, S_X R) = ∑ R, K * S_W R * (1 + δ R) := by
        apply Finset.sum_congr rfl
        intro R hR
        exact hδeq R
      _ = K * (∑ R, S_W R * (1 + δ R)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro R hR
        ring
      _ = K * ((∑ R, S_W R) + ∑ R, S_W R * δ R) := by
        congr 1
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro R hR
        ring
      _ = K * (∑ R, S_W R) * (1 + δbar) := by
        dsimp [δbar]
        field_simp [ne_of_gt hSsum]
  refine ⟨δbar, ?_, hδbar⟩
  rw [hsumX]
  field_simp [ne_of_gt hSsum]

/-- For `4 ≤ d = o(√n)`, eventually, for every class with at most `N₂` double links and no loops or
triple links and every `1 ≤ r ≤ delta` with nonempty degree-`r` and degree-`(r - 1)` fibres,
`∑_R S_X(R) / ∑_R S_W(R) = M₂ / (2p) · (1 + δ)` with `|δ| ≤ ε`, where
`p = (d - 2(r - 1))(d - 2(r - 1) - 1)`. -/
theorem mckayWormaldSelectors_eventually_crossResidualSum_relativeError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ),
          1 ≤ r →
          r ≤ i.2.1.1 →
          (i.1.1 : ℕ) = 0 →
          (i.2.2.1 : ℕ) = 0 →
          0 <
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card →
          0 <
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card →
          let S_X :
              mckayWormaldLemma35ResidualGraph i v r → ℝ := fun R =>
            ∑ xx ∈ mckayWormaldLemma35X R,
              (Fintype.card (mckayWormaldDoubleLinkFiber i
                (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
          let S_W :
              mckayWormaldLemma35ResidualGraph i v r → ℝ := fun R =>
            ∑ w ∈ mckayWormaldLemma35W R,
              (Fintype.card (mckayWormaldDoubleLinkFiber i
                (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)
          let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
          let p : ℝ :=
            ((d n - 2 * (r - 1) : ℕ) : ℝ) *
              (((d n - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)
          let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
          let A : ℝ := 1280 * S / (n : ℝ)
          let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
          let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
          ∃ δ : ℝ,
            (∑ R, S_X R) / (∑ R, S_W R) =
              M2 / (2 * p) * (1 + δ) ∧
                |δ| ≤ ε := by
  have hbudget := mckayWormaldSelectors_eventually_full_budget_scale d hd hdegree
  have hscale := mckayWormaldLemma35_eventually_residual_scale d hd hdegree
  have hcross :=
    mckayWormaldSelectors_eventually_sparseResidual_crossRatio_relativeError
      d hd hpar hdegree
  filter_upwards [hbudget, hscale, hcross, hd, hpar,
      eventually_gt_atTop (0 : ℕ)] with
    n hbudget hscale hcross hdn hpar hn
  intro i hi v r hr hrd hiell hit hnr hnprev
  dsimp only
  let S_X : mckayWormaldLemma35ResidualGraph i v r → ℝ := fun R =>
    ∑ xx ∈ mckayWormaldLemma35X R,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let S_W : mckayWormaldLemma35ResidualGraph i v r → ℝ := fun R =>
    ∑ w ∈ mckayWormaldLemma35W R,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)
  let M2 : ℝ := (n : ℝ) * (d n) * ((d n : ℝ) - 1)
  let p : ℝ :=
    ((d n - 2 * (r - 1) : ℕ) : ℝ) *
      (((d n - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  have hM : ∀ R : mckayWormaldLemma35ResidualGraph i v r,
      0 < n * d n / 2 := by
    intro R
    exact (mckayWormaldLemma35_selector_full_budget_of_scale
      R hn hdn hpar hi hbudget).1
  have hport : ∀ R : mckayWormaldLemma35ResidualGraph i v r,
      Fintype.card (mckayWormaldPort (fun _ : Fin n => d n)) =
        2 * (n * d n / 2) := by
    intro R
    exact (mckayWormaldLemma35_selector_full_budget_of_scale
      R hn hdn hpar hi hbudget).2.1
  have hgEq :
      mckayWormaldDegreeMaximum (fun _ : Fin n => d n) = d n := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d n) ⟨0, hn⟩
  have hg : 1 ≤ mckayWormaldDegreeMaximum (fun _ : Fin n => d n) := by
    rw [hgEq]
    omega
  have hS_W_nonneg : ∀ R, 0 ≤ S_W R := by
    intro R
    dsimp [S_W]
    apply Finset.sum_nonneg
    intro w hw
    exact_mod_cast
      (Nat.zero_le (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w))))
  have hWnat :=
    mckayWormaldConfigurationClass_vertexDegreeFiber_card_mul_eq_W_sum i v r
  have hWtotalNat :
      0 < ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) := by
    rw [← hWnat]
    exact Nat.mul_pos (by omega) hnr
  have hSsum : 0 < ∑ R, S_W R := by
    obtain ⟨R, hRmem, hRpos⟩ := (Finset.sum_pos_iff).mp hWtotalNat
    apply Finset.sum_pos' (fun R _ => hS_W_nonneg R)
    refine ⟨R, Finset.mem_univ _, ?_⟩
    change 0 < (∑ w ∈ mckayWormaldLemma35W R,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w)) : ℝ))
    exact_mod_cast hRpos
  have hzero : ∀ R, S_W R = 0 → S_X R = 0 := by
    intro R hWzero
    have hsparse := mckayWormaldLemma35_sparse_capacity_premises_of_selector_bound
      R hi (by omega : 8 * (mckayWormaldN2 n (d n) + 1) ≤ n)
    have hcapacity :=
      mckayWormaldLemma35_W_capacity_pos_of_sparseResidual R hdn
        hsparse.1 hsparse.2
    have hqv :=
      mckayWormaldLemma35_residual_selectedDegree_capacity_of_vertexFiber_pos
        R hiell hit hnr
    have hbase := mckayWormaldLemma35_selector_full_budget_of_scale
      R hn hdn hpar hi hbudget
    have hmassX :
        ∀ w₀ ∈ mckayWormaldLemma35W R,
          2 ≤ d n - 2 * R.1.degree w₀ →
          ∀ xx ∈ mckayWormaldLemma35X R,
            2 * (2 * R.1.edgeFinset.card +
              2 * mckayWormaldLoopUpperCollisionScale
                (mckayWormaldLoopedSimpleGraphSupport
                  ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔
                    SimpleGraph.edge v w₀))
                (fun _ : Fin n => d n) + 3) ≤ n * d n / 2 := by
      intro w₀ hw₀ hqw₀ xx hxx
      have hinputs :=
        mckayWormaldLemma35_sparseResidual_uniform_error_inputs_of_scale
          R w₀ hg hbase.1 hbase.2.2
      dsimp only at hinputs
      exact hinputs.2.1 xx hxx
    have hsmallX :
        ∀ w₀ ∈ mckayWormaldLemma35W R,
          2 ≤ d n - 2 * R.1.degree w₀ →
          ∀ xx ∈ mckayWormaldLemma35X R,
            16 * mckayWormaldLoopUpperCollisionScale
                (mckayWormaldLoopedSimpleGraphSupport
                  ((R.1 ⊔ SimpleGraph.edge xx.1 xx.2) ⊔
                    SimpleGraph.edge v w₀))
                (fun _ : Fin n => d n) ≤ n * d n / 2 := by
      intro w₀ hw₀ hqw₀ xx hxx
      have hinputs :=
        mckayWormaldLemma35_sparseResidual_uniform_error_inputs_of_scale
          R w₀ hg hbase.1 hbase.2.2
      dsimp only at hinputs
      exact hinputs.2.2.1 xx hxx
    have hWzeroNat :
        ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) = 0 := by
      change
        (∑ w ∈ mckayWormaldLemma35W R,
          (Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)) = 0 at hWzero
      exact_mod_cast hWzero
    have hXzeroNat :=
      mckayWormaldLemma35_X_sum_card_eq_zero_of_W_sum_card_eq_zero
        R hcapacity hqv hiell hit hbase.1 hbase.2.1 hg hmassX hsmallX hWzeroNat
    change
      (∑ xx ∈ mckayWormaldLemma35X R,
        (Fintype.card (mckayWormaldDoubleLinkFiber i
          (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)) = 0
    exact_mod_cast hXzeroNat
  have hpoint : ∀ R, 0 < S_W R → ∃ δ_R : ℝ,
      S_X R / S_W R = M2 / (2 * p) * (1 + δ_R) ∧
        |δ_R| ≤ ε := by
    intro R hRpos
    have hRposNat :
        0 < ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) := by
      change
        0 < (∑ w ∈ mckayWormaldLemma35W R,
          (Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)) at hRpos
      exact_mod_cast hRpos
    obtain ⟨w₀, hw₀, hfiber₀⟩ := (Finset.sum_pos_iff).mp hRposNat
    obtain ⟨η_R, hηeq, hηbound⟩ :=
      hcross i hi v r R w₀ hw₀ hiell hit hfiber₀
    dsimp only at hηeq hηbound
    have hRv : R.1.degree v = r - 1 := by
      have hRv' : R.1.degree v + 1 = r := by
        simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R.2.2
      omega
    let pR : ℝ :=
      ((d n - 2 * R.1.degree v : ℕ) : ℝ) *
        (((d n - 2 * R.1.degree v : ℕ) - 1 : ℕ) : ℝ)
    change S_X R / S_W R = M2 / (2 * pR) * (1 + η_R) at hηeq
    have hpR : pR = p := by
      simp [pR, p, hRv]
    rw [hpR] at hηeq
    refine ⟨η_R, hηeq, ?_⟩
    simpa [ε, A, B, S] using hηbound
  have haggregate :=
    mckayWormaldLemma35_uniform_residual_sum_relativeError_of_support
      S_X S_W (M2 / (2 * p)) ε hS_W_nonneg hSsum hzero hpoint
  exact haggregate

/-- If `|δ| ≤ ε < 1`, then `(K (1 + δ))⁻¹ = K⁻¹ (1 + η)` with `|η| ≤ ε / (1 - ε)`. -/
theorem mckayWormald_relativeError_reciprocal
    {K ε δ : ℝ} (hK : K ≠ 0) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ : |δ| ≤ ε) :
    ∃ η : ℝ,
      (K * (1 + δ))⁻¹ = K⁻¹ * (1 + η) ∧
        |η| ≤ ε / (1 - ε) := by
  have hδlower : -ε ≤ δ := by
    have h := (abs_le.mp hδ).1
    linarith
  have hden : 0 < 1 + δ := by
    linarith
  refine ⟨-δ / (1 + δ), ?_, ?_⟩
  · field_simp [hK, ne_of_gt hden]
    ring
  · rw [abs_div, abs_neg, abs_of_pos hden]
    calc
      |δ| / (1 + δ) ≤ ε / (1 + δ) := by
        exact div_le_div_of_nonneg_right hδ (le_of_lt hden)
      _ ≤ ε / (1 - ε) := by
        apply (div_le_div_iff₀ hden (by linarith)).2
        nlinarith

/-- The adjacent-degree ratio of Lemma 3.5: for `4 ≤ d = o(√n)`, eventually
`n_r / n_(r-1) = (delta - r + 1) / r · 2p / M₂ · (1 + η)` with `|η| ≤ ε / (1 - ε)`, for every class
with at most `N₂` double links and no loops or triple links and every `1 ≤ r ≤ delta` with both
fibres nonempty. -/
theorem mckayWormaldSelectors_eventually_vertexDegreeFiber_ratio_relativeError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ),
          1 ≤ r →
          r ≤ i.2.1.1 →
          (i.1.1 : ℕ) = 0 →
          (i.2.2.1 : ℕ) = 0 →
          0 <
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card →
          0 <
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card →
          let n_r : ℝ :=
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
          let n_prev : ℝ :=
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card
          let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
          let p : ℝ :=
            ((d n - 2 * (r - 1) : ℕ) : ℝ) *
              (((d n - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)
          let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
          let A : ℝ := 1280 * S / (n : ℝ)
          let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
          let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
          let ε' : ℝ := ε / (1 - ε)
          ∃ η : ℝ,
            n_r / n_prev =
              ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
                (2 * p / M2) * (1 + η) ∧
              |η| ≤ ε' := by
  have haggregate :=
    mckayWormaldSelectors_eventually_crossResidualSum_relativeError
      d hd hpar hdegree
  have hendpoint := mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      (let S : ℕ := mckayWormaldN2 n (d n) + d n + 2
       let A : ℝ := 1280 * (S : ℝ) / (n : ℝ)
       let B : ℝ := 128 * ((d n : ℝ) + (S : ℝ)) / (n : ℝ)
       3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)) < 1 :=
    (tendsto_order.1 hendpoint).2 (1 : ℝ) (by norm_num)
  filter_upwards [haggregate, hsmall, hd, eventually_gt_atTop (0 : ℕ)] with
    n haggregate hsmall hdn hn
  intro i hi v r hr hrd hiell hit hnr hnprev
  dsimp only
  let n_r : ℝ :=
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
  let n_prev : ℝ :=
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v (r - 1)).card
  let S_X : mckayWormaldLemma35ResidualGraph i v r → ℝ := fun R =>
    ∑ xx ∈ mckayWormaldLemma35X R,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ)
  let S_W : mckayWormaldLemma35ResidualGraph i v r → ℝ := fun R =>
    ∑ w ∈ mckayWormaldLemma35W R,
      (Fintype.card (mckayWormaldDoubleLinkFiber i
        (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)
  let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
  let p : ℝ :=
    ((d n - 2 * (r - 1) : ℕ) : ℝ) *
      (((d n - 2 * (r - 1) : ℕ) - 1 : ℕ) : ℝ)
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  let ε' : ℝ := ε / (1 - ε)
  have hε1 : ε < 1 := by
    simpa [ε, A, B, S] using hsmall
  have hε0 : 0 ≤ ε := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hS0 : (0 : ℝ) ≤ S := by
      dsimp [S]
      exact_mod_cast (Nat.zero_le (mckayWormaldN2 n (d n) + d n + 2))
    have hdn0 : (0 : ℝ) ≤ d n := by
      exact_mod_cast (Nat.zero_le (d n))
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (mul_nonneg (by norm_num) hS0) hnreal.le
    have hB0 : 0 ≤ B := by
      dsimp [B]
      apply div_nonneg
      · exact mul_nonneg (by norm_num) (add_nonneg hdn0 hS0)
      · exact hnreal.le
    dsimp [ε]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
      (mul_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
  have hWnat :=
    mckayWormaldConfigurationClass_vertexDegreeFiber_card_mul_eq_W_sum i v r
  have hWtotalNat :
      0 < ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ w ∈ mckayWormaldLemma35W R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) := by
    rw [← hWnat]
    exact Nat.mul_pos (by omega) hnr
  have hXnat :=
    mckayWormaldConfigurationClass_vertexDegreeFiber_pred_card_mul_eq_X_sum
      i v r hr hrd
  have hXtotalNat :
      0 < ∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ xx ∈ mckayWormaldLemma35X R,
          Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) := by
    rw [← hXnat]
    exact Nat.mul_pos (by omega) hnprev
  have hWsum :
      (∑ R, S_W R) =
        ((∑ R : mckayWormaldLemma35ResidualGraph i v r,
          ∑ w ∈ mckayWormaldLemma35W R,
            Fintype.card (mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge v w))) : ℝ) := by
    change
      (∑ R : mckayWormaldLemma35ResidualGraph i v r,
        ∑ w ∈ mckayWormaldLemma35W R,
          (Fintype.card (mckayWormaldDoubleLinkFiber i
            (R.1 ⊔ SimpleGraph.edge v w)) : ℝ)) = _
    rfl
  have hXsum :
      (∑ R, S_X R) =
        ((∑ R : mckayWormaldLemma35ResidualGraph i v r,
          Finset.sum (mckayWormaldLemma35X R)
            (fun xx : Fin n × Fin n =>
              Fintype.card (mckayWormaldDoubleLinkFiber i
                (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)))) : ℝ) := by
    change
      (∑ R : mckayWormaldLemma35ResidualGraph i v r,
        Finset.sum (mckayWormaldLemma35X R)
          (fun xx : Fin n × Fin n =>
            (Fintype.card (mckayWormaldDoubleLinkFiber i
              (R.1 ⊔ SimpleGraph.edge xx.1 xx.2)) : ℝ))) = _
    rfl
  have hWpos : 0 < ∑ R, S_W R := by
    rw [hWsum]
    exact_mod_cast hWtotalNat
  have hXpos : 0 < ∑ R, S_X R := by
    rw [hXsum]
    exact_mod_cast hXtotalNat
  obtain ⟨R, _, _⟩ := (Finset.sum_pos_iff).mp hWtotalNat
  have hqv := mckayWormaldLemma35_residual_selectedDegree_capacity_of_vertexFiber_pos
    R hiell hit hnr
  have hRdegree : R.1.degree v = r - 1 := by
    have hRdegree' : R.1.degree v + 1 = r := by
      simpa only [mckayWormaldCanonicalDegree_eq_simpleGraph_degree] using R.2.2
    omega
  have hp2 : 2 ≤ d n - 2 * (r - 1) := by
    omega
  have hp : 0 < p := by
    dsimp [p]
    exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hM2 : 0 < M2 := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hdreal : (4 : ℝ) ≤ d n := by exact_mod_cast hdn
    dsimp [M2]
    exact mul_pos (mul_pos hnreal (by positivity)) (by linarith)
  have hK : M2 / (2 * p) ≠ 0 :=
    ne_of_gt (div_pos hM2 (mul_pos (by norm_num) hp))
  have hagg := haggregate i hi v r hr hrd hiell hit hnr hnprev
  dsimp only at hagg
  change ∃ δ : ℝ,
    (∑ R, S_X R) / (∑ R, S_W R) =
      M2 / (2 * p) * (1 + δ) ∧ |δ| ≤ ε at hagg
  obtain ⟨δ, hδeq, hδbound⟩ := hagg
  obtain ⟨η, hηeq, hηbound⟩ :=
    mckayWormald_relativeError_reciprocal hK hε0 hε1 hδbound
  have hcrossInv :
      (∑ R, S_W R) / (∑ R, S_X R) =
        (2 * p / M2) * (1 + η) := by
    calc
      (∑ R, S_W R) / (∑ R, S_X R) =
          ((∑ R, S_X R) / (∑ R, S_W R))⁻¹ := by
            field_simp [ne_of_gt hWpos, ne_of_gt hXpos]
      _ = (M2 / (2 * p) * (1 + δ))⁻¹ := by rw [hδeq]
      _ = (M2 / (2 * p))⁻¹ * (1 + η) := hηeq
      _ = (2 * p / M2) * (1 + η) := by
        field_simp [ne_of_gt hM2, ne_of_gt hp]
  have hratio := mckayWormaldLemma35_vertexDegreeFiber_ratio_eq_crossResidualSums
    i v r hr hrd hnr hnprev
  dsimp only at hratio
  simp only [Nat.cast_sum] at hratio
  rw [← hWsum, ← hXsum] at hratio
  have hratio' :
      n_r / n_prev =
        ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
          ((∑ R, S_W R) / (∑ R, S_X R)) := by
    calc
      n_r / n_prev =
          (((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
            (∑ R, S_W R)) / (∑ R, S_X R) := hratio
      _ = ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
          ((∑ R, S_W R) / (∑ R, S_X R)) := by ring
  refine ⟨η, ?_, ?_⟩
  · calc
      n_r / n_prev =
          ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
            ((∑ R, S_W R) / (∑ R, S_X R)) := hratio'
      _ = ((i.2.1.1 - r + 1 : ℕ) : ℝ) / (r : ℝ) *
          (2 * p / M2) * (1 + η) := by
            rw [hcrossInv]
            ring
  · change |η| ≤ ε / (1 - ε)
    exact hηbound

/-- If `|η_j| ≤ ε < 1` for `j < r`, then `∏ (1 + η_j) = 1 + ζ` with
`|ζ| ≤ (1 + ε)^r - (1 - ε)^r`. -/
theorem mckayWormald_prod_relativeError_of_uniform_bound
    {η : ℕ → ℝ} {r : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hη : ∀ j ∈ Finset.range r, |η j| ≤ ε) :
    ∃ ζ : ℝ,
      (∏ j ∈ Finset.range r, (1 + η j)) = 1 + ζ ∧
        |ζ| ≤ (1 + ε) ^ r - (1 - ε) ^ r := by
  let P : ℝ := ∏ j ∈ Finset.range r, (1 + η j)
  have hPnonneg : 0 ≤ P := by
    dsimp [P]
    apply Finset.prod_nonneg
    intro j hj
    have h := (abs_le.mp (hη j hj)).1
    linarith
  have hPupper : P ≤ (1 + ε) ^ r := by
    dsimp [P]
    calc
      (∏ j ∈ Finset.range r, (1 + η j)) ≤
          ∏ j ∈ Finset.range r, (1 + ε) := by
            apply Finset.prod_le_prod₀
            · intro j hj
              have h := (abs_le.mp (hη j hj)).1
              linarith
            · intro j hj
              have h := (abs_le.mp (hη j hj)).2
              linarith
      _ = (1 + ε) ^ r := by
        rw [Finset.prod_const, Finset.card_range]
  have hPlower : (1 - ε) ^ r ≤ P := by
    dsimp [P]
    calc
      (1 - ε) ^ r = ∏ j ∈ Finset.range r, (1 - ε) := by
        rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range r, (1 + η j) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          positivity
        · intro j hj
          have h := (abs_le.mp (hη j hj)).1
          linarith
  have hupper1 : (1 : ℝ) ≤ (1 + ε) ^ r := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
      (by linarith : (1 : ℝ) ≤ 1 + ε) r
    simpa using h
  have hlower1 : (1 - ε) ^ r ≤ (1 : ℝ) := by
    have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - ε)
      (by linarith : (1 - ε : ℝ) ≤ 1) r
    simpa using h
  refine ⟨P - 1, ?_, ?_⟩
  · dsimp [P]
    ring
  · apply (abs_le).2
    constructor <;> linarith

/-- For positive `f`, `f r / f 0` is the product of the adjacent quotients `f (j + 1) / f j`. -/
theorem mckayWormald_div_prod_succ_div
    {f : ℕ → ℝ} (r : ℕ) (hf : ∀ j ≤ r, 0 < f j) :
    f r / f 0 = ∏ j ∈ Finset.range r, (f (j + 1) / f j) := by
  induction r with
  | zero =>
      field_simp [ne_of_gt (hf 0 (by omega))]
      simp
  | succ r ihr =>
      rw [Finset.prod_range_succ]
      calc
        f (r + 1) / f 0 = (f (r + 1) / f r) * (f r / f 0) := by
          field_simp [ne_of_gt (hf r (by omega)), ne_of_gt (hf 0 (by omega))]
        _ = (f (r + 1) / f r) *
            (∏ j ∈ Finset.range r, (f (j + 1) / f j)) := by
              rw [ihr (fun j hj => hf j (by omega))]
        _ = (∏ j ∈ Finset.range r, (f (j + 1) / f j)) *
            (f (r + 1) / f r) := by ring

/-- The product over `j < r` of the main factors `(D - j)/(j + 1) · 2 (d - 2j)(d - 2j - 1) / M₂` is
`Q_v(r) = 2^r D^(r) d^(2r) / (r! M₂^r)` (falling factorials). -/
theorem mckayWormald_selectedDegree_main_product
    (D d r : ℕ) (M2 : ℝ) :
    (∏ j ∈ Finset.range r,
      (((D - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
        (2 * (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2)) =
      (2 : ℝ) ^ r * ((D.descFactorial r : ℕ) : ℝ) *
          ((d.descFactorial (2 * r) : ℕ) : ℝ) /
        ((r.factorial : ℝ) * M2 ^ r) := by
  have hpair :
      (∏ j ∈ Finset.range r,
        (((d - 2 * j : ℕ) : ℝ) *
          (((d - 2 * j : ℕ) - 1 : ℕ) : ℝ))) =
        ((d.descFactorial (2 * r) : ℕ) : ℝ) := by
    induction r with
    | zero => simp
    | succ r ihr =>
        rw [Finset.prod_range_succ, ihr]
        have harg : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [harg, Nat.descFactorial_succ, Nat.descFactorial_succ]
        norm_num
        simp [Nat.sub_sub, Nat.add_comm]
        ring
  have hdenom :
      (∏ j ∈ Finset.range r, (((j + 1 : ℕ) : ℝ))) =
        (r.factorial : ℝ) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    rw [← Nat.cast_prod]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_div_distrib]
  rw [Nat.descFactorial_eq_prod_range, hdenom]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hpair,
    Finset.prod_const, Finset.card_range]
  rw [Nat.cast_prod]
  ring

/-- Lemma 3.5 for the selected vertex degree: for `4 ≤ d = o(√n)`, eventually
`n_r / n_0 = Q_v(r) (1 + ζ)` with `|ζ| ≤ (1 + ε')^r - (1 - ε')^r`, for every class with at most
`N₂` double links and no loops or triple links and every `r ≤ delta` such that the fibres of
degrees `0, …, r` are nonempty. -/
theorem mckayWormaldSelectors_eventually_vertexDegreeFiber_Q_relativeError
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in Filter.atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (i : mckayWormaldClassIndex n (d n)),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        ∀ (v : Fin n) (r : ℕ),
          r ≤ i.2.1.1 →
          (i.1.1 : ℕ) = 0 →
          (i.2.2.1 : ℕ) = 0 →
          (∀ j : ℕ, j ≤ r →
            0 < (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v j).card) →
          let n_r : ℝ :=
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v r).card
          let n_0 : ℝ :=
            (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v 0).card
          let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
          let Q : ℝ :=
            (2 : ℝ) ^ r * ((i.2.1.1.descFactorial r : ℕ) : ℝ) *
                (((d n).descFactorial (2 * r) : ℕ) : ℝ) /
              ((r.factorial : ℝ) * M2 ^ r)
          let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
          let A : ℝ := 1280 * S / (n : ℝ)
          let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
          let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
          let ε' : ℝ := ε / (1 - ε)
          let εprod : ℝ := (1 + ε') ^ r - (1 - ε') ^ r
          ∃ ζ : ℝ,
            n_r / n_0 = Q * (1 + ζ) ∧ |ζ| ≤ εprod := by
  have hratio :=
    mckayWormaldSelectors_eventually_vertexDegreeFiber_ratio_relativeError
      d hd hpar hdegree
  have hendpoint := mckayWormaldSelectors_error_endpoint_tendsto_zero d hd hdegree
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      (let S : ℕ := mckayWormaldN2 n (d n) + d n + 2
       let A : ℝ := 1280 * (S : ℝ) / (n : ℝ)
       let B : ℝ := 128 * ((d n : ℝ) + (S : ℝ)) / (n : ℝ)
       3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)) < (1 / 2 : ℝ) :=
    (tendsto_order.1 hendpoint).2 (1 / 2 : ℝ) (by norm_num)
  filter_upwards [hratio, hsmall, hd, eventually_gt_atTop (0 : ℕ)] with
    n hratio hsmall hdn hn
  intro i hi v r hrd hiell hit hpos
  dsimp only
  let F : ℕ → ℝ := fun j =>
    (mckayWormaldConfigurationClass_vertexDoubleDegreeFiber i v j).card
  let M2 : ℝ := (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1)
  let Q : ℝ :=
    (2 : ℝ) ^ r * ((i.2.1.1.descFactorial r : ℕ) : ℝ) *
        (((d n).descFactorial (2 * r) : ℕ) : ℝ) /
      ((r.factorial : ℝ) * M2 ^ r)
  let S : ℝ := ((mckayWormaldN2 n (d n) + d n + 2 : ℕ) : ℝ)
  let A : ℝ := 1280 * S / (n : ℝ)
  let B : ℝ := 128 * ((d n : ℝ) + S) / (n : ℝ)
  let ε : ℝ := 3 * A + (B + B ^ 2) + 3 * A * (B + B ^ 2)
  let ε' : ℝ := ε / (1 - ε)
  let εprod : ℝ := (1 + ε') ^ r - (1 - ε') ^ r
  have hεhalf : ε < (1 / 2 : ℝ) := by
    simpa [ε, A, B, S] using hsmall
  have hε0 : 0 ≤ ε := by
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    have hS0 : (0 : ℝ) ≤ S := by
      dsimp [S]
      exact_mod_cast (Nat.zero_le (mckayWormaldN2 n (d n) + d n + 2))
    have hdn0 : (0 : ℝ) ≤ d n := by
      exact_mod_cast (Nat.zero_le (d n))
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (mul_nonneg (by norm_num) hS0) hnreal.le
    have hB0 : 0 ≤ B := by
      dsimp [B]
      apply div_nonneg
      · exact mul_nonneg (by norm_num) (add_nonneg hdn0 hS0)
      · exact hnreal.le
    dsimp [ε]
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
      (mul_nonneg (mul_nonneg (by norm_num) hA0)
        (add_nonneg hB0 (sq_nonneg B)))
  have hε'0 : 0 ≤ ε' := by
    dsimp [ε']
    exact div_nonneg hε0 (by linarith)
  have hε'1 : ε' < 1 := by
    dsimp [ε']
    apply (div_lt_iff₀ (by linarith)).2
    nlinarith
  have hFpos : ∀ j ≤ r, 0 < F j := by
    intro j hj
    dsimp [F]
    exact_mod_cast hpos j hj
  have hstep (j : ℕ) (hj : j ∈ Finset.range r) :
      ∃ η : ℝ,
        F (j + 1) / F j =
          ((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) *
            (2 * (((d n - 2 * j : ℕ) : ℝ) *
              (((d n - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2) * (1 + η) ∧
          |η| ≤ ε' := by
    have hjlt : j < r := Finset.mem_range.mp hj
    have hjr : j + 1 ≤ r := by omega
    have hjD : j + 1 ≤ i.2.1.1 := le_trans hjr hrd
    have h := hratio i hi v (j + 1) (by omega) hjD hiell hit
      (hpos (j + 1) hjr) (hpos j (by omega))
    dsimp only at h
    obtain ⟨η, hηeq, hηbound⟩ := h
    refine ⟨η, ?_, ?_⟩
    · have hDsub : i.2.1.1 - (j + 1) + 1 = i.2.1.1 - j := by omega
      have hηeq' := hηeq
      simp only [Nat.add_sub_cancel] at hηeq'
      rw [hDsub] at hηeq'
      change F (j + 1) / F j =
        ((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) *
          (2 * (((d n - 2 * j : ℕ) : ℝ) *
            (((d n - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2) * (1 + η) at hηeq'
      exact hηeq'
    · exact hηbound
  let η : ℕ → ℝ := fun j =>
    if hj : j ∈ Finset.range r then Classical.choose (hstep j hj) else 0
  have hηeq (j : ℕ) (hj : j ∈ Finset.range r) :
      F (j + 1) / F j =
        ((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) *
          (2 * (((d n - 2 * j : ℕ) : ℝ) *
            (((d n - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2) *
            (1 + η j) := by
    dsimp [η]
    rw [dite_eq_left hj]
    exact (Classical.choose_spec (hstep j hj)).1
  have hηbound (j : ℕ) (hj : j ∈ Finset.range r) : |η j| ≤ ε' := by
    dsimp [η]
    rw [dite_eq_left hj]
    exact (Classical.choose_spec (hstep j hj)).2
  obtain ⟨ζ, hζeq, hζbound⟩ :=
    mckayWormald_prod_relativeError_of_uniform_bound hε'0 hε'1 hηbound
  have htel := mckayWormald_div_prod_succ_div r hFpos
  have hmain := mckayWormald_selectedDegree_main_product
    i.2.1.1 (d n) r M2
  have hprod :
      (∏ j ∈ Finset.range r, F (j + 1) / F j) =
        ∏ j ∈ Finset.range r,
          ((((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
            (2 * (((d n - 2 * j : ℕ) : ℝ) *
              (((d n - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2) *
            (1 + η j)) := by
    apply Finset.prod_congr rfl
    intro j hj
    exact hηeq j hj
  refine ⟨ζ, ?_, hζbound⟩
  change F r / F 0 = Q * (1 + ζ)
  calc
    F r / F 0 = ∏ j ∈ Finset.range r, F (j + 1) / F j := htel
    _ = ∏ j ∈ Finset.range r,
        ((((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
          (2 * (((d n - 2 * j : ℕ) : ℝ) *
            (((d n - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2) *
          (1 + η j)) := hprod
    _ = (∏ j ∈ Finset.range r,
          (((i.2.1.1 - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
            (2 * (((d n - 2 * j : ℕ) : ℝ) *
              (((d n - 2 * j : ℕ) - 1 : ℕ) : ℝ)) / M2)) *
          (∏ j ∈ Finset.range r, (1 + η j)) := by
            rw [Finset.prod_mul_distrib]
    _ = Q * (1 + ζ) := by
      rw [hmain, hζeq]

end
end
end Games.FeigeKilian
