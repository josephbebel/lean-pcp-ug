import Games.FeigeKilian.McKayWormald.GraphClass

/-!
# McKay--Wormald: finite non-loop edge iteration

This file iterates the normalized one-edge close-switching bound over an ordered list of
non-loop prescribed edges, giving the finite upper bound supplied by the one-edge incidence
argument, and the matching lower bound.  The hypotheses require every intermediate graph class
to be nonempty; the full Lemma 3.3 ratio also uses McKay's aggregate valid-completion
comparison.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The normalized upper factor contributed by adding the non-loop edge `e = {u, v}` to the
current graph `P l`: the product of residual degrees `(k u - deg u) (k v - deg v)` divided by
`(m_uv + 1) · 2 (M - |P l| - g (g + ℓ - 3))`, where `m_uv` is the current multiplicity of `uv`,
`|P l|` the current edge count, and `g`, `ℓ` the maximum degrees of `k` and of the support graph
`L`. -/
def mckayWormaldNonloopEdgeRatioFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldNonloopCellPair n) →
      MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldNonloopCellPair n))
    (e : mckayWormaldNonloopCellPair n) : ℝ :=
  (((k e.1.1 - mckayWormaldMultigraphDegree (P l) e.1.1) *
      (k e.1.2 - mckayWormaldMultigraphDegree (P l) e.1.2) : ℕ) : ℝ) /
    ((((P l).multiplicity e.1.1 e.1.2 + 1 : ℕ) : ℝ) *
      ((2 * (M - mckayWormaldMultigraphEdgeCount (P l) -
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3)) : ℕ) : ℝ))

/-- Product of the normalized upper factors along a list of edges, each factor evaluated at the
graph built from the edges preceding it (the profile is reindexed by the current prefix). -/
def mckayWormaldNonloopEdgeChainFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldNonloopCellPair n) →
      MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldNonloopCellPair n) → ℝ
  | [] => 1
  | e :: es =>
      mckayWormaldNonloopEdgeRatioFactor L k M P [] e *
        mckayWormaldNonloopEdgeChainFactor L k M (fun l => P (e :: l)) es

set_option maxHeartbeats 1000000 in
/-- Iterating the finite one-edge upper bound along a list of non-loop edges: if every
intermediate graph class is nonempty, the ratio `|G(L, P edges, k)| / |G(L, P [], k)|` is at most
the product `mckayWormaldNonloopEdgeChainFactor`.  The profile recurrence `hstep` is stated
directly, so the bound keeps the intermediate residual profiles. -/
theorem mckayWormaldGraphClass_add_nonloopEdgeChain_ratio_le
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ)
    (M : ℕ)
    (P : List (mckayWormaldNonloopCellPair n) →
      MckayWormaldMultigraph (Fin n))
    (edges : List (mckayWormaldNonloopCellPair n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hell : 3 ≤ mckayWormaldSupportDegreeMaximum L)
    (hstep : ∀ (l : List (mckayWormaldNonloopCellPair n))
      (e : mckayWormaldNonloopCellPair n),
      P (l ++ [e]) =
        mckayWormaldMultigraphAdd (P l)
          (closeSwitchingSingleEdge e.1.1 e.1.2))
    (hHsupport : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      mckayWormaldMultigraphSupportedBy (P l) L)
    (hKsupport : ∀ (l : List (mckayWormaldNonloopCellPair n))
      (e : mckayWormaldNonloopCellPair n),
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (P l)
          (closeSwitchingSingleEdge e.1.1 e.1.2)) L)
    (hbound : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      mckayWormaldMultigraphEdgeCount (P l) +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum L - 3) + 1 ≤ M)
    (hcard : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      0 < Fintype.card (mckayWormaldGraphClass L (P l) k)) :
    (Fintype.card (mckayWormaldGraphClass L (P edges) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) ≤
      mckayWormaldNonloopEdgeChainFactor L k M P edges := by
  induction edges generalizing P with
  | nil =>
      have hpos : (0 : ℝ) <
          (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact_mod_cast hcard []
      rw [mckayWormaldNonloopEdgeChainFactor,
        div_self (ne_of_gt hpos)]
  | cons e es ih =>
      let P' : List (mckayWormaldNonloopCellPair n) →
          MckayWormaldMultigraph (Fin n) := fun l => P (e :: l)
      have hstep0 : P [e] =
          mckayWormaldMultigraphAdd (P [])
            (closeSwitchingSingleEdge e.1.1 e.1.2) := by
        simpa using hstep [] e
      have hstep' : ∀ (l : List (mckayWormaldNonloopCellPair n))
          (e' : mckayWormaldNonloopCellPair n),
          P' (l ++ [e']) =
            mckayWormaldMultigraphAdd (P' l)
              (closeSwitchingSingleEdge e'.1.1 e'.1.2) := by
        intro l e'
        dsimp [P']
        simpa using hstep (e :: l) e'
      have hHsupport' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          mckayWormaldMultigraphSupportedBy (P' l) L := by
        intro l
        exact hHsupport (e :: l)
      have hKsupport' : ∀ (l : List (mckayWormaldNonloopCellPair n))
          (e' : mckayWormaldNonloopCellPair n),
          mckayWormaldMultigraphSupportedBy
            (mckayWormaldMultigraphAdd (P' l)
              (closeSwitchingSingleEdge e'.1.1 e'.1.2)) L := by
        intro l e'
        exact hKsupport (e :: l) e'
      have hbound' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          mckayWormaldMultigraphEdgeCount (P' l) +
              mckayWormaldDegreeMaximum k *
                (mckayWormaldDegreeMaximum k +
                  mckayWormaldSupportDegreeMaximum L - 3) + 1 ≤ M := by
        intro l
        exact hbound (e :: l)
      have hcard' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          0 < Fintype.card (mckayWormaldGraphClass L (P' l) k) := by
        intro l
        exact hcard (e :: l)
      have hfirst :=
        mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
          e.2 (hHsupport []) (hKsupport [] e) M hport hg hell
            (hbound []) (hcard [])
      have hfirst' :
          (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) ≤
            mckayWormaldNonloopEdgeRatioFactor L k M P [] e := by
        simpa [mckayWormaldNonloopEdgeRatioFactor, hstep0] using hfirst
      have hsecond :=
        ih (P := P') hstep' hHsupport' hKsupport' hbound' hcard'
      have hsecond_nonneg :
          0 ≤ (Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ) := by
        exact div_nonneg (by positivity) (by positivity)
      have hfactor_nonneg :
          0 ≤ mckayWormaldNonloopEdgeRatioFactor L k M P [] e := by
        unfold mckayWormaldNonloopEdgeRatioFactor
        exact div_nonneg (by positivity) (by positivity)
      have hmul :
          (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) *
              ((Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) ≤
            mckayWormaldNonloopEdgeRatioFactor L k M P [] e *
              mckayWormaldNonloopEdgeChainFactor L k M P' es :=
        mul_le_mul hfirst' hsecond hsecond_nonneg hfactor_nonneg
      have hcancel :
          (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) *
              ((Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) =
            (Fintype.card (mckayWormaldGraphClass L (P (e :: es)) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        have hApos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
          exact_mod_cast hcard []
        have hBpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) := by
          exact_mod_cast hcard [e]
        have hCpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) := by
          exact_mod_cast hcard (e :: es)
        dsimp [P']
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hCpos]
      have hresult :
          (Fintype.card (mckayWormaldGraphClass L (P (e :: es)) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) ≤
            mckayWormaldNonloopEdgeRatioFactor L k M P [] e *
              mckayWormaldNonloopEdgeChainFactor L k M P' es := by
        rw [← hcancel]
        exact hmul
      simpa [P', mckayWormaldNonloopEdgeChainFactor] using hresult

/-- The normalized lower factor for adding the non-loop edge `e = {u, v}` to `P l`: the residual
degree product `(k u - deg u) (k v - deg v)`, times the source-side correction
`1 - Δ / (2 (M - |P l| - Δ'))`, divided by `2 (m_uv + 1) (M - |P l| - 1)`. -/
def mckayWormaldNonloopEdgeLowerRatioFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldNonloopCellPair n) →
      MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldNonloopCellPair n))
    (e : mckayWormaldNonloopCellPair n) : ℝ :=
  (((k e.1.1 - mckayWormaldMultigraphDegree (P l) e.1.1) *
      (k e.1.2 - mckayWormaldMultigraphDegree (P l) e.1.2) : ℕ) : ℝ) *
    (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount (P l) -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) /
    ((2 * ((P l).multiplicity e.1.1 e.1.2 + 1) *
      (M - mckayWormaldMultigraphEdgeCount (P l) - 1) : ℕ) : ℝ)

/-- Product of the normalized lower factors along a list of edges, each evaluated at the graph
built from the edges preceding it. -/
def mckayWormaldNonloopEdgeLowerChainFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldNonloopCellPair n) →
      MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldNonloopCellPair n) → ℝ
  | [] => 1
  | e :: es =>
      mckayWormaldNonloopEdgeLowerRatioFactor L k M P [] e *
        mckayWormaldNonloopEdgeLowerChainFactor L k M (fun l => P (e :: l)) es

set_option maxHeartbeats 1000000 in
/-- Iterating the one-edge lower bound along a list of non-loop edges: under the correction
hypothesis `Δ ≤ 2 (M - |P l| - Δ')` at every prefix (which makes each lower factor nonnegative, so
the one-edge bounds can be multiplied), the product `mckayWormaldNonloopEdgeLowerChainFactor` is at
most the ratio `|G(L, P edges, k)| / |G(L, P [], k)|`. -/
theorem mckayWormaldGraphClass_add_nonloopEdgeChain_ratio_ge_lemma35
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ)
    (M : ℕ)
    (P : List (mckayWormaldNonloopCellPair n) →
      MckayWormaldMultigraph (Fin n))
    (edges : List (mckayWormaldNonloopCellPair n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hstep : ∀ (l : List (mckayWormaldNonloopCellPair n))
      (e : mckayWormaldNonloopCellPair n),
      P (l ++ [e]) =
        mckayWormaldMultigraphAdd (P l)
          (closeSwitchingSingleEdge e.1.1 e.1.2))
    (hHsupport : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      mckayWormaldMultigraphSupportedBy (P l) L)
    (hKsupport : ∀ (l : List (mckayWormaldNonloopCellPair n))
      (e : mckayWormaldNonloopCellPair n),
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (P l)
          (closeSwitchingSingleEdge e.1.1 e.1.2)) L)
    (hbound : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      mckayWormaldMultigraphEdgeCount (P l) +
          mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      mckayWormaldCloseSwitchingDelta L k ≤
        2 * (M - mckayWormaldMultigraphEdgeCount (P l) -
          mckayWormaldCloseSwitchingDeltaPrime L k))
    (hcard : ∀ (l : List (mckayWormaldNonloopCellPair n)),
      0 < Fintype.card (mckayWormaldGraphClass L (P l) k)) :
    mckayWormaldNonloopEdgeLowerChainFactor L k M P edges ≤
      (Fintype.card (mckayWormaldGraphClass L (P edges) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
  have hfactor_nonneg :
      ∀ (Q : List (mckayWormaldNonloopCellPair n) →
          MckayWormaldMultigraph (Fin n))
        (l : List (mckayWormaldNonloopCellPair n))
        (e : mckayWormaldNonloopCellPair n),
        (∀ l', mckayWormaldMultigraphEdgeCount (Q l') +
            mckayWormaldCloseSwitchingDeltaPrime L k < M) →
        (∀ l', mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l') -
            mckayWormaldCloseSwitchingDeltaPrime L k)) →
        0 ≤ mckayWormaldNonloopEdgeLowerRatioFactor L k M Q l e := by
    intro Q l e hboundQ hcorrectionQ
    unfold mckayWormaldNonloopEdgeLowerRatioFactor
    have hDeltaPrime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
      unfold mckayWormaldCloseSwitchingDeltaPrime
      omega
    have hbound_l := hboundQ l
    have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount (Q l) - 1 := by
      omega
    have hdenNat :
        0 < 2 * ((Q l).multiplicity e.1.1 e.1.2 + 1) *
          (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hremaining
    have hdenR :
        (0 : ℝ) <
          ((2 * ((Q l).multiplicity e.1.1 e.1.2 + 1) *
            (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hdenNat
    have hcorrectionNat :
        mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k) := hcorrectionQ l
    have hcorrectionR :
        (mckayWormaldCloseSwitchingDelta L k : ℝ) ≤
          2 * ((M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
      exact_mod_cast hcorrectionNat
    have hcorrectionDenNat :
        0 < 2 * (M - mckayWormaldMultigraphEdgeCount (Q l) -
          mckayWormaldCloseSwitchingDeltaPrime L k) := by
      have hbound_l := hboundQ l
      omega
    have hcorrectionDenR :
        (0 : ℝ) <
          2 * ((M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
      exact_mod_cast hcorrectionDenNat
    have hcorrectionR' :
          0 ≤ 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hcorrectionDenR).2
      simpa using hcorrectionR
    exact div_nonneg
      (mul_nonneg (by positivity) hcorrectionR')
      (le_of_lt hdenR)
  have hchain_nonneg :
      ∀ (Q : List (mckayWormaldNonloopCellPair n) →
          MckayWormaldMultigraph (Fin n))
        (es : List (mckayWormaldNonloopCellPair n)),
        (∀ l', mckayWormaldMultigraphEdgeCount (Q l') +
            mckayWormaldCloseSwitchingDeltaPrime L k < M) →
        (∀ l', mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l') -
            mckayWormaldCloseSwitchingDeltaPrime L k)) →
        0 ≤ mckayWormaldNonloopEdgeLowerChainFactor L k M Q es := by
    intro Q es
    induction es generalizing Q with
    | nil =>
        intro hboundQ hcorrectionQ
        simp [mckayWormaldNonloopEdgeLowerChainFactor]
    | cons e es ih =>
        intro hboundQ hcorrectionQ
        have hfirst := hfactor_nonneg Q [] e hboundQ hcorrectionQ
        have htail := ih (Q := fun l => Q (e :: l))
          (by intro l; exact hboundQ (e :: l))
          (by intro l; exact hcorrectionQ (e :: l))
        simp only [mckayWormaldNonloopEdgeLowerChainFactor]
        exact mul_nonneg hfirst htail
  induction edges generalizing P with
  | nil =>
      have hpos : (0 : ℝ) <
          (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact_mod_cast hcard []
      rw [mckayWormaldNonloopEdgeLowerChainFactor,
        div_self (ne_of_gt hpos)]
  | cons e es ih =>
      let P' : List (mckayWormaldNonloopCellPair n) →
          MckayWormaldMultigraph (Fin n) := fun l => P (e :: l)
      have hstep0 : P [e] =
          mckayWormaldMultigraphAdd (P [])
            (closeSwitchingSingleEdge e.1.1 e.1.2) := by
        simpa using hstep [] e
      have hstep' : ∀ (l : List (mckayWormaldNonloopCellPair n))
          (e' : mckayWormaldNonloopCellPair n),
          P' (l ++ [e']) =
            mckayWormaldMultigraphAdd (P' l)
              (closeSwitchingSingleEdge e'.1.1 e'.1.2) := by
        intro l e'
        dsimp [P']
        simpa using hstep (e :: l) e'
      have hHsupport' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          mckayWormaldMultigraphSupportedBy (P' l) L := by
        intro l
        exact hHsupport (e :: l)
      have hKsupport' : ∀ (l : List (mckayWormaldNonloopCellPair n))
          (e' : mckayWormaldNonloopCellPair n),
          mckayWormaldMultigraphSupportedBy
            (mckayWormaldMultigraphAdd (P' l)
              (closeSwitchingSingleEdge e'.1.1 e'.1.2)) L := by
        intro l e'
        exact hKsupport (e :: l) e'
      have hbound' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          mckayWormaldMultigraphEdgeCount (P' l) +
              mckayWormaldCloseSwitchingDeltaPrime L k < M := by
        intro l
        exact hbound (e :: l)
      have hcorrection' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          mckayWormaldCloseSwitchingDelta L k ≤
            2 * (M - mckayWormaldMultigraphEdgeCount (P' l) -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by
        intro l
        exact hcorrection (e :: l)
      have hcard' : ∀ (l : List (mckayWormaldNonloopCellPair n)),
          0 < Fintype.card (mckayWormaldGraphClass L (P' l) k) := by
        intro l
        exact hcard (e :: l)
      have hfirst :=
        mckayWormaldGraphClass_add_singleEdge_normalized_ratio_ge_lemma35
          (k := k) e.2 (hHsupport []) (hKsupport [] e) M hport hg
            (hbound []) (hcard [])
      have hfirst' :
          mckayWormaldNonloopEdgeLowerRatioFactor L k M P [] e ≤
            (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        simpa [mckayWormaldNonloopEdgeLowerRatioFactor, hstep0] using hfirst
      have hsecond :=
        ih (P := P') hstep' hHsupport' hKsupport' hbound' hcorrection' hcard'
      have hsecond_nonneg := hchain_nonneg P' es hbound' hcorrection'
      have hratio_nonneg :
          0 ≤ (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact div_nonneg (by positivity) (by positivity)
      have hmul :
          mckayWormaldNonloopEdgeLowerRatioFactor L k M P [] e *
              mckayWormaldNonloopEdgeLowerChainFactor L k M P' es ≤
            ((Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ)) *
              ((Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) :=
        mul_le_mul hfirst' hsecond hsecond_nonneg hratio_nonneg
      have hcancel :
          ((Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ)) *
              ((Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) =
            (Fintype.card (mckayWormaldGraphClass L (P (e :: es)) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        have hApos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
          exact_mod_cast hcard []
        have hBpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) := by
          exact_mod_cast hcard [e]
        have hCpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) := by
          exact_mod_cast hcard (e :: es)
        dsimp [P']
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hCpos]
      have hresult :
          mckayWormaldNonloopEdgeLowerRatioFactor L k M P [] e *
              mckayWormaldNonloopEdgeLowerChainFactor L k M P' es ≤
            (Fintype.card (mckayWormaldGraphClass L (P (e :: es)) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        rw [← hcancel]
        exact hmul
      simpa [P', mckayWormaldNonloopEdgeLowerChainFactor] using hresult

end
end
end Games.FeigeKilian
