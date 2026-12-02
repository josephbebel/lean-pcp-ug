import Games.FeigeKilian.McKayWormald.Iteration.LoopIncidence

/-!
# McKay--Wormald: finite loop-edge iteration

This file iterates the normalized one-loop switching bounds over a list of prescribed loops,
with the multigraph reached after each prefix given as a parameter. The correction term of
McKay's Theorem 3.6 is evaluated at every prefix. The main results are the iterated lower bound
`mckayWormaldGraphClass_add_loopEdgeChain_ratio_ge_lemma35` and the one-loop upper bound
`mckayWormaldGraphClass_add_singleLoop_normalized_ratio_le`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The lower-bound factor of one loop at `i` at the prefix `l`, with `H = P l`:
`choose (k i - h i) 2 · (1 - Δ / (2 (M - e(H) - Δ'))) / (2 (μ_H(ii) + 1) (M - e(H) - 1))`, where
`h` is the degree sequence of `H` (the quotient of Lemmas 3.5 and 3.4 of McKay's paper for
`i = j`). -/
def mckayWormaldLoopEdgeLowerRatioFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (Fin n) → MckayWormaldMultigraph (Fin n))
    (l : List (Fin n))
    (i : Fin n) : ℝ :=
  ((Nat.choose (k i - mckayWormaldMultigraphDegree (P l) i) 2 : ℕ) : ℝ) *
      (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount (P l) -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) /
    ((2 * ((P l).multiplicity i i + 1) *
      (M - mckayWormaldMultigraphEdgeCount (P l) - 1) : ℕ) : ℝ)

/-- The product of `mckayWormaldLoopEdgeLowerRatioFactor` along a list of loop vertices, each
factor evaluated at the multigraph reached after the preceding loops. -/
def mckayWormaldLoopEdgeLowerChainFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (Fin n) → MckayWormaldMultigraph (Fin n)) :
    List (Fin n) → ℝ
  | [] => 1
  | i :: is =>
      mckayWormaldLoopEdgeLowerRatioFactor L k M P [] i *
        mckayWormaldLoopEdgeLowerChainFactor L k M (fun l => P (i :: l)) is

set_option maxHeartbeats 1000000 in
/-- Iterated lower bound for loops: if `P` adds one loop per step along `vertices`, every
intermediate multigraph is supported by `L`, the residual edge count stays above `Δ'`, the
correction term is at most `1`, and every intermediate class is nonempty, then the product of
the loop lower-bound factors is at most `|C(L, P vertices)| / |C(L, P [])|`. -/
theorem mckayWormaldGraphClass_add_loopEdgeChain_ratio_ge_lemma35
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ)
    (M : ℕ)
    (P : List (Fin n) → MckayWormaldMultigraph (Fin n))
    (vertices : List (Fin n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hstep : ∀ (l : List (Fin n)) (i : Fin n),
      P (l ++ [i]) =
        mckayWormaldMultigraphAdd (P l)
          (closeSwitchingSingleEdge i i))
    (hHsupport : ∀ (l : List (Fin n)),
      mckayWormaldMultigraphSupportedBy (P l) L)
    (hKsupport : ∀ (l : List (Fin n)) (i : Fin n),
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (P l)
          (closeSwitchingSingleEdge i i)) L)
    (hbound : ∀ (l : List (Fin n)),
      mckayWormaldMultigraphEdgeCount (P l) +
          mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : ∀ (l : List (Fin n)),
      mckayWormaldCloseSwitchingDelta L k ≤
        2 * (M - mckayWormaldMultigraphEdgeCount (P l) -
          mckayWormaldCloseSwitchingDeltaPrime L k))
    (hcard : ∀ (l : List (Fin n)),
      0 < Fintype.card (mckayWormaldGraphClass L (P l) k)) :
    mckayWormaldLoopEdgeLowerChainFactor L k M P vertices ≤
      (Fintype.card (mckayWormaldGraphClass L (P vertices) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
  have hfactor_nonneg :
      ∀ (Q : List (Fin n) → MckayWormaldMultigraph (Fin n))
        (l : List (Fin n)) (i : Fin n),
        (∀ l', mckayWormaldMultigraphEdgeCount (Q l') +
            mckayWormaldCloseSwitchingDeltaPrime L k < M) →
        (∀ l', mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l') -
            mckayWormaldCloseSwitchingDeltaPrime L k)) →
        0 ≤ mckayWormaldLoopEdgeLowerRatioFactor L k M Q l i := by
    intro Q l i hboundQ hcorrectionQ
    unfold mckayWormaldLoopEdgeLowerRatioFactor
    have hDeltaPrime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
      unfold mckayWormaldCloseSwitchingDeltaPrime
      omega
    have hbound_l := hboundQ l
    have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount (Q l) - 1 := by
      omega
    have hdenNat :
        0 < 2 * ((Q l).multiplicity i i + 1) *
          (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hremaining
    have hdenR :
        (0 : ℝ) <
          ((2 * ((Q l).multiplicity i i + 1) *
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
      ∀ (Q : List (Fin n) → MckayWormaldMultigraph (Fin n))
        (is : List (Fin n)),
        (∀ l', mckayWormaldMultigraphEdgeCount (Q l') +
            mckayWormaldCloseSwitchingDeltaPrime L k < M) →
        (∀ l', mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l') -
            mckayWormaldCloseSwitchingDeltaPrime L k)) →
        0 ≤ mckayWormaldLoopEdgeLowerChainFactor L k M Q is := by
    intro Q is
    induction is generalizing Q with
    | nil =>
        intro hboundQ hcorrectionQ
        simp [mckayWormaldLoopEdgeLowerChainFactor]
    | cons i is ih =>
        intro hboundQ hcorrectionQ
        have hfirst := hfactor_nonneg Q [] i hboundQ hcorrectionQ
        have htail := ih (Q := fun l => Q (i :: l))
          (by intro l; exact hboundQ (i :: l))
          (by intro l; exact hcorrectionQ (i :: l))
        simp only [mckayWormaldLoopEdgeLowerChainFactor]
        exact mul_nonneg hfirst htail
  induction vertices generalizing P with
  | nil =>
      have hpos : (0 : ℝ) <
          (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact_mod_cast hcard []
      rw [mckayWormaldLoopEdgeLowerChainFactor,
        div_self (ne_of_gt hpos)]
  | cons i is ih =>
      let P' : List (Fin n) → MckayWormaldMultigraph (Fin n) := fun l => P (i :: l)
      have hstep0 : P [i] =
          mckayWormaldMultigraphAdd (P [])
            (closeSwitchingSingleEdge i i) := by
        simpa using hstep [] i
      have hstep' : ∀ (l : List (Fin n)) (i' : Fin n),
          P' (l ++ [i']) =
            mckayWormaldMultigraphAdd (P' l)
              (closeSwitchingSingleEdge i' i') := by
        intro l i'
        dsimp [P']
        simpa using hstep (i :: l) i'
      have hHsupport' : ∀ (l : List (Fin n)),
          mckayWormaldMultigraphSupportedBy (P' l) L := by
        intro l
        exact hHsupport (i :: l)
      have hKsupport' : ∀ (l : List (Fin n)) (i' : Fin n),
          mckayWormaldMultigraphSupportedBy
            (mckayWormaldMultigraphAdd (P' l)
              (closeSwitchingSingleEdge i' i')) L := by
        intro l i'
        exact hKsupport (i :: l) i'
      have hbound' : ∀ (l : List (Fin n)),
          mckayWormaldMultigraphEdgeCount (P' l) +
              mckayWormaldCloseSwitchingDeltaPrime L k < M := by
        intro l
        exact hbound (i :: l)
      have hcorrection' : ∀ (l : List (Fin n)),
          mckayWormaldCloseSwitchingDelta L k ≤
            2 * (M - mckayWormaldMultigraphEdgeCount (P' l) -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by
        intro l
        exact hcorrection (i :: l)
      have hcard' : ∀ (l : List (Fin n)),
          0 < Fintype.card (mckayWormaldGraphClass L (P' l) k) := by
        intro l
        exact hcard (i :: l)
      have hfirst :=
        mckayWormaldGraphClass_add_singleLoop_normalized_ratio_ge_lemma35
          (k := k) (i := i) (hHsupport []) (hKsupport [] i) M hport hg
            (hbound []) (hcard [])
      have hfirst' :
          mckayWormaldLoopEdgeLowerRatioFactor L k M P [] i ≤
            (Fintype.card (mckayWormaldGraphClass L (P [i]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        simpa [mckayWormaldLoopEdgeLowerRatioFactor, hstep0] using hfirst
      have hsecond :=
        ih (P := P') hstep' hHsupport' hKsupport' hbound' hcorrection' hcard'
      have hsecond_nonneg := hchain_nonneg P' is hbound' hcorrection'
      have hratio_nonneg :
          0 ≤ (Fintype.card (mckayWormaldGraphClass L (P [i]) k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact div_nonneg (by positivity) (by positivity)
      have hmul :
          mckayWormaldLoopEdgeLowerRatioFactor L k M P [] i *
              mckayWormaldLoopEdgeLowerChainFactor L k M P' is ≤
            ((Fintype.card (mckayWormaldGraphClass L (P [i]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ)) *
              ((Fintype.card (mckayWormaldGraphClass L (P' is) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) :=
        mul_le_mul hfirst' hsecond hsecond_nonneg hratio_nonneg
      have hcancel :
          ((Fintype.card (mckayWormaldGraphClass L (P [i]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ)) *
              ((Fintype.card (mckayWormaldGraphClass L (P' is) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) =
            (Fintype.card (mckayWormaldGraphClass L (P (i :: is)) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        have hApos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
          exact_mod_cast hcard []
        have hBpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P [i]) k) : ℝ) := by
          exact_mod_cast hcard [i]
        have hCpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P' is) k) : ℝ) := by
          exact_mod_cast hcard (i :: is)
        dsimp [P']
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hCpos]
      have hresult :
          mckayWormaldLoopEdgeLowerRatioFactor L k M P [] i *
              mckayWormaldLoopEdgeLowerChainFactor L k M P' is ≤
            (Fintype.card (mckayWormaldGraphClass L (P (i :: is)) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        rw [← hcancel]
        exact hmul
      simpa [P', mckayWormaldLoopEdgeLowerChainFactor] using hresult

/-- The collision scale `1 + g_max + g_max² + g_max · l_max` subtracted from the residual edge
count in the target-side loop switching count. -/
def mckayWormaldLoopUpperCollisionScale {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ) : ℕ :=
  1 + mckayWormaldDegreeMaximum k +
    (mckayWormaldDegreeMaximum k) ^ 2 +
    mckayWormaldDegreeMaximum k * mckayWormaldSupportDegreeMaximum L

/-- The upper-bound factor of one loop at `i` on top of `H`:
`(k i - h i) (k i - h i - 1) / ((μ_H(ii) + 1) · 4 (M - e(H) - c))`, where `c` is
`mckayWormaldLoopUpperCollisionScale L k`. -/
def mckayWormaldLoopEdgeUpperRatioFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (H : MckayWormaldMultigraph (Fin n)) (i : Fin n) : ℝ :=
  (((k i - mckayWormaldMultigraphDegree H i) *
      (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
    (((H.multiplicity i i + 1 : ℕ) : ℝ) *
      ((4 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldLoopUpperCollisionScale L k) : ℕ) : ℝ))

/-- One-loop upper bound: when the residual edge count exceeds the collision scale,
`|C(L, H + ii)| / |C(L, H)|` is at most `mckayWormaldLoopEdgeUpperRatioFactor L k M H i`. -/
theorem mckayWormaldGraphClass_add_singleLoop_normalized_ratio_le
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ} {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hbound : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldLoopUpperCollisionScale L k < M)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
      mckayWormaldLoopEdgeUpperRatioFactor L k M H i := by
  have hrange :
      mckayWormaldMultigraphEdgeCount H +
        (1 + mckayWormaldDegreeMaximum k +
          (mckayWormaldDegreeMaximum k) ^ 2 +
          mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L) ≤ M := by
    simpa [mckayWormaldLoopUpperCollisionScale] using Nat.le_of_lt hbound
  have hsafe :=
    mckayWormaldLoopCloseSwitchingSafeChoiceCount_eq_of_range
      L H k i M hport hrange
  have hden :
      0 < mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i := by
    rw [hsafe]
    unfold mckayWormaldLoopUpperCollisionScale at hbound
    omega
  have hratio :=
    mckayWormaldGraphClass_add_singleLoop_ratio_le
      hHsupport hKsupport hden hcard
  rw [hsafe] at hratio
  simpa [mckayWormaldLoopEdgeUpperRatioFactor,
    mckayWormaldLoopUpperCollisionScale] using hratio

end
end
end Games.FeigeKilian
