import Games.FeigeKilian.McKayWormald.Iteration.Nonloop
import Games.FeigeKilian.McKayWormald.Iteration.Loop

/-!
# McKay--Wormald: mixed finite edge iteration

This file iterates the one-edge switching bounds along an ordered list of prescribed edge
occurrences, each of which is a loop or a non-loop cell, combining the loop bounds of
`Iteration.Loop` with the non-loop bounds of `Iteration.Nonloop`. The multigraph `P l` reached
after a prefix `l` is a parameter, and each factor is evaluated at that prefix, so the correction
term `1 - Δ / (2 (e(G) - e(H) - Δ'))` of McKay's Theorem 3.6 is kept at the exact residual edge
count.

## Main results

* `mckayWormaldGraphClass_add_mixedEdgeChain_ratio_ge_lemma35`: the lower bound on
  `|C(L, P edges)| / |C(L, P [])|` obtained by iterating Lemmas 3.4 and 3.5 (a finite,
  prefix-indexed form of Theorem 3.6).
* `mckayWormaldGraphClass_add_mixedEdgeChain_ratio_le`: the complementary upper bound (a finite
  form of Theorem 3.3; loops use the collision scale `mckayWormaldLoopUpperCollisionScale`).

## References

* B. D. McKay, *Asymptotics for symmetric 0-1 matrices with prescribed row sums*.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- One prescribed edge occurrence on `Fin n`: a loop vertex, or a non-loop cell pair. -/
def mckayWormaldPrescribedEdge (n : ℕ) :=
  Sum (Fin n) (mckayWormaldNonloopCellPair n)

/-- The one-edge multigraph of a prescribed occurrence: a single loop or a single edge `uv`. -/
def mckayWormaldPrescribedEdgeMultigraph {n : ℕ}
    (e : mckayWormaldPrescribedEdge n) : MckayWormaldMultigraph (Fin n) :=
  match e with
  | Sum.inl i => closeSwitchingSingleEdge i i
  | Sum.inr e => closeSwitchingSingleEdge e.1.1 e.1.2

/-- The lower-bound factor of one occurrence `e` at the prefix `l`, with `H = P l`: for a loop at
`i` it is `choose (k i - h i) 2 · (1 - E) / (2 (μ_H(ii) + 1) (M - e(H) - 1))`, and for a non-loop
cell `uv` it is `(k u - h u) (k v - h v) (1 - E) / (2 (μ_H(uv) + 1) (M - e(H) - 1))`, where `h` is
the degree sequence of `H` and `E = Δ / (2 (M - e(H) - Δ'))`. This is the quotient of the bounds
of Lemmas 3.5 and 3.4 of McKay's paper. -/
def mckayWormaldMixedEdgeLowerRatioFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldPrescribedEdge n) →
      MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n))
    (e : mckayWormaldPrescribedEdge n) : ℝ :=
  match e with
  | Sum.inl i =>
      ((Nat.choose (k i - mckayWormaldMultigraphDegree (P l) i) 2 : ℕ) : ℝ) *
          (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount (P l) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) /
        ((2 * ((P l).multiplicity i i + 1) *
          (M - mckayWormaldMultigraphEdgeCount (P l) - 1) : ℕ) : ℝ)
  | Sum.inr e =>
      (((k e.1.1 - mckayWormaldMultigraphDegree (P l) e.1.1) *
          (k e.1.2 - mckayWormaldMultigraphDegree (P l) e.1.2) : ℕ) : ℝ) *
          (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount (P l) -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) /
        ((2 * ((P l).multiplicity e.1.1 e.1.2 + 1) *
          (M - mckayWormaldMultigraphEdgeCount (P l) - 1) : ℕ) : ℝ)

/-- The product of `mckayWormaldMixedEdgeLowerRatioFactor` along a list of occurrences, each
factor evaluated at the multigraph reached after the preceding occurrences. -/
def mckayWormaldMixedEdgeLowerChainFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldPrescribedEdge n) →
      MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldPrescribedEdge n) → ℝ
  | [] => 1
  | e :: es =>
      mckayWormaldMixedEdgeLowerRatioFactor L k M P [] e *
        mckayWormaldMixedEdgeLowerChainFactor L k M (fun l => P (e :: l)) es

set_option maxHeartbeats 1200000 in
/-- Iterated lower bound (finite form of Theorem 3.6 of McKay's paper): if `P` adds one prescribed
occurrence per step along `edges`, every intermediate multigraph is supported by `L`, the
residual edge count stays above `Δ'`, the correction term `E` is at most `1`, and every
intermediate class is nonempty, then the product of the lower-bound factors is at most
`|C(L, P edges)| / |C(L, P [])|`. -/
theorem mckayWormaldGraphClass_add_mixedEdgeChain_ratio_ge_lemma35
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ)
    (M : ℕ)
    (P : List (mckayWormaldPrescribedEdge n) →
      MckayWormaldMultigraph (Fin n))
    (edges : List (mckayWormaldPrescribedEdge n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hstep : ∀ (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n), l ++ [e] <+: edges →
      P (l ++ [e]) =
        mckayWormaldMultigraphAdd (P l)
          (mckayWormaldPrescribedEdgeMultigraph e))
    (hHsupport : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: edges →
      mckayWormaldMultigraphSupportedBy (P l) L)
    (hKsupport : ∀ (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n), l ++ [e] <+: edges →
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (P l)
          (mckayWormaldPrescribedEdgeMultigraph e)) L)
    (hbound : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: edges →
      mckayWormaldMultigraphEdgeCount (P l) +
          mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcorrection : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: edges →
      mckayWormaldCloseSwitchingDelta L k ≤
        2 * (M - mckayWormaldMultigraphEdgeCount (P l) -
          mckayWormaldCloseSwitchingDeltaPrime L k))
    (hcard : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: edges →
      0 < Fintype.card (mckayWormaldGraphClass L (P l) k)) :
    mckayWormaldMixedEdgeLowerChainFactor L k M P edges ≤
      (Fintype.card (mckayWormaldGraphClass L (P edges) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
  have hfactor_nonneg :
      ∀ (Q : List (mckayWormaldPrescribedEdge n) →
          MckayWormaldMultigraph (Fin n))
        (l : List (mckayWormaldPrescribedEdge n))
        (e : mckayWormaldPrescribedEdge n),
        (mckayWormaldMultigraphEdgeCount (Q l) +
            mckayWormaldCloseSwitchingDeltaPrime L k < M) →
        (mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k)) →
        0 ≤ mckayWormaldMixedEdgeLowerRatioFactor L k M Q l e := by
    intro Q l e hboundQ hcorrectionQ
    have hDeltaPrime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
      unfold mckayWormaldCloseSwitchingDeltaPrime
      omega
    have hbound_l := hboundQ
    have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount (Q l) - 1 := by
      omega
    have hdenNat : ∀ i : Fin n,
        0 < 2 * ((Q l).multiplicity i i + 1) *
          (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) := by
      intro i
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hremaining
    have hcorrectionNat := hcorrectionQ
    have hcorrectionDenNat :
        0 < 2 * (M - mckayWormaldMultigraphEdgeCount (Q l) -
          mckayWormaldCloseSwitchingDeltaPrime L k) := by
      omega
    have hcorrectionDenR :
        (0 : ℝ) <
          2 * ((M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
      exact_mod_cast hcorrectionDenNat
    have hcorrectionR :
        (mckayWormaldCloseSwitchingDelta L k : ℝ) ≤
          2 * ((M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ) := by
      exact_mod_cast hcorrectionNat
    have hcorrectionR' :
        0 ≤ 1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount (Q l) -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hcorrectionDenR).2
      simpa using hcorrectionR
    cases e with
    | inl i =>
        unfold mckayWormaldMixedEdgeLowerRatioFactor
        have hdenR :
            (0 : ℝ) <
              ((2 * ((Q l).multiplicity i i + 1) *
                (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) : ℕ) : ℝ) := by
          exact_mod_cast hdenNat i
        exact div_nonneg
          (mul_nonneg (by positivity) hcorrectionR')
          (le_of_lt hdenR)
    | inr e =>
        unfold mckayWormaldMixedEdgeLowerRatioFactor
        have hdenNat' :
            0 < 2 * ((Q l).multiplicity e.1.1 e.1.2 + 1) *
              (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) := by
          exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hremaining
        have hdenR :
            (0 : ℝ) <
              ((2 * ((Q l).multiplicity e.1.1 e.1.2 + 1) *
                (M - mckayWormaldMultigraphEdgeCount (Q l) - 1) : ℕ) : ℝ) := by
          exact_mod_cast hdenNat'
        exact div_nonneg
          (mul_nonneg (by positivity) hcorrectionR')
          (le_of_lt hdenR)
  have hchain_nonneg :
      ∀ (Q : List (mckayWormaldPrescribedEdge n) →
          MckayWormaldMultigraph (Fin n))
        (es : List (mckayWormaldPrescribedEdge n)),
        (∀ l', l' <+: es → mckayWormaldMultigraphEdgeCount (Q l') +
            mckayWormaldCloseSwitchingDeltaPrime L k < M) →
        (∀ l', l' <+: es → mckayWormaldCloseSwitchingDelta L k ≤
          2 * (M - mckayWormaldMultigraphEdgeCount (Q l') -
            mckayWormaldCloseSwitchingDeltaPrime L k)) →
        0 ≤ mckayWormaldMixedEdgeLowerChainFactor L k M Q es := by
    intro Q es
    induction es generalizing Q with
    | nil =>
        intro hboundQ hcorrectionQ
        simp [mckayWormaldMixedEdgeLowerChainFactor]
    | cons e es ih =>
        intro hboundQ hcorrectionQ
        have hempty : ([] : List (mckayWormaldPrescribedEdge n)) <+: e :: es := by
          simp
        have hfirst := hfactor_nonneg Q [] e
          (hboundQ [] hempty) (hcorrectionQ [] hempty)
        have htail := ih (Q := fun l => Q (e :: l))
          (by
            intro l hl
            rcases hl with ⟨t, ht⟩
            apply hboundQ (e :: l)
            exact ⟨t, by simpa using congrArg (List.cons e) ht⟩)
          (by
            intro l hl
            rcases hl with ⟨t, ht⟩
            apply hcorrectionQ (e :: l)
            exact ⟨t, by simpa using congrArg (List.cons e) ht⟩)
        simp only [mckayWormaldMixedEdgeLowerChainFactor]
        exact mul_nonneg hfirst htail
  induction edges generalizing P with
  | nil =>
      have hpos : (0 : ℝ) <
          (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact_mod_cast hcard [] (by simp)
      rw [mckayWormaldMixedEdgeLowerChainFactor,
        div_self (ne_of_gt hpos)]
  | cons e es ih =>
      let P' : List (mckayWormaldPrescribedEdge n) →
          MckayWormaldMultigraph (Fin n) := fun l => P (e :: l)
      have hempty : ([] : List (mckayWormaldPrescribedEdge n)) <+: e :: es := by
        simp
      have hsingle : [e] <+: e :: es := by
        simp
      have hstep0 : P [e] =
          mckayWormaldMultigraphAdd (P [])
            (mckayWormaldPrescribedEdgeMultigraph e) := by
        simpa using hstep [] e hsingle
      have hstep' : ∀ (l : List (mckayWormaldPrescribedEdge n))
          (e' : mckayWormaldPrescribedEdge n), l ++ [e'] <+: es →
          P' (l ++ [e']) =
            mckayWormaldMultigraphAdd (P' l)
              (mckayWormaldPrescribedEdgeMultigraph e') := by
        intro l e' hl
        dsimp [P']
        apply hstep (e :: l) e'
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa [List.append_assoc] using congrArg (List.cons e) ht⟩
      have hHsupport' : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: es →
          mckayWormaldMultigraphSupportedBy (P' l) L := by
        intro l hl
        apply hHsupport (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hKsupport' : ∀ (l : List (mckayWormaldPrescribedEdge n))
          (e' : mckayWormaldPrescribedEdge n), l ++ [e'] <+: es →
          mckayWormaldMultigraphSupportedBy
            (mckayWormaldMultigraphAdd (P' l)
              (mckayWormaldPrescribedEdgeMultigraph e')) L := by
        intro l e' hl
        apply hKsupport (e :: l) e'
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa [List.append_assoc] using congrArg (List.cons e) ht⟩
      have hbound' : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: es →
          mckayWormaldMultigraphEdgeCount (P' l) +
              mckayWormaldCloseSwitchingDeltaPrime L k < M := by
        intro l hl
        apply hbound (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hcorrection' : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: es →
          mckayWormaldCloseSwitchingDelta L k ≤
            2 * (M - mckayWormaldMultigraphEdgeCount (P' l) -
              mckayWormaldCloseSwitchingDeltaPrime L k) := by
        intro l hl
        apply hcorrection (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hcard' : ∀ (l : List (mckayWormaldPrescribedEdge n)), l <+: es →
          0 < Fintype.card (mckayWormaldGraphClass L (P' l) k) := by
        intro l hl
        apply hcard (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hfirst' :
          mckayWormaldMixedEdgeLowerRatioFactor L k M P [] e ≤
            (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        cases e with
        | inl i =>
            have hfirst :=
              mckayWormaldGraphClass_add_singleLoop_normalized_ratio_ge_lemma35
                (k := k) (i := i) (hHsupport [] hempty)
                  (hKsupport [] (Sum.inl i) hsingle) M hport hg
                  (hbound [] hempty) (hcard [] hempty)
            simpa [mckayWormaldMixedEdgeLowerRatioFactor,
              mckayWormaldPrescribedEdgeMultigraph, hstep0] using hfirst
        | inr e =>
            have hfirst :=
              mckayWormaldGraphClass_add_singleEdge_normalized_ratio_ge_lemma35
                (k := k) e.2 (hHsupport [] hempty)
                  (hKsupport [] (Sum.inr e) hsingle) M hport hg
                  (hbound [] hempty) (hcard [] hempty)
            simpa [mckayWormaldMixedEdgeLowerRatioFactor,
              mckayWormaldPrescribedEdgeMultigraph, hstep0] using hfirst
      have hsecond :=
        ih (P := P') hstep' hHsupport' hKsupport' hbound' hcorrection' hcard'
      have hsecond_nonneg := hchain_nonneg P' es hbound' hcorrection'
      have hratio_nonneg :
          0 ≤ (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact div_nonneg (by positivity) (by positivity)
      have hmul :
          mckayWormaldMixedEdgeLowerRatioFactor L k M P [] e *
              mckayWormaldMixedEdgeLowerChainFactor L k M P' es ≤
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
          exact_mod_cast hcard [] hempty
        have hBpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) := by
          exact_mod_cast hcard [e] hsingle
        have hCpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) := by
          exact_mod_cast hcard (e :: es) (by simp)
        dsimp [P']
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hCpos]
      have hresult :
          mckayWormaldMixedEdgeLowerRatioFactor L k M P [] e *
              mckayWormaldMixedEdgeLowerChainFactor L k M P' es ≤
            (Fintype.card (mckayWormaldGraphClass L (P (e :: es)) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        rw [← hcancel]
        exact hmul
      simpa [P', mckayWormaldMixedEdgeLowerChainFactor] using hresult

/-- The upper-bound factor of one occurrence at the prefix `l`, from the target-side switching
count (finite Theorem 3.3): `mckayWormaldLoopEdgeUpperRatioFactor` for a loop, and
`(k u - h u) (k v - h v) / ((μ_H(uv) + 1) · 2 (M - e(H) - Δ))` for a non-loop cell, with
`H = P l`. -/
def mckayWormaldMixedEdgeUpperRatioFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldPrescribedEdge n) →
      MckayWormaldMultigraph (Fin n))
    (l : List (mckayWormaldPrescribedEdge n))
    (e : mckayWormaldPrescribedEdge n) : ℝ :=
  match e with
  | Sum.inl i =>
      mckayWormaldLoopEdgeUpperRatioFactor L k M (P l) i
  | Sum.inr e =>
      (((k e.1.1 - mckayWormaldMultigraphDegree (P l) e.1.1) *
          (k e.1.2 - mckayWormaldMultigraphDegree (P l) e.1.2) : ℕ) : ℝ) /
        ((((P l).multiplicity e.1.1 e.1.2 + 1 : ℕ) : ℝ) *
          ((2 * (M - mckayWormaldMultigraphEdgeCount (P l) -
            mckayWormaldCloseSwitchingDelta L k) : ℕ) : ℝ))

/-- The product of `mckayWormaldMixedEdgeUpperRatioFactor` along a list of occurrences, each
factor evaluated at the multigraph reached after the preceding occurrences. -/
def mckayWormaldMixedEdgeUpperChainFactor {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldPrescribedEdge n) →
      MckayWormaldMultigraph (Fin n)) :
    List (mckayWormaldPrescribedEdge n) → ℝ
  | [] => 1
  | e :: es =>
      mckayWormaldMixedEdgeUpperRatioFactor L k M P [] e *
        mckayWormaldMixedEdgeUpperChainFactor L k M (fun l => P (e :: l)) es

theorem mckayWormaldSupportDegreeMaximum_three_le_of_adj
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n)) {u v : Fin n}
    (huv : u ≠ v) (hL : L.Adj u v) :
    3 ≤ mckayWormaldSupportDegreeMaximum L := by
  have hc : 2 ≤ Fintype.card {w : Fin n // L.Adj u w} := by
    by_contra hn
    have hle : Fintype.card {w : Fin n // L.Adj u w} ≤ 1 := by omega
    have heq := Fintype.card_le_one_iff.mp hle
      (⟨u, L.loop u⟩ : {w : Fin n // L.Adj u w}) ⟨v, hL⟩
    exact huv (congrArg Subtype.val heq)
  have hm := mckayWormaldSupportDegree_le_maximum L u
  unfold mckayWormaldSupportDegree at hm
  omega

set_option maxHeartbeats 1200000 in
/-- Iterated upper bound (finite form of Theorem 3.3 of McKay's paper): under the step, support,
residual-capacity and nonemptiness hypotheses along every prefix of `edges`,
`|C(L, P edges)| / |C(L, P [])|` is at most the product of the upper-bound factors. -/
theorem mckayWormaldGraphClass_add_mixedEdgeChain_ratio_le
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (k : Fin n → ℕ) (M : ℕ)
    (P : List (mckayWormaldPrescribedEdge n) →
      MckayWormaldMultigraph (Fin n))
    (edges : List (mckayWormaldPrescribedEdge n))
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hstep : ∀ (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n), l ++ [e] <+: edges →
      P (l ++ [e]) =
        mckayWormaldMultigraphAdd (P l)
          (mckayWormaldPrescribedEdgeMultigraph e))
    (hHsupport : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: edges →
      mckayWormaldMultigraphSupportedBy (P l) L)
    (hKsupport : ∀ (l : List (mckayWormaldPrescribedEdge n))
      (e : mckayWormaldPrescribedEdge n), l ++ [e] <+: edges →
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd (P l)
          (mckayWormaldPrescribedEdgeMultigraph e)) L)
    (hloopBound : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: edges →
      mckayWormaldMultigraphEdgeCount (P l) +
        mckayWormaldLoopUpperCollisionScale L k < M)
    (hnonloopBound : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: edges →
      mckayWormaldMultigraphEdgeCount (P l) +
        mckayWormaldCloseSwitchingDelta L k + 1 ≤ M)
    (hcard : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: edges →
      0 < Fintype.card (mckayWormaldGraphClass L (P l) k)) :
    (Fintype.card (mckayWormaldGraphClass L (P edges) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) ≤
      mckayWormaldMixedEdgeUpperChainFactor L k M P edges := by
  induction edges generalizing P with
  | nil =>
      have hpos : (0 : ℝ) <
          (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) := by
        exact_mod_cast hcard [] (by simp)
      rw [mckayWormaldMixedEdgeUpperChainFactor,
        div_self (ne_of_gt hpos)]
  | cons e es ih =>
      let P' : List (mckayWormaldPrescribedEdge n) →
          MckayWormaldMultigraph (Fin n) := fun l => P (e :: l)
      have hempty : ([] : List (mckayWormaldPrescribedEdge n)) <+: e :: es := by
        simp
      have hsingle : [e] <+: e :: es := by
        simp
      have hstep0 : P [e] =
          mckayWormaldMultigraphAdd (P [])
            (mckayWormaldPrescribedEdgeMultigraph e) := by
        simpa using hstep [] e hsingle
      have hstep' : ∀ (l : List (mckayWormaldPrescribedEdge n))
          (e' : mckayWormaldPrescribedEdge n), l ++ [e'] <+: es →
          P' (l ++ [e']) =
            mckayWormaldMultigraphAdd (P' l)
              (mckayWormaldPrescribedEdgeMultigraph e') := by
        intro l e' hl
        dsimp [P']
        apply hstep (e :: l) e'
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa [List.append_assoc] using congrArg (List.cons e) ht⟩
      have hHsupport' : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
          mckayWormaldMultigraphSupportedBy (P' l) L := by
        intro l hl
        apply hHsupport (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hKsupport' : ∀ (l : List (mckayWormaldPrescribedEdge n))
          (e' : mckayWormaldPrescribedEdge n), l ++ [e'] <+: es →
          mckayWormaldMultigraphSupportedBy
            (mckayWormaldMultigraphAdd (P' l)
              (mckayWormaldPrescribedEdgeMultigraph e')) L := by
        intro l e' hl
        apply hKsupport (e :: l) e'
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa [List.append_assoc] using congrArg (List.cons e) ht⟩
      have hloopBound' : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
          mckayWormaldMultigraphEdgeCount (P' l) +
            mckayWormaldLoopUpperCollisionScale L k < M := by
        intro l hl
        apply hloopBound (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hnonloopBound' : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
          mckayWormaldMultigraphEdgeCount (P' l) +
            mckayWormaldCloseSwitchingDelta L k + 1 ≤ M := by
        intro l hl
        apply hnonloopBound (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hcard' : ∀ l : List (mckayWormaldPrescribedEdge n), l <+: es →
          0 < Fintype.card (mckayWormaldGraphClass L (P' l) k) := by
        intro l hl
        apply hcard (e :: l)
        rcases hl with ⟨t, ht⟩
        exact ⟨t, by simpa using congrArg (List.cons e) ht⟩
      have hfirst' :
          (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) ≤
            mckayWormaldMixedEdgeUpperRatioFactor L k M P [] e := by
        rcases e with i | e
        · have hfirst :=
            mckayWormaldGraphClass_add_singleLoop_normalized_ratio_le
              (hHsupport [] hempty) (hKsupport [] (Sum.inl i) hsingle) M hport
                (hloopBound [] hempty) (hcard [] hempty)
          simpa [mckayWormaldMixedEdgeUpperRatioFactor,
            mckayWormaldPrescribedEdgeMultigraph, hstep0] using hfirst
        · have hL : L.Adj e.1.1 e.1.2 := by
            apply hKsupport [] (Sum.inr e) hsingle
            simp [mckayWormaldPrescribedEdgeMultigraph,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt e.2]
          have hell := mckayWormaldSupportDegreeMaximum_three_le_of_adj L (ne_of_lt e.2) hL
          have hfirst :=
            mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
              e.2 (hHsupport [] hempty) (hKsupport [] (Sum.inr e) hsingle) M hport hg hell
                (hnonloopBound [] hempty) (hcard [] hempty)
          simpa [mckayWormaldMixedEdgeUpperRatioFactor,
            mckayWormaldPrescribedEdgeMultigraph,
            mckayWormaldCloseSwitchingDelta, hstep0] using hfirst
      have hsecond :=
        ih (P := P') hstep' hHsupport' hKsupport'
          hloopBound' hnonloopBound' hcard'
      have hsecond_nonneg :
          0 ≤ (Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ) := by
        exact div_nonneg (by positivity) (by positivity)
      have hfactor_nonneg :
          0 ≤ mckayWormaldMixedEdgeUpperRatioFactor L k M P [] e := by
        rcases e with i | e
        · unfold mckayWormaldMixedEdgeUpperRatioFactor
          exact div_nonneg (by positivity) (by positivity)
        · unfold mckayWormaldMixedEdgeUpperRatioFactor
          exact div_nonneg (by positivity) (by positivity)
      have hmul :
          (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) *
              ((Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P' []) k) : ℝ)) ≤
            mckayWormaldMixedEdgeUpperRatioFactor L k M P [] e *
              mckayWormaldMixedEdgeUpperChainFactor L k M P' es :=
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
          exact_mod_cast hcard [] hempty
        have hBpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P [e]) k) : ℝ) := by
          exact_mod_cast hcard [e] hsingle
        have hCpos : (0 : ℝ) <
            (Fintype.card (mckayWormaldGraphClass L (P' es) k) : ℝ) := by
          exact_mod_cast hcard (e :: es) (by simp)
        dsimp [P']
        field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hCpos]
      have hresult :
          (Fintype.card (mckayWormaldGraphClass L (P (e :: es)) k) : ℝ) /
                (Fintype.card (mckayWormaldGraphClass L (P []) k) : ℝ) ≤
            mckayWormaldMixedEdgeUpperRatioFactor L k M P [] e *
              mckayWormaldMixedEdgeUpperChainFactor L k M P' es := by
        rw [← hcancel]
        exact hmul
      simpa [P', mckayWormaldMixedEdgeUpperChainFactor] using hresult

end
end
end Games.FeigeKilian
