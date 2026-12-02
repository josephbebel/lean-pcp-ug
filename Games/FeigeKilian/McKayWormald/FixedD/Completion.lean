import Games.FeigeKilian.McKayWormald.FixedD.EdgeDeletion

/-!
# McKay–Wormald: completion counts for a fixed double-link graph

Fix a configuration class `i` with no loops, no triple links and `|E(D)|` double links, where `D`
is the double-link graph. For every residual graph `S` compatible with `D` (disjoint from `D`, with
`deg_S v + 2 deg_D v = d` at every vertex), the pairings in the class with double-link graph `D`
and single-link graph `S` number `(d!)^n / 2^|E(D)|`; in particular the count does not depend on
`S`. Summing over residual graphs gives the identities used for the ratio of double-link counts at
fixed `D`: the count summed over residual graphs containing a prescribed ordered edge `(x, x')`
with `x ≠ x'`, and the cross identity
`|fiber(i, D)| · |residual(E)| = |fiber(i, E)| · |residual(D)|` for two double-link graphs with
the same number of edges.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- For a class `i` with no loops, no triple links and `|E(D)|` double links, and a residual
graph `S` compatible with `D`, the pairings of the class with double-link graph `D` and
single-link graph `S`, multiplied by `2^|E(D)|`, number `(d!)^n`. -/
theorem mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S)
    (hprofile : ∀ v : Fin n, S.degree v + 2 * D.degree v = d) :
    Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
        2 ^ D.edgeFinset.card =
      (Nat.factorial d) ^ n := by
  calc
    Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
          2 ^ D.edgeFinset.card =
        Fintype.card (mckayWormaldDSColoredFiber i D S) := by
      symm
      exact mckayWormaldDSColoredFiber_card_eq i D S
    _ = (Nat.factorial d) ^ n :=
      mckayWormaldDSColoredFiber_card_eq_factorial_pow i D S hiell hidouble hit
        hdisjoint hprofile

/-- Under the hypotheses of
`mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow`, any two residual
graphs `S` and `T` compatible with `D` have equally many completing pairings. -/
theorem mckayWormaldDoubleLinkSingleLinkFiber_card_eq_of_clean_profile
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S T : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hSdisjoint : Disjoint D S)
    (hTdisjoint : Disjoint D T)
    (hSprofile : ∀ v : Fin n, S.degree v + 2 * D.degree v = d)
    (hTprofile : ∀ v : Fin n, T.degree v + 2 * D.degree v = d) :
    Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) =
      Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D T) := by
  have hpos : 0 < 2 ^ D.edgeFinset.card := by positivity
  apply Nat.mul_right_cancel hpos
  rw [mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
      i D S hiell hidouble hit hSdisjoint hSprofile,
    mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
      i D T hiell hidouble hit hTdisjoint hTprofile]

theorem mckayWormaldDoubleLinkSingleLinkFiber_withEdge_card_mul_colorFactor_eq_factorial_pow
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n)) (x x' : Fin n)
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card
        (Σ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
          mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
        2 ^ D.edgeFinset.card =
      Fintype.card (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') *
        (Nat.factorial d) ^ n := by
  calc
    Fintype.card
          (Σ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
        2 ^ D.edgeFinset.card =
      (∑ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1)) *
          2 ^ D.edgeFinset.card := by
      rw [Fintype.card_sigma]
    _ = ∑ S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
        Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
          2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ _S : mckayWormaldCleanResidualGraphWithEdge (d := d) D x x',
        (Nat.factorial d) ^ n := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldDoubleLinkSingleLinkFiber_card_mul_colorFactor_eq_factorial_pow
        i D S.1.1 hiell hidouble hit S.1.2.1 S.1.2.2
    _ = Fintype.card (mckayWormaldCleanResidualGraphWithEdge (d := d) D x x') *
        (Nat.factorial d) ^ n := by
      simp

set_option maxHeartbeats 1000000 in
/-- Summed over ordered pairs `x ≠ x'` and over the residual graphs for `D` containing the edge
`xx'`, the number of completing pairings times `2^|E(D)|` is
`|residual(D)| · (n d - 4 |E(D)|) · (d!)^n`. -/
theorem mckayWormaldDoubleLinkSingleLinkFiber_nonDiagonalWithEdge_card_mul_colorFactor_eq_factorial_incidence
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    (∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
        Fintype.card
          (Σ S : mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2,
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1)) *
        2 ^ D.edgeFinset.card =
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (n * d - 4 * D.edgeFinset.card) *
        (Nat.factorial d) ^ n := by
  let colorFactor := 2 ^ D.edgeFinset.card
  let factorialFactor := (Nat.factorial d) ^ n
  calc
    (∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
        Fintype.card
          (Σ S : mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2,
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1)) *
        2 ^ D.edgeFinset.card =
      ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
        Fintype.card
          (Σ S : mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2,
            mckayWormaldDoubleLinkSingleLinkFiber i D S.1.1) *
          colorFactor := by
            rw [Finset.sum_mul]
    _ = ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphWithEdge
              (d := d) D e.1.1 e.1.2) * factorialFactor := by
      apply Finset.sum_congr rfl
      intro e he
      simpa [colorFactor, factorialFactor] using
        (mckayWormaldDoubleLinkSingleLinkFiber_withEdge_card_mul_colorFactor_eq_factorial_pow
          i D e.1.1 e.1.2 hiell hidouble hit)
    _ = ∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphEdgeDeleted
              (d := d) D e.1.1 e.1.2) * factorialFactor := by
      apply Finset.sum_congr rfl
      intro e he
      rw [mckayWormaldCleanResidualGraphWithEdge_card_eq_edgeDeleted_card
        D e.1.1 e.1.2 e.2]
    _ = (∑ e : {e : Fin n × Fin n // e.1 ≠ e.2},
          Fintype.card
            (mckayWormaldCleanResidualGraphEdgeDeleted
              (d := d) D e.1.1 e.1.2)) * factorialFactor := by
      rw [Finset.sum_mul]
    _ = (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          (n * d - 4 * D.edgeFinset.card)) * factorialFactor := by
      rw [mckayWormaldCleanResidualGraphEdgeDeleted_orderedEdge_incidence D]
    _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
        (n * d - 4 * D.edgeFinset.card) * (Nat.factorial d) ^ n := by
      rfl

/-- For a class `i` with no loops, no triple links and double-link count
`|E(D)| = |E(E)|`, `|fiber(i, D)| · |residual(E)| = |fiber(i, E)| · |residual(D)|`, where
`fiber(i, D)` is the set of pairings of the class with double-link graph `D` and `residual(D)` the
set of residual graphs compatible with `D`. -/
theorem mckayWormaldDoubleLinkFiber_card_mul_cleanResidualGraph_cross_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D E : SimpleGraph (Fin n))
    (hiell : (i.1.1 : ℕ) = 0)
    (hDdouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hEdouble : (i.2.1.1 : ℕ) = E.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0) :
    Fintype.card (mckayWormaldDoubleLinkFiber i D) *
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) E) =
      Fintype.card (mckayWormaldDoubleLinkFiber i E) *
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
  have hDE : D.edgeFinset.card = E.edgeFinset.card :=
    hDdouble.symm.trans hEdouble
  have hDfactor :=
    mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
      i D hiell hDdouble hit
  have hEfactor :=
    mckayWormaldDoubleLinkFiber_card_mul_colorFactor_eq_residualGraph_card_mul_factorial_pow
      i E hiell hEdouble hit
  have hEfactor' :
      Fintype.card (mckayWormaldDoubleLinkFiber i E) *
          2 ^ D.edgeFinset.card =
        Fintype.card (mckayWormaldCleanResidualGraph (d := d) E) *
          (Nat.factorial d)^n := by
    simpa [hDE] using hEfactor
  have hpos : 0 < 2 ^ D.edgeFinset.card := by positivity
  have hmul :
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) E)) *
          2 ^ D.edgeFinset.card =
        (Fintype.card (mckayWormaldDoubleLinkFiber i E) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) *
          2 ^ D.edgeFinset.card := by
    calc
      (Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) E)) *
          2 ^ D.edgeFinset.card =
        (Fintype.card (mckayWormaldDoubleLinkFiber i D) *
          2 ^ D.edgeFinset.card) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) E) := by ring
      _ = (Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          (Nat.factorial d)^n) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) E) := by
        rw [hDfactor]
      _ = (Fintype.card (mckayWormaldCleanResidualGraph (d := d) E) *
          (Nat.factorial d)^n) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by ring
      _ = (Fintype.card (mckayWormaldDoubleLinkFiber i E) *
          2 ^ D.edgeFinset.card) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) := by
        rw [hEfactor']
      _ = (Fintype.card (mckayWormaldDoubleLinkFiber i E) *
          Fintype.card (mckayWormaldCleanResidualGraph (d := d) D)) *
          2 ^ D.edgeFinset.card := by ring
  exact Nat.mul_right_cancel hpos hmul

end
end
end Games.FeigeKilian
