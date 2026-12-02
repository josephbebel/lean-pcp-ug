import Games.FeigeKilian.McKayWormald.Forward.MixedIncidence
import Games.FeigeKilian.McKayWormald.FixedD.Completion

/-!
# McKay–Wormald: fixed-`D` completion of the mixed incidence

The weighted mixed `X₂`/`X₃` incidence of a fixed double-link fiber is rewritten as a sum over
the compatible residual graphs `S` (simple graphs disjoint from `D` with
`deg_S(v) + 2 deg_D(v) = d`). After multiplying by the colouring factor `2^|E(D)|` of the double
links, every compatible residual graph contributes the same port-assignment count `(d!)^n`. The
same normalization is proved for the `P₁` residual-degree aggregate, and the weight of a clean
profile is split into its `D`-part and its `S`-part. The estimate of the residual edge
incidence from Lemma 3.4 is a separate step.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- For a class with no loops, no triple links and `|E(D)|` double links, the weighted support
incidence summed over the fixed-`D` fiber, times `2^|E(D)|`, equals its sum over the compatible
residual graphs times `(d!)^n`. -/
theorem mckayWormaldDoubleLinkFiber_weightedSupportIncidence_mul_colorFactor_eq_residualGraph_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hloop : (i.1 : ℕ) = 0)
    (hidouble : (i.2.1 : ℕ) = D.edgeFinset.card)
    (htriple : (i.2.2 : ℕ) = 0) :
    (∑ p : mckayWormaldDoubleLinkFiber i D,
      mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p) *
        2 ^ D.edgeFinset.card =
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldCleanProfile_weightedSupportIncidence D S.1) *
        (Nat.factorial d) ^ n := by
  have hsum :=
    mckayWormaldDoubleLinkFiber_weightedSupportIncidence_sum_eq_profile_fiber_sum
      i D hloop htriple
  have hsum' :
      (∑ S : SimpleGraph (Fin n),
        ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldCleanProfile_weightedSupportIncidence D S) *
          2 ^ D.edgeFinset.card =
        ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            mckayWormaldCleanProfile_weightedSupportIncidence D S := by
    calc
      (∑ S : SimpleGraph (Fin n),
          ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            mckayWormaldCleanProfile_weightedSupportIncidence D S) *
            2 ^ D.edgeFinset.card =
          ∑ S : SimpleGraph (Fin n),
            (∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              mckayWormaldCleanProfile_weightedSupportIncidence D S) *
              2 ^ D.edgeFinset.card := by
        rw [Finset.sum_mul]
      _ = ∑ S : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
              2 ^ D.edgeFinset.card) *
              mckayWormaldCleanProfile_weightedSupportIncidence D S := by
        apply Finset.sum_congr rfl
        intro S hS
        simp
        ring
      _ = ∑ S : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDSColoredFiber i D S) *
              mckayWormaldCleanProfile_weightedSupportIncidence D S := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [mckayWormaldDSColoredFiber_card_eq]
  have hcolor :
      ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            mckayWormaldCleanProfile_weightedSupportIncidence D S =
        ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S),
          mckayWormaldCleanProfile_weightedSupportIncidence D z.1 := by
    symm
    rw [Fintype.sum_sigma]
    simp
  have hres :
      (∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S),
          mckayWormaldCleanProfile_weightedSupportIncidence D z.1) =
        ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1),
          mckayWormaldCleanProfile_weightedSupportIncidence D z.1.1 := by
    apply Fintype.sum_equiv
      (mckayWormaldDSColoredFiberResidualEquiv i D hloop htriple)
    intro z
    rfl
  have hres' :
      (∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1),
          mckayWormaldCleanProfile_weightedSupportIncidence D z.1.1) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n *
            mckayWormaldCleanProfile_weightedSupportIncidence D S.1 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    have hsumS :
        (∑ _y : mckayWormaldDSColoredFiber i D S.1,
          mckayWormaldCleanProfile_weightedSupportIncidence D S.1) =
          Fintype.card (mckayWormaldDSColoredFiber i D S.1) *
            mckayWormaldCleanProfile_weightedSupportIncidence D S.1 := by
      simp
    rw [hsumS]
    rw [mckayWormaldDSColoredFiber_card_eq_factorial_pow
      i D S.1 hloop hidouble htriple S.2.1 S.2.2]
  calc
    (∑ p : mckayWormaldDoubleLinkFiber i D,
        mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p) *
        2 ^ D.edgeFinset.card =
      (∑ S : SimpleGraph (Fin n),
        ∑ _p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldCleanProfile_weightedSupportIncidence D S) *
          2 ^ D.edgeFinset.card := by rw [hsum]
    _ = ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            mckayWormaldCleanProfile_weightedSupportIncidence D S := hsum'
    _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S),
          mckayWormaldCleanProfile_weightedSupportIncidence D z.1 := hcolor
    _ = ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1),
          mckayWormaldCleanProfile_weightedSupportIncidence D z.1.1 := hres
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n *
            mckayWormaldCleanProfile_weightedSupportIncidence D S.1 := hres'
    _ = (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldCleanProfile_weightedSupportIncidence D S.1) *
          (Nat.factorial d) ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      ring

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- The `P₁` residual-degree aggregate `∑ᵥ deg_D(v) deg_S(v)` over the fixed-`D` fiber, times
`2^|E(D)|`, equals the sum over compatible residual graphs `S` of `(d!)^n ∑ᵥ deg_D(v) deg_S(v)`,
for a class with no loops, no triple links and `|E(D)|` double links. -/
theorem mckayWormaldDoubleLinkFiber_weightedResidualDegree_mul_colorFactor_eq_residualGraph_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hloop : i.1.1 = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldDoubleLinkFiber i D,
      ∑ v : Fin n,
        D.degree v *
          (mckayWormaldSingleLinkGraph p.1.1.1).degree v) *
        2 ^ D.edgeFinset.card =
      (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        (Nat.factorial d) ^ n *
          ∑ v : Fin n, D.degree v * S.1.degree v) := by
  let f : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
    fun p => mckayWormaldSingleLinkGraph p.1.1.1
  have hsum :
      (∑ p : mckayWormaldDoubleLinkFiber i D,
        ∑ v : Fin n,
          D.degree v *
            (mckayWormaldSingleLinkGraph p.1.1.1).degree v) =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            ∑ v : Fin n, D.degree v * S.degree v := by
    have hsum' :
        (∑ p : mckayWormaldDoubleLinkFiber i D,
          ∑ v : Fin n,
            D.degree v *
              (mckayWormaldSingleLinkGraph p.1.1.1).degree v) =
          ∑ z : (Σ S : SimpleGraph (Fin n),
            {p : mckayWormaldDoubleLinkFiber i D // f p = S}),
            ∑ v : Fin n,
              D.degree v * (f z.2.1).degree v := by
      apply Fintype.sum_equiv ((Equiv.sigmaFiberEquiv f).symm)
      intro p
      have hproj :
          ((Equiv.sigmaFiberEquiv f).symm p).2.1 = p := by
        rfl
      rw [hproj]
    rw [hsum', Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    change
      (∑ p : {p : mckayWormaldDoubleLinkFiber i D // f p = S},
        ∑ v : Fin n, D.degree v * (f p.1).degree v) =
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ v : Fin n, D.degree v * S.degree v
    apply Finset.sum_congr rfl
    intro p hp
    have hdegree (v : Fin n) :
        (f p.1).degree v = S.degree v := by
      exact congrArg (fun G : SimpleGraph (Fin n) => G.degree v) p.2
    apply Finset.sum_congr rfl
    intro v hv
    rw [hdegree]
  have hsum' :
      (∑ S : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ v : Fin n, D.degree v * S.degree v) *
          2 ^ D.edgeFinset.card =
        ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            (∑ v : Fin n, D.degree v * S.degree v) := by
    calc
      (∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            ∑ v : Fin n, D.degree v * S.degree v) *
            2 ^ D.edgeFinset.card =
          ∑ S : SimpleGraph (Fin n),
            (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
              ∑ v : Fin n, D.degree v * S.degree v) *
              2 ^ D.edgeFinset.card := by
        rw [Finset.sum_mul]
      _ = ∑ S : SimpleGraph (Fin n),
            (Fintype.card (mckayWormaldDoubleLinkSingleLinkFiber i D S) *
              2 ^ D.edgeFinset.card) *
              (∑ v : Fin n, D.degree v * S.degree v) := by
        apply Finset.sum_congr rfl
        intro S hS
        simp
        ring
      _ = ∑ S : SimpleGraph (Fin n),
            Fintype.card (mckayWormaldDSColoredFiber i D S) *
              (∑ v : Fin n, D.degree v * S.degree v) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [mckayWormaldDSColoredFiber_card_eq]
  have hcolor :
      ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            (∑ v : Fin n, D.degree v * S.degree v) =
        ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S),
          ∑ v : Fin n, D.degree v * z.1.degree v := by
    symm
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    have hsumS :
        (∑ _y : mckayWormaldDSColoredFiber i D S,
          ∑ v : Fin n, D.degree v * S.degree v) =
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            (∑ v : Fin n, D.degree v * S.degree v) := by
      simp
    exact hsumS
  have hres :
      (∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S),
          ∑ v : Fin n, D.degree v * z.1.degree v) =
        ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1),
          ∑ v : Fin n, D.degree v * z.1.1.degree v := by
    apply Fintype.sum_equiv
      (mckayWormaldDSColoredFiberResidualEquiv i D hloop htriple)
    intro z
    rfl
  have hres' :
      (∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1),
          ∑ v : Fin n, D.degree v * z.1.1.degree v) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card (mckayWormaldDSColoredFiber i D S.1) *
            (∑ v : Fin n, D.degree v * S.1.degree v) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro S hS
    have hsumS :
        (∑ _y : mckayWormaldDSColoredFiber i D S.1,
          ∑ v : Fin n, D.degree v * S.1.degree v) =
          Fintype.card (mckayWormaldDSColoredFiber i D S.1) *
            (∑ v : Fin n, D.degree v * S.1.degree v) := by
      simp
    exact hsumS
  have hfactor :
      ∀ S : mckayWormaldCleanResidualGraph (d := d) D,
        Fintype.card (mckayWormaldDSColoredFiber i D S.1) =
          (Nat.factorial d) ^ n := by
    intro S
    exact mckayWormaldDSColoredFiber_card_eq_factorial_pow
      i D S.1 hloop hidouble htriple S.2.1 S.2.2
  calc
    (∑ p : mckayWormaldDoubleLinkFiber i D,
        ∑ v : Fin n,
          D.degree v *
            (mckayWormaldSingleLinkGraph p.1.1.1).degree v) *
        2 ^ D.edgeFinset.card =
      (∑ S : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ v : Fin n, D.degree v * S.degree v) *
          2 ^ D.edgeFinset.card := by rw [hsum]
    _ = ∑ S : SimpleGraph (Fin n),
          Fintype.card (mckayWormaldDSColoredFiber i D S) *
            (∑ v : Fin n, D.degree v * S.degree v) := hsum'
    _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDSColoredFiber i D S),
          ∑ v : Fin n, D.degree v * z.1.degree v := hcolor
    _ = ∑ z : (Σ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDSColoredFiber i D S.1),
          ∑ v : Fin n, D.degree v * z.1.1.degree v := hres
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          Fintype.card (mckayWormaldDSColoredFiber i D S.1) *
            (∑ v : Fin n, D.degree v * S.1.degree v) := hres'
    _ = ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n *
            (∑ v : Fin n, D.degree v * S.1.degree v) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hfactor S]
    _ = (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (Nat.factorial d) ^ n *
            ∑ v : Fin n, D.degree v * S.1.degree v) := by
      rfl

/-- The `D`-part of the support weight: `∑` over ordered `D`-edges `(v, w)` of
`deg_D(v) deg_D(w)`. -/
def mckayWormaldDoubleProfile_weightedSupportIncidence
    {n : ℕ} (D : SimpleGraph (Fin n)) : ℕ :=
  ∑ v : Fin n, ∑ w : Fin n,
    if D.Adj v w then D.degree v * D.degree w else 0

/-- The `S`-part of the support weight: `∑` over ordered `S`-edges `(v, w)` of
`deg_D(v) deg_D(w)`. -/
def mckayWormaldResidualProfile_weightedSupportIncidence
    {n d : ℕ} {D : SimpleGraph (Fin n)}
    (S : mckayWormaldCleanResidualGraph (d := d) D) : ℕ :=
  ∑ v : Fin n, ∑ w : Fin n,
    if S.1.Adj v w then D.degree v * D.degree w else 0

/-- Since `D` and `S` are edge-disjoint, the support weight of the profile `(D, S)` is the sum of
its `D`-part and its `S`-part. -/
theorem mckayWormaldCleanProfile_weightedSupportIncidence_eq_double_add_residual
    {n d : ℕ} (D : SimpleGraph (Fin n))
    (S : mckayWormaldCleanResidualGraph (d := d) D) :
    mckayWormaldCleanProfile_weightedSupportIncidence D S.1 =
      mckayWormaldDoubleProfile_weightedSupportIncidence D +
        mckayWormaldResidualProfile_weightedSupportIncidence S := by
  unfold mckayWormaldCleanProfile_weightedSupportIncidence
    mckayWormaldDoubleProfile_weightedSupportIncidence
    mckayWormaldResidualProfile_weightedSupportIncidence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hD : D.Adj v w
  · have hnotS : ¬ S.1.Adj v w := by
      intro hS
      have hDmem : s(v, w) ∈ D.edgeSet :=
        (SimpleGraph.mem_edgeSet D).mpr hD
      have hSmem : s(v, w) ∈ S.1.edgeSet :=
        (SimpleGraph.mem_edgeSet S.1).mpr hS
      have hdisjointEdge : Disjoint D.edgeSet S.1.edgeSet :=
        SimpleGraph.disjoint_edgeSet.mpr S.2.1
      exact (Set.disjoint_left.mp hdisjointEdge hDmem) hSmem
    simp [hD, hnotS]
  · by_cases hS : S.1.Adj v w
    · simp [hD, hS]
    · simp [hD, hS]

/-- Summed over the compatible residual graphs, the support weight is the number of such graphs
times the `D`-part plus the sum of the `S`-parts. -/
theorem mckayWormaldCleanProfile_weightedSupportIncidence_sum_eq_double_add_residual
    {n d : ℕ} (D : SimpleGraph (Fin n)) :
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
      mckayWormaldCleanProfile_weightedSupportIncidence D S.1) =
      Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          mckayWormaldDoubleProfile_weightedSupportIncidence D +
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldResidualProfile_weightedSupportIncidence S := by
  calc
    (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
        mckayWormaldCleanProfile_weightedSupportIncidence D S.1) =
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          (mckayWormaldDoubleProfile_weightedSupportIncidence D +
            mckayWormaldResidualProfile_weightedSupportIncidence S) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact mckayWormaldCleanProfile_weightedSupportIncidence_eq_double_add_residual D S
    _ = (∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldDoubleProfile_weightedSupportIncidence D) +
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldResidualProfile_weightedSupportIncidence S := by
      rw [Finset.sum_add_distrib]
    _ = Fintype.card (mckayWormaldCleanResidualGraph (d := d) D) *
          mckayWormaldDoubleProfile_weightedSupportIncidence D +
        ∑ S : mckayWormaldCleanResidualGraph (d := d) D,
          mckayWormaldResidualProfile_weightedSupportIncidence S := by
      congr 1
      simp

end
end
end Games.FeigeKilian
