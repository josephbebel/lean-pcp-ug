import Games.FeigeKilian.McKayWormald.ReverseY3.FixedD
import Games.FeigeKilian.McKayWormald.ReverseY3.OverlapPartition

/-!
# McKay–Wormald: reindexing the clean reverse `Y₃` overlap

Case `Y₃` of the inverse `d`-switching count in Lemma 4.4 of McKay–Wormald, *Asymptotic
enumeration by degree sequence of graphs with degrees `o(n^(1/2))`*, has two alternatives; the
*clean overlap* is the event that both hold and the choice is not in case `Y₁`
(`mckayWormaldDSwitchingReverseY3CleanOverlap`). This file reindexes its class sum first by the
double-link graph `D(P)` and then by the residual simple-link graph `S(P)`, and moves the
fixed-`D`, fixed-`S` sum to local port assignments. The same steps for the overlap without the
`¬Y₁` guard are in `Games.FeigeKilian.McKayWormald.ReverseY3.FixedD`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- Summing the clean-overlap count over the configuration class `i` equals summing it over the
double-link graph `D = D(P)`, the residual simple-link graph `S = S(P)`, and the pairings `P` in
the fibre of `(D, S)`. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_eq_fixedDResidualFiberSum
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass i,
      Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 u}) =
      ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 u} := by
  let fD : mckayWormaldConfigurationClass i → SimpleGraph (Fin n) :=
    fun q => mckayWormaldDoubleLinkGraph q.1.1
  let eD : mckayWormaldConfigurationClass i ≃
      Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D :=
    (Equiv.sigmaFiberEquiv fD).symm
  let w : mckayWormaldConfigurationClass i → ℕ := fun q =>
    Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 u}
  let v : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D) → ℕ :=
    fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
      mckayWormaldDSwitchingReverseY3CleanOverlap z.2.1.1.1 u}
  have hev : ∀ q, w q = v (eD q) := by
    intro q
    dsimp [w, v, eD, fD]
    congr 1
  have hD :
      (∑ q : mckayWormaldConfigurationClass i, w q) =
        ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z :=
    Fintype.sum_equiv eD w v hev
  have hSone (D : SimpleGraph (Fin n)) :
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 u} := by
    let fS : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
      fun p => mckayWormaldSingleLinkGraph p.1.1.1
    let eS : mckayWormaldDoubleLinkFiber i D ≃
        Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S :=
      (Equiv.sigmaFiberEquiv fS).symm
    let a : mckayWormaldDoubleLinkFiber i D → ℕ := fun p => v ⟨D, p⟩
    let b :
        (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S) → ℕ :=
      fun z => Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap z.2.1.1.1.1 u}
    have hab : ∀ p, a p = b (eS p) := by
      intro p
      dsimp [a, b, eS, fS, v]
      congr 1
    calc
      (∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩) =
          ∑ p : mckayWormaldDoubleLinkFiber i D, a p := by
            rfl
      _ = ∑ z : (Σ S : SimpleGraph (Fin n),
          mckayWormaldDoubleLinkSingleLinkFiber i D S), b z :=
        Fintype.sum_equiv eS a b hab
      _ = ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 u} := by
        rw [Fintype.sum_sigma]
  calc
    (∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 u}) =
        ∑ q : mckayWormaldConfigurationClass i, w q := by
          rfl
    _ = ∑ z : (Σ D : SimpleGraph (Fin n), mckayWormaldDoubleLinkFiber i D), v z := hD
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ p : mckayWormaldDoubleLinkFiber i D, v ⟨D, p⟩ := by
      rw [Fintype.sum_sigma]
    _ = ∑ D : SimpleGraph (Fin n),
        ∑ S : SimpleGraph (Fin n),
          ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 u} := by
      apply Finset.sum_congr rfl
      intro D hD'
      exact hSone D

set_option linter.constructorNameAsVariable false in
/-- For a loop-free, triple-free class whose double links are those of `D`, the clean-overlap sum
over the fibre of `(D, S)`, multiplied by the colouring factor `2 ^ e(D)`, equals the sum of the
clean-overlap counts over local port assignments. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_fixedDResidualFiber_eq_portAssignment
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    {D S : SimpleGraph (Fin n)}
    (hiell : (i.1.1 : ℕ) = 0)
    (hidouble : (i.2.1.1 : ℕ) = D.edgeFinset.card)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hdisjoint : Disjoint D S) :
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
      Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
        mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
      ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap
            (mckayWormaldDSPortAssignmentPairing D S A) z} := by
  calc
    (∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z}) *
        2 ^ D.edgeFinset.card =
        ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z} *
            2 ^ D.edgeFinset.card := by
      rw [Finset.sum_mul]
    _ = ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          ∑ c : mckayWormaldDoubleLinkColoring p.1.1.1.1,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
              mckayWormaldDSwitchingReverseY3CleanOverlap p.1.1.1.1 z} := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      rw [mckayWormaldDoubleLinkColoring_card_fixed i D S p]
      simp [Nat.mul_comm]
    _ = ∑ z : (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldDoubleLinkColoring p.1.1.1.1),
          Fintype.card {u : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap z.1.1.1.1.1 u} := by
      rw [Fintype.sum_sigma]
    _ = ∑ A : mckayWormaldDSPortAssignment (d := d) D S,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap
              (mckayWormaldDSPortAssignmentPairing D S A) z} := by
      let e :
          (Σ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
            mckayWormaldDoubleLinkColoring p.1.1.1.1) ≃
            mckayWormaldDSPortAssignment (d := d) D S :=
        (mckayWormaldDSPortAssignmentColoredFiberEquiv
          i D S hiell hidouble hit hdisjoint).symm
      apply Fintype.sum_equiv e
      intro z
      have he :
          e z = mckayWormaldDSColoredFiberPortAssignment i D S hiell hit z := by
        rfl
      have hpair :
          mckayWormaldDSPortAssignmentPairing D S (e z) = z.1.1.1.1.1 := by
        rw [he]
        simpa [mckayWormaldDSColoredFiber] using
          (mckayWormaldDSPortAssignmentPairing_coloredFiberPortAssignment
            i D S hiell hit z.1 z.2)
      rw [hpair]

end
end
end Games.FeigeKilian
