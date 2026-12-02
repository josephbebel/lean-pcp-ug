import Grassmann.Pseudorandom.Eq29.RemovedRowSplits

/-!
# The fine Δ/Ω partition of the core `p+q` index

This file defines `FinePartition.DeltaOmegaRouting`: a partition of the mixed `(p+q)` index
of the §5.2 reduced core (`NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex`)
of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), into the six named Δ/Ω blocks
`Δ₀', Δ₀'', Δ₁, Δ_{[2:m]}, Ω₁, Ω₂` of equation (26), whose sizes are tied to the §5.5
construction. The split `Δ₀ = Δ₀' ⊕ Δ₀''` comes from the rank split of the A₇ graph map
`fZ' : z_{Ψ₇} → p_{Δ₀}` (Step 2 of §5.5, where `A₇ = {z_k : k ∈ Ψ₇}` is the seventh Lemma A.2
family of basis (19)); the other four blocks partition the `P`-fresh family `D.delta1` (the
matched `p` indices outside `Δ₀`) of the matched basis change `D`.

The structure records the index shape only. The Lemma A.3 triangular partition with its
displayed rows is `FinePartition.exists_matchedTriangularPartition` (in
`Grassmann.Pseudorandom.FinePartition.Descent.Recursion`), and the partition whose named blocks
carry those rows is `FinePartition.Wiring.GeneralFineDeltaOmegaRouting`. `DeltaOmegaRouting` is
the input of `Eq29.PQRouting.coreP_toRoutedMixedBlock`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
A partition of the core `p+q` index into the six named Δ/Ω blocks (§5.4/§5.5), depending on
the §5.5 data:

* `D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis`, the `P`-side `Δ₀/Δ₁`
  matched basis change of the geometric block `W = CorePQBlock`;
* `fZ' : ↥Z₇ →ₗ (D.delta0 →₀ F2)`, the `Δ₀`-codomain A₇ graph map;
* `hsplit : FinePartition.PQ.A7GraphRankSplit fZ'`, the A₇ rank-nullity split of
  the same `fZ'` (so `Δ₀' = range fZ'`, `Δ₀'' = complement`).

The block sizes are constrained by these data:

* `d0Left = hsplit.rank` (= `finrank(range fZ')`, the `Δ₀'`/`Ψ₇a` matched count);
* `d0Right = hsplit.d0Right` (= `finrank(Δ₀'')`, the unmatched `Δ₀` pivots);
* `delta1 + deltaTail + omega1 + omega2 = Fintype.card D.delta1` (the `P`-fresh family
  of the block).

The `Δ₀ = D.delta0` index is split `Δ₀' ⊕ Δ₀''` (field `delta0Split`), and `D.delta1`
four ways as `Δ₁ ⊕ Δtail ⊕ Ω₁ ⊕ Ω₂` (field `delta1Equiv`).  The field `mixedIndexEquiv`
is the full partition of the core `p+q` index into the six named blocks.

The four-way split of `D.delta1` is an index partition only; it does not record the
displayed `A₈/A₉/A₁₀/A₁₁` forms.  Those are in
`FinePartition.exists_matchedTriangularPartition` and
`FinePartition.Wiring.GeneralFineDeltaOmegaRouting`. -/
structure FinePartition.DeltaOmegaRouting
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    {Z₇ : Type} [AddCommGroup Z₇] [Module F2 Z₇] [FiniteDimensional F2 Z₇]
    {fZ' : Z₇ →ₗ[F2] (D.delta0 →₀ F2)}
    (hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ') where
  /-- `|Δ₀'|`, the `Δ₀` pivots matched with `Ψ₇a`, tied to the A₇ rank split. -/
  d0Left : ℕ
  /-- `|Δ₀''|`, the unmatched `Δ₀` pivots, tied to the A₇ complement. -/
  d0Right : ℕ
  /-- `|Δ₁|`, the `P`-fresh `A₈` count: the first index block of `D`'s `P`-fresh family
  `Δ₁ ∪ Δ_{[2:m]} ∪ Ω₁ ∪ Ω₂`. -/
  delta1 : ℕ
  /-- `|Δ_{[2:m]}|`, the Lemma A.3 triangular tail (`A₉ = B₂∪…∪Bₘ`): an index
  block of `D.delta1`. -/
  deltaTail : ℕ
  /-- `|Ω₁|`, the first Q-fresh fine block: an index block of `D.delta1`. -/
  omega1 : ℕ
  /-- `|Ω₂|`, the second Q-fresh fine block: an index block of `D.delta1`. -/
  omega2 : ℕ
  /-- `|Δ₀'| = |Ψ₇a| = finrank(range fZ')`: the matched count is exactly the A₇ rank. -/
  hpsi : d0Left = hsplit.rank
  /-- `|Δ₀''| = finrank(Δ₀'')`: the unmatched `Δ₀` count is exactly the A₇
  complement, tied to the A₇ rank split's `d0Right`. -/
  hd0Right : d0Right = hsplit.d0Right
  /-- `|Δ₁| + |Δ_{[2:m]}| + |Ω₁| + |Ω₂| = card D.delta1`: the four named index
  blocks partition `D`'s `P`-fresh family. -/
  hdelta1 : delta1 + deltaTail + omega1 + omega2 = Fintype.card D.delta1
  /-- The `Δ₀ = Δ₀' ⊕ Δ₀''` index split (`Δ₀'` = `range fZ'`, `Δ₀''` = the A₇
  complement). -/
  delta0Split : D.delta0 ≃ (Fin d0Left ⊕ Fin d0Right)
  /-- The four-way index split of `D`'s `P`-fresh family `D.delta1`
  into `Δ₁ ⊕ Δ_{[2:m]} ⊕ Ω₁ ⊕ Ω₂`. -/
  delta1Equiv : D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)
  /-- The full fine partition of the core `p+q` index into the six named Δ/Ω
  blocks. -/
  mixedIndexEquiv :
    NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A ≃
      ((((Fin d0Left ⊕ Fin d0Right) ⊕ Fin delta1) ⊕ Fin deltaTail) ⊕
        (Fin omega1 ⊕ Fin omega2))

end

end Grassmann.Pseudorandom
