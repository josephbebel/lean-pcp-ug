import Grassmann.Pseudorandom.FinePartition.Core.Block
import Grassmann.Pseudorandom.FinePartition.Descent.Recursion
import Grassmann.Pseudorandom.FinePartition.SevenBlockData

/-!
# Shared basis-(26) construction source

Routing (the renaming of form-(18) variables into basis-(26) blocks) and basis (26) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (§5.5 and
Appendix A), use one Lemma A.2 datum (the seven blocks `A₁ … A₇`) and one Lemma A.3 partition
(`Δ₀, Δ₁, …, Δ_m, Ω₁, Ω₂` of the matched `p`/`q` index). This file constructs and fixes
those choices together with the literal basis matching induced by the original `p`/`q`
coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The type of Lemma A.3 triangular partitions of the matched (core) `p`/`q` block. -/
abbrev Basis26.FinePartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :=
  FinePartition.TriangularPartition
    (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
    (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
    (NormalForm.BlockCount.corePQBlock A hPairDis)

/-- The geometric choices shared by routing and basis (26): Lemma A.2 seven-block data
`sharedA2`, a Lemma A.3 partition `finePartition`, its terminal Q-support property, and the
matching `qBasis = pBasis` of its two bases. -/
structure Basis26.Source
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) where
  sharedA2 : FinePartition.SevenBlockData A hPairDis
  finePartition : Basis26.FinePartition A hPairDis
  /-- The constructed Lemma A.3 partition retains the terminal `Q`-support
  used to eliminate the private `Δ_[2:m]` coordinates in equation (30). -/
  terminalQ : FinePartition.terminalQSemantic finePartition
  basisMatch : finePartition.qBasis = finePartition.pBasis

/-- A shared basis-(26) source exists: seven-block data from
`FinePartition.exists_sevenBlockData` and a matched triangular partition from
`FinePartition.exists_matchedTriangularPartition`. -/
theorem Basis26.exists_source
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Nonempty (Basis26.Source A hPairDis) := by
  obtain ⟨S⟩ :=
    FinePartition.exists_sevenBlockData A hPairDis
  obtain ⟨H, hterminalQ, hbasis⟩ :=
    FinePartition.exists_matchedTriangularPartition
      (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
      (LinearEquiv.refl F2 (NormalForm.BlockCount.CoreP A))
      (NormalForm.BlockCount.corePQBlock A hPairDis)
  have hbasis' : H.qBasis = H.pBasis := by
    calc
      H.qBasis = H.pBasis.map
          (LinearEquiv.refl F2 (NormalForm.BlockCount.CoreP A)) := hbasis
      _ = H.pBasis := by
        ext i
        rfl
  exact ⟨{
    sharedA2 := S
    finePartition := H
    terminalQ := hterminalQ
    basisMatch := hbasis' }⟩

/-- The fixed shared source (chosen by `Nonempty.some`), used by the routing data and by
basis (26). -/
noncomputable def Basis26.source
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Basis26.Source A hPairDis :=
  Nonempty.some
    (Basis26.exists_source A hPairDis)

end Grassmann.Pseudorandom
