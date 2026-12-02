import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.FirstRowRankBasis
import Grassmann.Pseudorandom.FinePartition.Wiring

/-!
# Lemma 3.20 coordinates for the physical first row

The completed physical M1 basis is counted and reindexed without mixing its
four paper blocks: translated prefix, static tail, shared coordinates, and
private coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable (construction : CompleteBasis26 A)
variable (hnormal : ∀ missing,
  (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)

/-- The full tail index `r13,DeltaTail,Omega1,Omega2,v,GammaBar`. -/
abbrev CompleteBasis26.FirstTailRankIndex :=
  construction.FirstRemovedTailIndex ⊕ construction.FirstTailForm18Index

/-- The physical M1 source in Lemma 3.20 block order. -/
abbrev CompleteBasis26.FirstLemma320Index :=
  construction.FirstPrefixIndex hnormal ⊕ construction.FirstActiveRankIndex

/-- Finiteness of the translated-prefix complement follows from the completed basis. -/
@[reducible] noncomputable def CompleteBasis26.firstPrefixFintype :
    Fintype (construction.FirstPrefixIndex hnormal) := by
  let basis := construction.firstLemma320Basis hnormal
  letI : Fintype (construction.FirstLemma320Index hnormal) :=
    FiniteDimensional.fintypeBasisIndex basis
  exact Fintype.ofInjective
    (Sum.inl (β := construction.FirstActiveRankIndex)) Sum.inl_injective

/-- Finiteness of `GammaBar` follows from the completed `Gamma,GammaBar` basis. -/
@[reducible] noncomputable def CompleteBasis26.firstGammaBarFintype :
    Fintype construction.FirstGammaBarIndex := by
  letI : Fintype construction.FirstUIndex :=
    FiniteDimensional.fintypeBasisIndex construction.firstUBasis
  exact Fintype.ofInjective
    (Sum.inr (α := construction.FirstGammaIndex)) Sum.inr_injective

/-- Length of the arbitrary translated prefix. -/
noncomputable def CompleteBasis26.firstPrefixRank : ℕ :=
  letI := construction.firstPrefixFintype hnormal
  Fintype.card (construction.FirstPrefixIndex hnormal)

/-- Length of the paper's static M1 tail. -/
noncomputable def CompleteBasis26.firstTailRank : ℕ :=
  letI := construction.firstGammaBarFintype
  letI : Fintype construction.FirstTailRankIndex := Fintype.ofFinite _
  Fintype.card construction.FirstTailRankIndex

/-- Length of the shared `(W,Y,D)` block. -/
noncomputable def CompleteBasis26.firstSharedRank : ℕ :=
  letI : Fintype construction.FirstSharedIndex := Fintype.ofFinite _
  Fintype.card construction.FirstSharedIndex

/-- Length of the private `(Q,N,P,T)` block. -/
noncomputable def CompleteBasis26.firstPrivateRank : ℕ :=
  letI : Fintype construction.FirstPrivateIndex := Fintype.ofFinite _
  Fintype.card construction.FirstPrivateIndex

/-- The physical M1 source rank is exactly `s + (t + (p + q))`. -/
theorem CompleteBasis26.firstLemma320_rank :
    construction.firstPrefixRank hnormal +
        (construction.firstTailRank +
          (construction.firstSharedRank + construction.firstPrivateRank)) =
      i := by
  letI := construction.firstPrefixFintype hnormal
  letI := construction.firstGammaBarFintype
  letI : Fintype construction.FirstTailRankIndex := Fintype.ofFinite _
  letI : Fintype construction.FirstSharedIndex := Fintype.ofFinite _
  letI : Fintype construction.FirstPrivateIndex := Fintype.ofFinite _
  let basis := construction.firstLemma320Basis hnormal
  have hcard : Fintype.card (construction.FirstLemma320Index hnormal) = i :=
    (Module.finrank_eq_card_basis basis).symm.trans
      (Assembly.generatedFactorRowSpace_finrank A 0)
  have hcardNat : Nat.card (construction.FirstLemma320Index hnormal) = i := by
    rwa [Nat.card_eq_fintype_card]
  have hsplit : Nat.card (construction.FirstLemma320Index hnormal) =
      Nat.card (construction.FirstPrefixIndex hnormal) +
        Nat.card construction.FirstTailRankIndex +
          Nat.card construction.FirstSharedIndex +
            Nat.card construction.FirstPrivateIndex := by
    simp only [CompleteBasis26.FirstLemma320Index, CompleteBasis26.FirstActiveRankIndex,
      CompleteBasis26.FirstTailRankIndex, Nat.card_sum]
    ring
  rw [CompleteBasis26.firstPrefixRank, CompleteBasis26.firstTailRank,
    CompleteBasis26.firstSharedRank, CompleteBasis26.firstPrivateRank,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  omega

/-- Reindex the physical M1 source by consecutive Lemma 3.20 coordinates. -/
noncomputable def CompleteBasis26.firstLemma320SourceEquiv :
    construction.FirstLemma320Index hnormal ≃ Fin i := by
  letI := construction.firstPrefixFintype hnormal
  letI := construction.firstGammaBarFintype
  letI : Fintype construction.FirstTailRankIndex := Fintype.ofFinite _
  letI : Fintype construction.FirstSharedIndex := Fintype.ofFinite _
  letI : Fintype construction.FirstPrivateIndex := Fintype.ofFinite _
  let blocks : construction.FirstLemma320Index hnormal ≃
      Fin (construction.firstPrefixRank hnormal) ⊕
        (Fin construction.firstTailRank ⊕
          (Fin construction.firstSharedRank ⊕ Fin construction.firstPrivateRank)) :=
    Equiv.sumCongr (Fintype.equivFin _) <|
      Equiv.sumCongr (Fintype.equivFin _) <|
        Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)
  let collapse :
      Fin (construction.firstPrefixRank hnormal) ⊕
          (Fin construction.firstTailRank ⊕
            (Fin construction.firstSharedRank ⊕ Fin construction.firstPrivateRank)) ≃
        Fin (construction.firstPrefixRank hnormal +
          (construction.firstTailRank +
            (construction.firstSharedRank + construction.firstPrivateRank))) :=
    (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)).trans <|
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  exact blocks.trans <| collapse.trans <| finCongr (construction.firstLemma320_rank hnormal)

end

end Grassmann.Pseudorandom.NormalForm.Generated
