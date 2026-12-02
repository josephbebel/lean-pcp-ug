import Grassmann.Pseudorandom.Eq29.Renaming.ResidualEquiv

/-!
# Second- and third-row block decompositions for eq. (29)

The second- and third-row form-(18) indices of Khot–Minzer–Safra §5.2, decomposed along the
Appendix A.2 `Ψ`- and `Σ`-partitions (`Eq29.secondRowPsiEquiv`, `Eq29.thirdRowSigmaEquiv`),
and the resulting dimension identities `Eq29.card_secondRowPsi` and `Eq29.card_thirdRowSigma`.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-! ### Row-index equivalences along the `Σ`- and `Ψ`-partitions

The §5.2 third-row form-(18) index is, definitionally,
`(Basis.ofVectorSpaceIndex F2 U) ⊕ ThirdCoreForm18Index`: the `a`-pivots
followed by the Lemma 4.6 third-core basis (the `p+q, u, w` part). The
Appendix A.2 `Σ`-partition of the `a`-pivots
(`NormalForm.BlockBridge.SigmaPartition`, obtained from
`NormalForm.BlockCount.positiveNormal_exists_sigmaPartition`) sends the
`a`-pivots to their four named `Σ`-blocks. Combining it with the identity on the third core gives
an equivalence sending each `a`-pivot row variable to its `Σ`-block: the row-index part of the
third-row assignment `M₃ = a, p+q, u, w` of eq. (26). Here `σ.equiv` is the A.2 relabeling of
basis vectors, not an equivalence obtained from a cardinality count.
-/

/--
The equivalence between the §5.2 third-row form-(18) index and
`(Σ₁⊕Σ₂⊕Σ₃⊕Σ₄) ⊕ ThirdCoreForm18Index`: the `a`-pivots go to their four named
`Σ`-blocks via the A.2 `Σ`-partition `σ`, and the third core (the `p+q, u, w` part) is kept
unchanged.
-/
noncomputable def Eq29.thirdRowSigmaEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U ≃
      ((((Fin σ.sigma1 ⊕ Fin σ.sigma2) ⊕ Fin σ.sigma3) ⊕ Fin σ.sigma4) ⊕
        NormalForm.FirstThree.ThirdCoreForm18Index
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :=
  Equiv.sumCongr σ.equiv (Equiv.refl _)

/--
The equivalence between the §5.2 second-row form-(18) index and
`SecondCoreForm18Index ⊕ (Ψ₁⊕Ψ₃⊕Ψ₅⊕Ψ₇)`. The second-row index is, definitionally,
`SecondCoreForm18Index ⊕ SecondTailIndex`: the Lemma 4.6 second-core basis
(the `v, q, w` part) followed by the `z`-tail. The core is kept unchanged and the `z`-tail is
sent to its named `Ψ`-blocks by the A.2 `Ψ`-partition `ψ` (the variable `z = z_Ψ` of the second
row `M₂ = v, q, w, z`).
-/
noncomputable def Eq29.secondRowPsiEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A ≃
      (NormalForm.FirstThree.SecondCoreForm18Index
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊕
        (((Fin ψ.psi1 ⊕ Fin ψ.psi3) ⊕ Fin ψ.psi5) ⊕ Fin ψ.psi7)) :=
  Equiv.sumCongr (Equiv.refl _) ψ.equiv

/--
The third-row dimension identity
`σ₁ + σ₂ + σ₃ + σ₄ + |ThirdCoreForm18Index| = dim (tripleQuotient 2)`, for a complement `U`
of the form-(18) core in the third triple-quotient row space. The proof counts the third-row
index through `Eq29.thirdRowSigmaEquiv` and uses
`NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowIndex_card_eq_finrank`.
-/
theorem Eq29.card_thirdRowSigma
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (hUdis : Disjoint (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    σ.sigma1 + σ.sigma2 + σ.sigma3 + σ.sigma4 +
        Nat.card
          (NormalForm.FirstThree.ThirdCoreForm18Index
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) := by
  classical
  -- Count the third-row index through `thirdRowSigmaEquiv`.
  have hroute :
      Nat.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) =
        σ.sigma1 + σ.sigma2 + σ.sigma3 + σ.sigma4 +
          Nat.card
            (NormalForm.FirstThree.ThirdCoreForm18Index
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) := by
    rw [Nat.card_congr (Eq29.thirdRowSigmaEquiv A σ),
      Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  -- The third-row index has cardinality `finrank (tripleQuotient 2)`.
  have hfinrank :
      Nat.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) := by
    have : Fintype (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) :=
      Fintype.ofFinite _
    have h :=
      NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowIndex_card_eq_finrank
        A hUdis hUsup
    rw [NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowCard] at h
    -- `Fintype.card` is independent of the chosen instance.
    rw [Nat.card_eq_fintype_card]
    convert h using 2
  rw [← hroute, hfinrank]

/--
The second-row dimension identity
`|SecondCoreForm18Index| + (ψ₁ + ψ₃ + ψ₅ + ψ₇) = dim (tripleQuotient 1)`. The proof counts the
second-row index through `Eq29.secondRowPsiEquiv` and uses
`NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowIndex_card_eq_finrank`.
-/
theorem Eq29.card_secondRowPsi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A)) :
    Nat.card
          (NormalForm.FirstThree.SecondCoreForm18Index
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) +
        (ψ.psi1 + ψ.psi3 + ψ.psi5 + ψ.psi7) =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) := by
  classical
  -- Count the second-row index through `secondRowPsiEquiv`.
  have hroute :
      Nat.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) =
        Nat.card
            (NormalForm.FirstThree.SecondCoreForm18Index
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) +
          (ψ.psi1 + ψ.psi3 + ψ.psi5 + ψ.psi7) := by
    rw [Nat.card_congr (Eq29.secondRowPsiEquiv A ψ)]
    simp only [Nat.card_sum, Nat.card_fin]
  -- The second-row index has cardinality `finrank (tripleQuotient 1)`.
  have hfinrank :
      Nat.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) := by
    have : Fintype (NormalForm.Assembly.GeneratedFactorFirstThreeForm18SecondRowIndex A) :=
      Fintype.ofFinite _
    have h :=
      NormalForm.Assembly.generatedFactor_firstThreeForm18SecondRowIndex_card_eq_finrank A
    rw [NormalForm.Assembly.generatedFactorFirstThreeForm18SecondRowCard] at h
    rw [Nat.card_eq_fintype_card]
    convert h using 2
  rw [← hroute, hfinrank]


end

end Grassmann.Pseudorandom
