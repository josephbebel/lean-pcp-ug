import Grassmann.Pseudorandom.NormalForm.FourthRow.PQPresentation

/-!
# The quotient tower behind basis (26)

The normal form of §5 of Khot–Minzer–Safra (ECCC TR18-006) and the basis (26) of §7 are built
through a tower of two quotients. This file sets up the tower, proves that the two intersection
blocks are exactly its kernels, that dimensions add along it, that the original space splits as
the product of the two kernels with the top quotient, and that the §5.2 form-(18) variable index
together with the two intersection blocks indexes the original space
(`pullbackBasis_originalAmbient_target`).

## The quotient tower

The paper does not name this tower; its §5.1–§5.4 operations take place at the following three
levels.

* **E₀**, the original space `Fin (FullRowRankMap.fourRowSpaceDim A) → F2`, where
  `fourRowSpaceDim A = finrank (fourRowSpaceSpan A)`. The basis (26) of §7 is a basis of E₀
  pulled back from row coordinates.

* **E₁**, the quotient `E₀ ⧸ fourwiseIntersection`, where
  `fourwiseIntersection = NormalForm.Assembly.generatedFactorFourwiseIntersection A`
  (in `Grassmann.Pseudorandom.NormalForm.GeneratedFactorCore`) is the four-wise intersection
  `⋂ₛ rowSpace s` of the rows in generated coordinates. The quotient map is
  `(fourwiseIntersection).mkQ : E₀ →ₗ E₁`.

* **E₂**, the double quotient `E₁ ⧸ firstThreeIntersection`, where
  `firstThreeIntersection = NormalForm.Assembly.generatedFactorFirstThreeIntersection A`
  is the intersection of the first three rows taken inside E₁ (a `Submodule F2 E₁`). The
  quotient map is `(firstThreeIntersection).mkQ : E₁ →ₗ E₂`.

The §5.2 span `↥(A ⊔ B)` of the first two rows lives in E₂, with
`A = NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0` and
`B = …TripleQuotientRowSpace A 1`, each a `Submodule F2 E₂`. The §5.4 `p, q` constructions
(`PSpan`, `QSpan`, `psi7GraphMap` in `Grassmann.Pseudorandom.FinePartition.PQDecomposition`) are
built over this `↥(A ⊔ B)`.

The block renaming of §5.5
(`NormalForm.BlockCount.form18OriginalAmbientIndex_finBlockEquiv`) works over E₂ (its `U` is a
`Submodule F2 E₂`), and its index adds the two intersection blocks back as separate summands
`Fin (finrank firstThreeIntersection) ⊕ Fin (finrank fourwiseIntersection)`.

## Why the intersection blocks are separate summands

Both intersection blocks are kernels of the tower:

* `fourwiseIntersection` maps to `⊥` in E₁
  (`NormalForm.QuotientTower.fourwiseIntersection_maps_to_zero_in_E1`), hence also in E₂
  (`NormalForm.QuotientTower.fourwiseIntersection_maps_to_zero_in_E2`);
* `firstThreeIntersection` maps to `⊥` in E₂
  (`NormalForm.QuotientTower.firstThreeIntersection_maps_to_zero_in_E2`).

So no subspace of `↥(A ⊔ B) ⊆ E₂` sees either block, and in the basis of E₀ they appear as
additional coordinates, which in the words of §5.1 "come into play at the very end".
-/

noncomputable section

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

/-! ## The four-wise block dies at E₀ → E₁ -/

/--
The four-wise intersection maps to `⊥` under the quotient map E₀ → E₁: it is the kernel of the
first step of the tower.
-/
theorem NormalForm.QuotientTower.fourwiseIntersection_maps_to_zero_in_E1 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.map
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A) = ⊥ :=
  Submodule.mkQ_map_self _

/-! ## The first-three block dies at E₁ → E₂ -/

/--
The intersection of the first three rows (taken inside E₁) maps to `⊥` under the quotient map
E₁ → E₂: it is the kernel of the second step of the tower.
-/
theorem NormalForm.QuotientTower.firstThreeIntersection_maps_to_zero_in_E2 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) = ⊥ :=
  Submodule.mkQ_map_self _

/-! ## The four-wise block also vanishes after E₀ → E₁ → E₂ -/

/--
The four-wise intersection maps to `⊥` under the composite
`(firstThreeIntersection).mkQ ∘ (fourwiseIntersection).mkQ : E₀ → E₂`, since it already maps
to `⊥` in E₁ (`NormalForm.QuotientTower.fourwiseIntersection_maps_to_zero_in_E1`).
-/
theorem NormalForm.QuotientTower.fourwiseIntersection_maps_to_zero_in_E2 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule.map
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
        (Submodule.map
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) = ⊥ := by
  rw [NormalForm.QuotientTower.fourwiseIntersection_maps_to_zero_in_E1, Submodule.map_bot]

/-! ## Finrank additivity along the tower -/

/--
Dimensions add along the quotient tower:

  `fourRowSpaceDim A
     = finrank fourwiseIntersection + finrank firstThreeIntersection + finrank E₂.`

The proof applies `Submodule.finrank_quotient_add_finrank` to the two short exact sequences
`0 → fourwiseIntersection → E₀ → E₁ → 0` and `0 → firstThreeIntersection → E₁ → E₂ → 0`, with
`finrank F2 E₀ = fourRowSpaceDim A` (`Module.finrank_fin_fun`).
-/
theorem NormalForm.QuotientTower.fourRowSpaceDim_eq_pullback_additivity {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    FullRowRankMap.fourRowSpaceDim A
      = Module.finrank F2
          ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A)
        + Module.finrank F2
            ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
        + Module.finrank F2
            ((((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
                NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
              NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) := by
  classical
  -- First step: `finrank E₀ = finrank fourwise + finrank E₁`.
  have hE0 :
      Module.finrank F2
          ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A)
        + Module.finrank F2
            ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A)
        = Module.finrank F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
    Submodule.finrank_quotient_add_finrank
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
  -- Second step: `finrank E₁ = finrank firstThree + finrank E₂`.
  have hE1 :
      Module.finrank F2
          (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
        + Module.finrank F2
            ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
        = Module.finrank F2
            ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
    Submodule.finrank_quotient_add_finrank
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
  have hcard :
      Module.finrank F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        = FullRowRankMap.fourRowSpaceDim A :=
    Module.finrank_fin_fun F2
  omega

/-! ## Splitting the short exact sequences by complements -/

/--
The first step of the tower splits: `E₀ ≃ₗ fourwiseIntersection × E₁`.

The proof chooses a complement `q` of `fourwiseIntersection` in E₀
(`Submodule.exists_isCompl`) and composes `E₀ ≃ₗ fourwise × q`
(`Submodule.prodEquivOfIsCompl`) with `E₁ ≃ₗ q` (`Submodule.quotientEquivOfIsCompl`).
-/
theorem NormalForm.QuotientTower.originalAmbient_fourwise_split_linearEquiv {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Nonempty
      ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ≃ₗ[F2]
        (↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A) ×
          ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A))) := by
  classical
  obtain ⟨q, hq⟩ :=
    Submodule.exists_isCompl
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
  exact
    ⟨(Submodule.prodEquivOfIsCompl _ q hq).symm ≪≫ₗ
      LinearEquiv.prodCongr (LinearEquiv.refl F2 _)
        (Submodule.quotientEquivOfIsCompl _ q hq).symm⟩

/--
The second step of the tower splits: `E₁ ≃ₗ firstThreeIntersection × E₂`, through a chosen
complement of `firstThreeIntersection` in E₁.
-/
theorem NormalForm.QuotientTower.e1_firstThree_split_linearEquiv {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Nonempty
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ≃ₗ[F2]
        (↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) ×
          (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) := by
  classical
  obtain ⟨q, hq⟩ :=
    Submodule.exists_isCompl
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
  exact
    ⟨(Submodule.prodEquivOfIsCompl _ q hq).symm ≪≫ₗ
      LinearEquiv.prodCongr (LinearEquiv.refl F2 _)
        (Submodule.quotientEquivOfIsCompl _ q hq).symm⟩

/--
The original space is linearly equivalent to the product of the two kernels of the tower and
the top quotient:

  `E₀ ≃ₗ fourwiseIntersection × (firstThreeIntersection × E₂).`

It is the composite of the two splittings
`NormalForm.QuotientTower.originalAmbient_fourwise_split_linearEquiv` and
`NormalForm.QuotientTower.e1_firstThree_split_linearEquiv`.
-/
theorem NormalForm.QuotientTower.originalAmbient_pullback_linearEquiv {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Nonempty
      ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ≃ₗ[F2]
        (↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A) ×
          (↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A) ×
            (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
                NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
              NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) := by
  classical
  obtain ⟨e0⟩ := NormalForm.QuotientTower.originalAmbient_fourwise_split_linearEquiv A
  obtain ⟨e1⟩ := NormalForm.QuotientTower.e1_firstThree_split_linearEquiv A
  exact ⟨e0 ≪≫ₗ LinearEquiv.prodCongr (LinearEquiv.refl F2 _) e1⟩

/-! ## Index-level kernel-block coordinates -/

/--
The index `Fin (finrank fourwise) ⊕ Fin (finrank firstThree) ⊕ Fin (finrank E₂)` is in
bijection with `Fin (fourRowSpaceDim A)`. This is a reindexing by cardinality, from
`NormalForm.QuotientTower.fourRowSpaceDim_eq_pullback_additivity` with `finSumFinEquiv` and
`finCongr`; it is not tied to the linear splitting
`NormalForm.QuotientTower.originalAmbient_pullback_linearEquiv`.
-/
theorem NormalForm.QuotientTower.kernelBlock_index_realization {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Nonempty
      ((Fin
          (Module.finrank F2
            ↥(NormalForm.Assembly.generatedFactorFourwiseIntersection A)) ⊕
        Fin
          (Module.finrank F2
            ↥(NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) ⊕
        Fin
          (Module.finrank F2
            ((((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
                NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
              NormalForm.Assembly.generatedFactorFirstThreeIntersection A))))
        ≃ Fin (FullRowRankMap.fourRowSpaceDim A)) := by
  classical
  -- Collapse the `Fin`-sum of the three ranks to a single `Fin` by the dimension count above.
  have hadd := NormalForm.QuotientTower.fourRowSpaceDim_eq_pullback_additivity A
  refine ⟨?_⟩
  refine (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans ?_
  refine finSumFinEquiv.trans ?_
  exact finCongr (by omega)

/-! ## The §5.2 identification of the top quotient -/

/--
The §5.2 form-(18) variable index of `U` is in bijection with `Fin (finrank E₂)`.

The hypotheses are those of the main case of §5.2: every row space lies in the span of the
other three (`hnormal`), `U` is disjoint from the span of the first two rows in E₂
(`hPairDis`), and the form-(18) core together with `U` spans the third row in E₂ (`hUsup`).
Under them the form-(18) variables span all of E₂, and
`NormalForm.Assembly.fullVariableIndex_card_eq_ambientFinrank` gives the cardinality.
-/
theorem NormalForm.QuotientTower.quotientVisible_fullVariableIndex_equiv_finFinrankE2 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Nonempty
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ≃
        Fin
          (Module.finrank F2
            ((((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
                NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
              NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))) := by
  classical
  -- The variable index has cardinality `finrank E₂`
  -- (`fullVariableIndex_card_eq_ambientFinrank`).
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A U
  have hcard :=
    NormalForm.Assembly.fullVariableIndex_card_eq_ambientFinrank
      A hnormal (U := U) hPairDis hUsup
  exact ⟨Fintype.equivFinOfCardEq hcard⟩

/-! ## The original-ambient pullback-basis presentation -/

/--
The §5.4 index of the basis of the original space E₀: under the hypotheses of the main case
of §5.2 (see `NormalForm.QuotientTower.quotientVisible_fullVariableIndex_equiv_finFinrankE2`),

  `(form-(18) variable index of U ⊕ Fin (finrank firstThreeIntersection))
     ⊕ Fin (finrank fourwiseIntersection)  ≃  Fin (fourRowSpaceDim A).`

The form-(18) variable index
`NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U` indexes the part
visible in E₂, where the §5.4 `p, q` constructions act. The two `Fin (finrank …Intersection)`
summands are the coordinates `r` (the first-three intersection, killed by E₁ → E₂) and `g`
(the four-wise intersection, killed by E₀ → E₁), which §5.1 brings back at the very end as
pulled-back row coordinates. This is the shape of the source index of
`NormalForm.BlockCount.form18OriginalAmbientIndex_finBlockEquiv`, whose blocks and target
`Fin (fourRowSpaceDim A)` are introduced the same way, so the two statements match summand by
summand.

The proof combines `NormalForm.QuotientTower.kernelBlock_index_realization` for the two
intersection blocks with
`NormalForm.QuotientTower.quotientVisible_fullVariableIndex_equiv_finFinrankE2` for the E₂
block. Both are bijections obtained from dimension counts.
-/
theorem NormalForm.QuotientTower.pullbackBasis_originalAmbient_target {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Nonempty
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
          (Fin (FullRowRankMap.fourRowSpaceDim A))) := by
  classical
  -- The three ranks add up to `fourRowSpaceDim A`.
  obtain ⟨ker⟩ := NormalForm.QuotientTower.kernelBlock_index_realization A
  -- The form-(18) variable index is in bijection with `Fin (finrank E₂)`.
  obtain ⟨qv⟩ :=
    NormalForm.QuotientTower.quotientVisible_fullVariableIndex_equiv_finFinrankE2 A hnormal
      (U := U) hPairDis hUsup
  -- Replace the variable index by `Fin (finrank E₂)` via `qv`, reorder the summands to
  -- `four ⊕ (three ⊕ E₂)`, and apply `ker`.
  refine ⟨(Equiv.sumCongr (Equiv.sumCongr qv (Equiv.refl _)) (Equiv.refl _)).trans ?_⟩
  refine Equiv.trans ?_ ker
  exact
    (Equiv.sumComm _ _).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))

end Grassmann.Pseudorandom
