import Grassmann.Pseudorandom.Basis26.FirstRow.PureLeftCoordinates

/-!
# Pure-left vectors under the basis-(26) change of coordinates

The `p`-pivot clause `p_i ↦ p_i + σ_i(u)` of Step 1 of Section 5.5 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, adds a pure-left (`u`) axis
vector to the core-`p` axis. To read that correction in basis (26) one needs the image of a
pure-left axis vector under the full change of coordinates. This file proves
(`FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pureLeftAxis`) that a pure-left
atom is sent to a single pure-left coordinate of the post-A₇ coefficient index (the coordinates
after the A₇ change of Step 2, which splits `A₇` into `A₇a` and `A₇b`), with the same
coefficient.

Every factor of the change of coordinates fixes the pure-left block:

* `FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis`: the `p` clause reads the core-`p`
  block, which a pure-left axis misses;
* `FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis` and
  `FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis`: the `y` and `z` clauses read the
  Lemma A.2 projection, which a pure-left axis misses;
* `FinePartition.A11.AmbientShear.fineA11AmbientShear_apply`: the ambient map of Step 3 of
  §5.5 is the identity;
* `Basis26.PureLeft.matchedA2_single` and `Basis26.PureLeft.a7_single`: the Lemma A.2, Lemma A.3
  and A₇ changes leave the pure-left atom unchanged.

The resulting `FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap` is the pure-left analogue
of `a7PFullCoordinateMap`, `a7QFullCoordinateMap` and `a7ZFullCoordinateMap`. Since it vanishes off
the pure-left coordinates
(`FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap_apply_eq_zero`), every non-pure-left
basis-(26) coordinate is unchanged by the `p`-pivot substitution.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The coordinate of the post-A₇ coefficient index that carries the pure-left atom `u`. -/
def Basis26.PureLeft.a7Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    S.fullA7CoefficientIndex H :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inr u))))

/-- The A₇ shear maps a pure-left singleton to the singleton at `Basis26.PureLeft.a7Index`
with the same coefficient. -/
theorem Basis26.PureLeft.a7_single
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    S.a7MatchedCoordinateEquiv H
        (Finsupp.single (Basis26.PureLeft.matchedA2Index S H u) a) =
      Finsupp.single (Basis26.PureLeft.a7Index S H u) a := by
  rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv]
  apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
  rfl

/-- The full coordinate map of the pure-left block: a pure-left coefficient vector, moved to the
pure-left coordinates `Basis26.PureLeft.a7Index` of the post-A₇ coefficient index. This is the
pure-left analogue of `a7PFullCoordinateMap`, `a7QFullCoordinateMap` and
`a7ZFullCoordinateMap`. -/
noncomputable def FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    FinePartition.FourthRowRank.PureLeftCoeff A →ₗ[F2]
      (S.fullA7CoefficientIndex H →₀ F2) :=
  Finsupp.lmapDomain F2 F2 (Basis26.PureLeft.a7Index S H)

/-- The pure-left coordinate map vanishes at every coordinate that is not of the form
`Basis26.PureLeft.a7Index S H u`. Hence the Step-1 `p`-pivot correction does not change any
non-pure-left basis-(26) coordinate. -/
theorem FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap_apply_eq_zero
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (t : S.fullA7CoefficientIndex H)
    (ht : ∀ u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      Basis26.PureLeft.a7Index S H u ≠ t) :
    S.a7PureLeftFullCoordinateMap H v t = 0 := by
  classical
  rw [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
  change Finsupp.mapDomain (Basis26.PureLeft.a7Index S H) v t = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, hu⟩
  exact ht u hu

/-- A pure-left atom is carried by the whole Lemma A.2, Lemma A.3 and A₇ change to the single
pure-left slot with the same coefficient. -/
theorem FinePartition.SevenBlockData.fullA7CoordinateEquiv_pureLeftAtom
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    S.fullA7CoordinateEquiv A hnormal hUsup H
        (Finsupp.single
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a) =
      Finsupp.single (Basis26.PureLeft.a7Index S H u) a := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv, LinearEquiv.trans_apply,
    Basis26.PureLeft.matchedA2_single A hnormal hUsup S H u a,
    Basis26.PureLeft.a7_single S H u a]

/-- The Lemma A.2, Lemma A.3 and A₇ change of coordinates sends the pure-left axis vector of `v` to
`S.a7PureLeftFullCoordinateMap H v`. -/
theorem FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    S.fullA7CoordinateEquiv A hnormal hUsup H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) =
      S.a7PureLeftFullCoordinateMap H v := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
  | add f g hf hg =>
      rw [map_add, map_add, hf, hg, map_add]
  | single u a =>
      have hleft :
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
              (Finsupp.single u a) =
            Finsupp.single
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a :=
        Finsupp.mapDomain_single
      rw [hleft,
        FinePartition.SevenBlockData.fullA7CoordinateEquiv_pureLeftAtom
          A hnormal hUsup S H u a,
        FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
      exact (Finsupp.mapDomain_single).symm

/-- The coordinate changes after Step 1 (the A₁₁ ambient shear, then the Lemma A.2, Lemma A.3 and A₇
changes) send the pure-left axis vector of `v` to `S.a7PureLeftFullCoordinateMap H v`. -/
theorem FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pureLeftAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) =
      S.a7PureLeftFullCoordinateMap H v := by
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup S H v]

/-- The Step-1 `y` and `z` shears followed by the post-Step-1 coordinate changes send the
pure-left axis vector of `v` to `S.a7PureLeftFullCoordinateMap H v`: the `y`/`z` clauses read
the Lemma A.2 projection, which a pure-left axis misses. It is stated separately from
`fullBasis26CoordinateEquiv_apply_pureLeftAxis` for use after the `p` clause has been applied. -/
theorem FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pureLeftAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    ((FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)).trans
        ((FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection S H)).trans
          (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H)))
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) =
      S.a7PureLeftFullCoordinateMap H v := by
  rw [LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis A S H v,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis S H v,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup S H v]

/-- The full basis-(26) change of coordinates sends the pure-left axis vector of `v` to
`S.a7PureLeftFullCoordinateMap H v`. -/
theorem FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pureLeftAxis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A) :
    S.fullBasis26CoordinateEquiv A hnormal hUsup H
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v) =
      S.a7PureLeftFullCoordinateMap H v := by
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis A H v,
    FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup S H v]

end Grassmann.Pseudorandom
