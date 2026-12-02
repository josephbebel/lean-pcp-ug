import Grassmann.Pseudorandom.Eq30.FourthPsi.A2Coordinates

/-!
# The A₇ range coordinates of the fourth coefficient source

Here `A₇ = {z_k : k ∈ Ψ₇}` is the seventh family of basis (19). §5.5 Step 2 splits it along the
map `f : z_{Ψ₇} → p_{Δ₀}` into the range part `A₇a` (indices `Ψ₇a`, lifts of a basis of
`range f`) and the kernel part `A₇b` (indices `Ψ₇b`); the A₇ domain-range coordinates are the
`Ψ₇a` coordinates of the domain `z_{Ψ₇}`. The fourth coefficient source is the space of
form-(18) coefficient vectors of `rowspan(M₄)`.

The A₇ coefficient shear of basis (26) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion*, ECCC TR18-006) preserves the A₇ domain-range coordinates. This file
shows that these coordinates depend only on the seventh-block vector, are fixed by the `q`-side
simultaneous refinement (the same change of basis applied to `q_{Δ₀}`), vanish on the core
`σ(v, p, u, q, w)` term, on the `σ(y_{Φ₁,Φ₅})` tail and on the fourth-row kernel
`fourthA2Kernel` (the vectors with zero Lemma A.2 projection), and take Kronecker values on the
A₇ range rows (and zero on the A₇ kernel rows) of `a7GraphSplitMap`. They are used for the
fourth-row `Z0` readout, where `Z0` is the live block of `z_{Ψ₇a}` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The A₇ coefficient shear's range-side domain coordinate depends only on
the original seventh-block vector, not on the paired `Delta0` correction. -/
theorem FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (z : Fin S.n7 →₀ F2) (delta : H.delta0 →₀ F2)
    (range : Fin (S.a7RangeRank H)) :
    S.a7CoefficientCoordinateEquiv H (z, delta)
        (Sum.inl (Sum.inl range)) =
      S.a7DomainCoordinateEquiv H z (Sum.inl range) := by
  let domainRange : S.a7DomainIndex H :=
    @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
  let coefficientRange : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
  change S.a7CoefficientCoordinateEquiv H (z, delta) coefficientRange =
    S.a7DomainCoordinateEquiv H z domainRange
  have hsplit : (z, delta) = (z, 0) + (0, delta) := by
    ext <;> simp
  rw [hsplit, map_add, Finsupp.add_apply]
  rw [S.a7CoefficientCoordinates_domain H]
  rw [S.a7CoefficientCoordinates_delta0 H]
  have hleft :
      (Finsupp.mapDomain
          (fun k => (Sum.inl k : S.a7CoefficientIndex H))
          (S.a7DomainCoordinateEquiv H z))
          coefficientRange =
        S.a7DomainCoordinateEquiv H z domainRange := by
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  have hright :
      S.a7Delta0Coordinates H delta
          coefficientRange = 0 := by
    unfold FinePartition.SevenBlockData.a7Delta0Coordinates
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    change
      (@Sum.inr (S.a7DomainIndex H) (S.a7CodomainIndex H) j) =
        (@Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange)
      at hj
    exact Sum.inr_ne_inl hj
  change
    (Finsupp.mapDomain
        (fun k => (Sum.inl k : S.a7CoefficientIndex H))
        (S.a7DomainCoordinateEquiv H z))
          coefficientRange +
      S.a7Delta0Coordinates H delta
          coefficientRange =
        S.a7DomainCoordinateEquiv H z domainRange
  rw [hleft, hright, add_zero]

/-- The `q`-side simultaneous refinement fixes every A₇-range coordinate. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_a7Range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (coordinates : S.fullA7CoefficientIndex H →₀ F2)
    (range : Fin (S.a7RangeRank H)) :
    S.fullA7SimultaneousCoordinateEquiv H coordinates
        (Sum.inr (Sum.inl (Sum.inl range))) =
      coordinates (Sum.inr (Sum.inl (Sum.inl range))) := by
  let domainRange : S.a7DomainIndex H :=
    @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
  let coefficientRange : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
  let fullRange : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientRange
  let simultaneousRange : S.fullA7SimultaneousCoefficientIndex H :=
    @Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
      (S.a7CoefficientIndex H) coefficientRange
  change S.fullA7SimultaneousCoordinateEquiv H coordinates simultaneousRange =
    coordinates fullRange
  unfold FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv
    Basis26.refineLeftFinsuppEquiv
  simp only [LinearEquiv.trans_apply]
  change
    (Finsupp.sumFinsuppLEquivProdFinsupp F2 coordinates).2
        coefficientRange =
      coordinates fullRange
  rw [Finsupp.snd_sumFinsuppLEquivProdFinsupp]

/-- The form-(18) core `σ(v, p, u, q, w)` term of a Lemma A.2 lift has zero A₇ domain-range
coordinate. -/
theorem Basis26.FourthRow.a2SigmaCoordinates_apply_a7Range
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index) (range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.a2SigmaCoordinates A S H j
        (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
  let domainRange : S.a7DomainIndex H :=
    @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
  let coefficientRange : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
  let fullRange : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientRange
  let simultaneousRange : S.fullA7SimultaneousCoefficientIndex H :=
    @Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
      (S.a7CoefficientIndex H) coefficientRange
  unfold Basis26.FourthRow.a2SigmaCoordinates
  change S.fullA7SimultaneousCoordinateEquiv H
      (S.a7MatchedCoordinateEquiv H
        (Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
            A H (Basis26.FourthRow.a2CoreSigma A S H j))))
      simultaneousRange = 0
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_a7Range H]
  change S.a7MatchedCoordinateEquiv H
      (Finsupp.mapDomain Sum.inl
        (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv
          A H (Basis26.FourthRow.a2CoreSigma A S H j)))
      fullRange = 0
  unfold FinePartition.SevenBlockData.a7MatchedCoordinateEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  change S.a7CoefficientCoordinateEquiv H _ coefficientRange = 0
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_range]
  have hzero :
      S.a7DomainCoordinateEquiv H 0 domainRange = 0 := by
    rw [map_zero]
    rfl
  rw [← hzero]
  apply congrArg (fun z => S.a7DomainCoordinateEquiv H z domainRange)
  ext k
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨index, hindex⟩
  change Sum.inl index = Sum.inr (Sum.inr k) at hindex
  cases hindex

/-- **The `σ(y_{Φ₁,Φ₅})` tail has zero A₇ domain-range coordinate.** As for its `Ψ₇`
coordinate (`a2SigmaYTailCoordinates_apply_psi`), the tail is a pure `y` vector while `Δ₀'` is a
`p` coordinate. (Its clean-coordinate readout `a2SigmaYTailCoordinates_apply_clean` is in
general nonzero.) -/
theorem Basis26.FourthRow.a2SigmaYTailCoordinates_apply_a7Range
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
    (j : S.a2Index) (range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup j
        (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
  let domainRange : S.a7DomainIndex H :=
    @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
  let coefficientRange : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
  let fullRange : S.fullA7CoefficientIndex H :=
    @Sum.inr (S.a7CoefficientRestIndex H) (S.a7CoefficientIndex H)
      coefficientRange
  let simultaneousRange : S.fullA7SimultaneousCoefficientIndex H :=
    @Sum.inr (S.a7SimultaneousCoefficientRestIndex H)
      (S.a7CoefficientIndex H) coefficientRange
  unfold Basis26.FourthRow.a2SigmaYTailCoordinates
  change S.fullA7SimultaneousCoordinateEquiv H
      (S.a7MatchedCoordinateEquiv H
        (Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j)))
      simultaneousRange = 0
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_a7Range H]
  change S.a7MatchedCoordinateEquiv H
      (Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j))
      fullRange = 0
  unfold FinePartition.SevenBlockData.a7MatchedCoordinateEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  change S.a7CoefficientCoordinateEquiv H _ coefficientRange = 0
  rw [FinePartition.SevenBlockData.a7CoefficientCoordinateEquiv_apply_range]
  have hzero :
      S.a7DomainCoordinateEquiv H 0 domainRange = 0 := by
    rw [map_zero]
    rfl
  rw [← hzero]
  apply congrArg (fun z => S.a7DomainCoordinateEquiv H z domainRange)
  ext k
  show
    (Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j))
      ((Sum.inr (Sum.inr k)) :
        FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H) =
      (0 : Fin S.n7 →₀ F2) k
  rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
  exact Basis26.FourthRow.a2SigmaYTail_apply_seventh A hnormal hUsup S j k

/-- The A₇ range row `a7RangeVector H row` has coordinate `1` at the domain-range index `row` and
`0` at every other domain-range index under `a7GraphSplitMap`. -/
theorem Basis26.FourthRow.a7GraphSplitMap_rangeCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (row range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.a7GraphSplitMap A S H (S.a7RangeVector H row)
        (Sum.inl (Sum.inl range)) =
      if row = range then 1 else 0 := by
  classical
  calc
    _ = Basis26.FourthRow.a7GraphSplitMap A S H
          (S.a7DomainSplitBasis H (Sum.inl row))
          (Sum.inl (Sum.inl range)) := by
      exact congrArg
        (fun z =>
          Basis26.FourthRow.a7GraphSplitMap A S H z
            (Sum.inl (Sum.inl range)))
        (S.a7DomainSplitBasis_apply_range H row).symm
    _ = Basis26.FourthRow.a7GraphCoordinate A S H (Sum.inl row)
          (Sum.inl (Sum.inl range)) := by
      let domainRange : S.a7DomainIndex H :=
        @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
      let coefficientRange : S.a7CoefficientIndex H :=
        @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
      unfold Basis26.FourthRow.a7GraphSplitMap
      change
        (((S.a7DomainSplitBasis H).constr F2)
            (fun j => Basis26.FourthRow.a7GraphCoordinate A S H j)
            (S.a7DomainSplitBasis H (Sum.inl row))) coefficientRange =
          Basis26.FourthRow.a7GraphCoordinate A S H (Sum.inl row)
            coefficientRange
      exact congrArg
        (fun coordinates : S.a7CoefficientIndex H →₀ F2 =>
          coordinates coefficientRange)
        (Module.Basis.constr_basis (S.a7DomainSplitBasis H) F2
          (fun j => Basis26.FourthRow.a7GraphCoordinate A S H j)
          (Sum.inl row))
    _ = _ := by
      let target : S.a7CoefficientIndex H :=
        Sum.inl (Sum.inl range : S.a7DomainIndex H)
      change
        (Finsupp.single
            (Sum.inl (Sum.inl row : S.a7DomainIndex H)) 1 :
            S.a7CoefficientIndex H →₀ F2) target +
          (Finsupp.single
            (Sum.inr (Sum.inl row : S.a7CodomainIndex H)) 1 :
            S.a7CoefficientIndex H →₀ F2) target =
            if row = range then 1 else 0
      have hfirst :
          (Finsupp.single
              (Sum.inl (Sum.inl row : S.a7DomainIndex H)) 1 :
              S.a7CoefficientIndex H →₀ F2) target =
            if row = range then 1 else 0 := by
        by_cases hrow : row = range
        · subst range
          dsimp only [target]
          exact
            (Finsupp.single_eq_same
              (a :=
                (Sum.inl (Sum.inl row : S.a7DomainIndex H) :
                  S.a7CoefficientIndex H))
              (b := (1 : F2))).trans (ite_eq_left rfl).symm
        · have hindex :
            (Sum.inl (Sum.inl row : S.a7DomainIndex H) :
              S.a7CoefficientIndex H) ≠
              target := by
            intro h
            exact hrow (Sum.inl.inj (Sum.inl.inj h))
          exact
            (Finsupp.single_eq_of_ne
              (a :=
                (Sum.inl (Sum.inl row : S.a7DomainIndex H) :
                  S.a7CoefficientIndex H))
              (a' := target) (b := (1 : F2))
              (Ne.symm hindex)).trans (ite_eq_right hrow).symm
      have hsecond :
          (Finsupp.single
              (Sum.inr (Sum.inl row : S.a7CodomainIndex H)) 1 :
              S.a7CoefficientIndex H →₀ F2) target = 0 := by
        have hne :
            target ≠
              (Sum.inr (Sum.inl row : S.a7CodomainIndex H) :
                S.a7CoefficientIndex H) := by
          intro h
          dsimp only [target] at h
          cases h
        exact Finsupp.single_eq_of_ne
          (a :=
            (Sum.inr (Sum.inl row : S.a7CodomainIndex H) :
              S.a7CoefficientIndex H))
          (a' := target) (b := (1 : F2)) hne
      exact (congrArg₂ (fun u v : F2 => u + v) hfirst hsecond).trans
        (add_zero _)

/-- Every A₇ kernel row has zero domain-range coordinates under `a7GraphSplitMap`. -/
theorem Basis26.FourthRow.a7GraphSplitMap_kernel_rangeCoordinate
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (psi : Fin (S.a7KernelRank H)) (range : Fin (S.a7RangeRank H)) :
    Basis26.FourthRow.a7GraphSplitMap A S H (S.a7KernelVector H psi)
        (Sum.inl (Sum.inl range)) = 0 := by
  classical
  calc
    _ = Basis26.FourthRow.a7GraphSplitMap A S H
          (S.a7DomainSplitBasis H (Sum.inr psi))
          (Sum.inl (Sum.inl range)) := by
      exact congrArg
        (fun z =>
          Basis26.FourthRow.a7GraphSplitMap A S H z
            (Sum.inl (Sum.inl range)))
        (S.a7DomainSplitBasis_apply_kernel H psi).symm
    _ = Basis26.FourthRow.a7GraphCoordinate A S H (Sum.inr psi)
          (Sum.inl (Sum.inl range)) := by
      let domainRange : S.a7DomainIndex H :=
        @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
      let coefficientRange : S.a7CoefficientIndex H :=
        @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
      unfold Basis26.FourthRow.a7GraphSplitMap
      change
        (((S.a7DomainSplitBasis H).constr F2)
            (fun j => Basis26.FourthRow.a7GraphCoordinate A S H j)
            (S.a7DomainSplitBasis H (Sum.inr psi))) coefficientRange =
          Basis26.FourthRow.a7GraphCoordinate A S H (Sum.inr psi)
            coefficientRange
      exact congrArg
        (fun coordinates : S.a7CoefficientIndex H →₀ F2 =>
          coordinates coefficientRange)
        (Module.Basis.constr_basis (S.a7DomainSplitBasis H) F2
          (fun j => Basis26.FourthRow.a7GraphCoordinate A S H j)
          (Sum.inr psi))
    _ = 0 := by
      change
        (Finsupp.single (Sum.inl (Sum.inr psi)) 1 :
          S.a7CoefficientIndex H →₀ F2) (Sum.inl (Sum.inl range)) = 0
      have hne :
          (Sum.inl (Sum.inr psi) : S.a7CoefficientIndex H) ≠
            Sum.inl (Sum.inl range) := by
        intro h
        have h' := Sum.inl.inj h
        cases h'
      exact Finsupp.single_eq_of_ne
        (a := (Sum.inl (Sum.inr psi) : S.a7CoefficientIndex H))
        (a' := Sum.inl (Sum.inl range)) (b := (1 : F2)) (Ne.symm hne)

/-- Every vector of the fourth-row kernel `fourthA2Kernel` has zero A₇ domain-range coordinate
in the full A₇ coordinates (before the Step 3 change of the `A₁₁` coordinates). -/
theorem FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_fourthKernel_a7Range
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
    (coefficient : NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (range : Fin (S.a7RangeRank H)) :
    S.fullA7CoordinateEquiv A hnormal hUsup H
        ((coefficient :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2)
        (Sum.inr (Sum.inl (Sum.inl range))) = 0 := by
  let domainRange : S.a7DomainIndex H :=
    @Sum.inl (Fin (S.a7RangeRank H)) (Fin (S.a7KernelRank H)) range
  let coefficientRange : S.a7CoefficientIndex H :=
    @Sum.inl (S.a7DomainIndex H) (S.a7CodomainIndex H) domainRange
  let core :=
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
        ((coefficient :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2))
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H →₀ F2 :=
    Finsupp.mapDomain Sum.inl core
  have hmatched :
      S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
          ((coefficient :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
              A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
              A U →₀ F2) =
        matched := by
    exact S.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel
      A hnormal hUsup H coefficient
  let separated :=
    Finsupp.equivMapDomain (S.separateA7CoefficientIndexEquiv H) matched
  let pair :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2
      (Finsupp.sumFinsuppLEquivProdFinsupp F2 separated).2)
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply, hmatched]
  change S.a7CoefficientCoordinateEquiv H pair coefficientRange = 0
  rw [S.a7CoefficientCoordinateEquiv_apply_range]
  have hz : pair.1 = 0 := by
    ext j
    change separated (Sum.inr (Sum.inl j)) = 0
    unfold separated
    rw [Finsupp.equivMapDomain_apply]
    have hinverse :
        (S.separateA7CoefficientIndexEquiv H).symm
            (Sum.inr (Sum.inl j)) =
          Sum.inr (Sum.inr j) := rfl
    rw [hinverse]
    unfold matched
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    cases hk
  rw [hz, map_zero]
  rfl

end Grassmann.Pseudorandom
