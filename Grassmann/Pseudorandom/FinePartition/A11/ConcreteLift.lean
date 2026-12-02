import Grassmann.Pseudorandom.FinePartition.Core.PQLift

/-!
# Coefficient lifts of the A₁₁ rows

Part of Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). Lemma A.3 (`FinePartition.TriangularPartition`) puts a
subspace of the core `P × Q` coordinates (the matched `p`, `q` variables of form (18)) into
triangular normal form; its family A₁₁ = {q_j : j ∈ Ω₂} becomes, in the basis (19) of
`rowspan(M₄)`, the family A₁₁ = {q_j + σ(v,u,w) : j ∈ Ω₂} of Lemma 5.3. Those rows lie in the
image, under the simultaneous core `p,q` projection, of `fourthA2Kernel`: the coefficient
vectors of `rowspan(M₄)` (the fourth row) left after removing the blocks A₁,…,A₇ of Lemma A.2.
This file chooses preimages of the A₁₁ rows in that kernel (`fineA11CoefficientLift`), records
that they project to `0` on the `p` side and to the matched `q` basis vectors on the `q` side,
proves them linearly independent, and spans with them the subspace `fineA11Submodule` of
dimension `|Ω₂|` on which Step 3 acts.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Each A₁₁ basis row `H.wBasis (Sum.inr j)` is the core `p,q` projection of some vector of
`fourthA2Kernel`, the fourth-row coefficient vectors left after removing the Lemma A.2 blocks. -/
theorem FinePartition.A11.ConcreteLift.fineA11CoefficientLift_exists
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) :
    ∃ x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      x ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis ∧
        NormalForm.BlockCount.corePQProjOnFourth A hPairDis x =
          H.wBasis (Sum.inr j) := by
  exact (H.wBasis (Sum.inr j)).2

/-- A chosen preimage in `fourthA2Kernel` of the A₁₁ row indexed by `j : Ω₂`. -/
noncomputable def FinePartition.A11.ConcreteLift.fineA11CoefficientLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) : NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
  FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr j)

/-- The chosen A₁₁ lift projects to its basis row `H.wBasis (Sum.inr j)`. -/
theorem FinePartition.A11.ConcreteLift.corePQProjOnFineA11CoefficientLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) :
    FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
        (FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j) =
      H.wBasis (Sum.inr j) := by
  exact FinePartition.CorePQLift.corePQProjOnFineCorePQLift A H (Sum.inr j)

/-- Every lifted A₁₁ row has zero core-`p` coordinate. -/
theorem FinePartition.A11.ConcreteLift.fineA11CoefficientLift_coreP_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) :
    (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j)).1 = 0 := by
  rw [FinePartition.A11.ConcreteLift.corePQProjOnFineA11CoefficientLift]
  exact H.a11_fst j

/-- Every lifted A₁₁ row has core-`q` coordinate the matched basis vector `q_j`, `j ∈ Ω₂`. -/
theorem FinePartition.A11.ConcreteLift.fineA11CoefficientLift_coreQ_eq_basis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) :
    (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j)).2 =
        H.qBasis (H.partition.symm (Sum.inr j)) := by
  rw [FinePartition.A11.ConcreteLift.corePQProjOnFineA11CoefficientLift]
  exact H.a11_snd j

/-- The lifted A₁₁ rows are linearly independent in `fourthA2Kernel`. -/
theorem FinePartition.A11.ConcreteLift.fineA11CoefficientLift_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    LinearIndependent F2 (FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.corePQBlock A hPairDis) :=
    Submodule.addCommGroup _
  apply LinearIndependent.of_comp
    (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis)
  have hrows : LinearIndependent F2
      (fun j : H.omega2 =>
        ((H.wBasis (Sum.inr j) : NormalForm.BlockCount.corePQBlock A hPairDis) :
          NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)) := by
    have hsub : LinearIndependent F2
        (fun j : H.omega2 => H.wBasis (Sum.inr j)) :=
      H.wBasis.linearIndependent.comp _ Sum.inr_injective
    simpa [Function.comp_def] using
      LinearIndependent.map (R := F2) (v := fun j : H.omega2 => H.wBasis (Sum.inr j))
        hsub (f := (NormalForm.BlockCount.corePQBlock A hPairDis).subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  rw [show
      (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis) ∘
          FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H =
        fun j : H.omega2 =>
          ((H.wBasis (Sum.inr j) : NormalForm.BlockCount.corePQBlock A hPairDis) :
            NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A) by
    funext j
    exact FinePartition.A11.ConcreteLift.corePQProjOnFineA11CoefficientLift A H j]
  exact hrows

/-- One lifted A₁₁ row as a vector of the full form-(18) coefficient space. -/
noncomputable def FinePartition.A11.ConcreteLift.fineA11FullCoefficient
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2 :=
  ((FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j :
      NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)

/-- The lifted A₁₁ rows `fineA11FullCoefficient` are linearly independent. -/
theorem FinePartition.A11.ConcreteLift.fineA11FullCoefficient_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    LinearIndependent F2 (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  have hlift := FinePartition.A11.ConcreteLift.fineA11CoefficientLift_linearIndependent A H
  have hkernelAmbient : LinearIndependent F2
      (fun j : H.omega2 =>
        ((FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j :
            NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)) := by
    simpa [Function.comp_def] using
      LinearIndependent.map (R := F2)
        (v := FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H) hlift
        (f := (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype) (by
          rw [Submodule.ker_subtype]
          exact disjoint_bot_right)
  change LinearIndependent F2 (fun j : H.omega2 =>
    (((FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j :
        NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
        NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))
  exact LinearIndependent.map (R := F2) (v := fun j : H.omega2 =>
      ((FinePartition.A11.ConcreteLift.fineA11CoefficientLift A H j :
          NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis))
      hkernelAmbient
      (f := (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis).subtype) (by
        rw [Submodule.ker_subtype]
        exact disjoint_bot_right)

/--
The A₁₁ row `j` as a pair: its pure-left `u`-coordinates (`pureLeftProj` of its coefficient
vector) together with the full coefficient vector `fineA11FullCoefficient`. This is the form in
which Step 3 of §5.5 shears the A₁₁ rows.
-/
noncomputable def FinePartition.A11.ConcreteLift.fineA11PairFamily
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : H.omega2) :
    FinePartition.FourthRowRank.PureLeftCoeff A ×
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (FinePartition.FourthRowRank.pureLeftProj A U
      (FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H j),
    FinePartition.A11.ConcreteLift.fineA11FullCoefficient A H j)

/-- The pairs `fineA11PairFamily` are linearly independent. -/
theorem FinePartition.A11.ConcreteLift.fineA11PairFamily_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    LinearIndependent F2 (FinePartition.A11.ConcreteLift.fineA11PairFamily A H) := by
  apply LinearIndependent.of_comp (LinearMap.snd F2 _ _)
  simpa [FinePartition.A11.ConcreteLift.fineA11PairFamily, Function.comp_def] using
    FinePartition.A11.ConcreteLift.fineA11FullCoefficient_linearIndependent A H

/-- The span of `fineA11PairFamily`: the A₁₁ subspace before the shear of Step 3. -/
noncomputable def FinePartition.A11.ConcreteLift.fineA11Submodule
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Submodule F2
      (FinePartition.FourthRowRank.PureLeftCoeff A ×
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)) :=
  Submodule.span F2 (Set.range (FinePartition.A11.ConcreteLift.fineA11PairFamily A H))

/-- The family `fineA11PairFamily`, indexed by `Ω₂`, as a basis of `fineA11Submodule`. -/
@[irreducible]
noncomputable def FinePartition.A11.ConcreteLift.fineA11Basis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis H.omega2 F2 (FinePartition.A11.ConcreteLift.fineA11Submodule A H) := by
  rw [FinePartition.A11.ConcreteLift.fineA11Submodule]
  exact linearIndependentSpanBasis (FinePartition.A11.ConcreteLift.fineA11PairFamily A H)
    (FinePartition.A11.ConcreteLift.fineA11PairFamily_linearIndependent A H)

/-- `fineA11Submodule` is finite-dimensional, via its `Ω₂` basis. -/
instance FinePartition.A11.ConcreteLift.fineA11Submodule_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Finite F2 (FinePartition.A11.ConcreteLift.fineA11Submodule A H) :=
  Module.Finite.of_basis (FinePartition.A11.ConcreteLift.fineA11Basis A H)

/-- The range of `a11Projection` (the `u`-coordinate projection) on `fineA11Submodule` is
finite-dimensional. -/
instance FinePartition.A11.ConcreteLift.fineA11ProjectionRange_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Finite F2
      (LinearMap.range
        (FinePartition.GraphSplits.a11Projection (FinePartition.A11.ConcreteLift.fineA11Submodule A H))) :=
  Submodule.finiteDimensional_of_le le_top

/-- The kernel of `a11Projection` on `fineA11Submodule` is finite-dimensional. -/
instance FinePartition.A11.ConcreteLift.fineA11ProjectionKernel_moduleFinite
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Finite F2
      (LinearMap.ker
        (FinePartition.GraphSplits.a11Projection (FinePartition.A11.ConcreteLift.fineA11Submodule A H))) := by
  let C := FinePartition.A11.ConcreteLift.fineA11Submodule A H
  have : Module.Finite F2 C := FinePartition.A11.ConcreteLift.fineA11Submodule_moduleFinite A H
  exact Submodule.finiteDimensional_of_le
    (K := F2) (V := C)
    (S₁ := LinearMap.ker (FinePartition.GraphSplits.a11Projection C))
    (S₂ := ⊤) le_top

/-- Every vector of `fineA11Submodule` has first component equal to `pureLeftProj` of its
second component. -/
theorem FinePartition.A11.ConcreteLift.fineA11Submodule_fst_eq_pureLeftProj_snd
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : FinePartition.A11.ConcreteLift.fineA11Submodule A H) :
    (x : FinePartition.FourthRowRank.PureLeftCoeff A ×
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).1 =
        FinePartition.FourthRowRank.pureLeftProj A U
          (x : FinePartition.FourthRowRank.PureLeftCoeff A ×
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).2 := by
  let error :
      (FinePartition.FourthRowRank.PureLeftCoeff A ×
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))
        →ₗ[F2] FinePartition.FourthRowRank.PureLeftCoeff A :=
    LinearMap.fst F2 _ _ -
      (FinePartition.FourthRowRank.pureLeftProj A U).comp (LinearMap.snd F2 _ _)
  have hle : FinePartition.A11.ConcreteLift.fineA11Submodule A H ≤ LinearMap.ker error := by
    rw [FinePartition.A11.ConcreteLift.fineA11Submodule]
    apply Submodule.span_le.mpr
    rintro y ⟨j, rfl⟩
    simp [error, FinePartition.A11.ConcreteLift.fineA11PairFamily]
  have hx := hle x.2
  change (x : FinePartition.FourthRowRank.PureLeftCoeff A ×
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).1 -
        FinePartition.FourthRowRank.pureLeftProj A U
          (x : FinePartition.FourthRowRank.PureLeftCoeff A ×
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).2 = 0 at hx
  exact sub_eq_zero.mp hx

/-- `fineA11Submodule` has dimension `|Ω₂|`. -/
theorem FinePartition.A11.ConcreteLift.fineA11Submodule_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.finrank F2 (FinePartition.A11.ConcreteLift.fineA11Submodule A H) =
      Fintype.card H.omega2 := by
  rw [FinePartition.A11.ConcreteLift.fineA11Submodule]
  exact finrank_span_eq_card
    (FinePartition.A11.ConcreteLift.fineA11PairFamily_linearIndependent A H)

end Grassmann.Pseudorandom
