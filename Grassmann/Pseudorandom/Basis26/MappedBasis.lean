import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear
import Grassmann.Pseudorandom.FinePartition.Step1Y.PivotAbsorption
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption
import Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear

/-!
# Mapped basis (26) in the original ambient

Part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), the coordinates displayed at the start of §7.
This file composes the coordinate equivalences of §5.5 Step 1, of Lemma A.2, of Lemma A.3
(applied to the matched `p`/`q` bases), of the split of the family `A₇` in Step 2 and of the split
of `A₁₁` in Step 3, and then pulls the resulting quotient basis back through the first-three and
fourwise intersections (the rows `r` and `g` removed in §5.1). The construction does not use the
carried normal-form record, and it applies a coordinate change rather than reindexing the
form-(18) ambient basis.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

/-- Pull an arbitrary quotient basis back through a finite-dimensional kernel
and complete it by the canonical kernel basis. -/
noncomputable def Basis26.pullbackQuotientBasis
    {K : Type u} {E : Type v} {ι : Type w}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (N : Submodule K E) [Module.Finite K N]
    (b : Module.Basis ι K (E ⧸ N)) :
    Module.Basis (ι ⊕ Fin (Module.finrank K N)) K E := by
  let lift : ι → E := fun j =>
    ((submoduleQuotientFamilyLift (⊤ : Submodule K E) N b
      (by intro k; simp) j : (⊤ : Submodule K E)) : E)
  let kernel : Fin (Module.finrank K N) → E :=
    fun j => ((Module.finBasisOfFinrankEq K N rfl j : N) : E)
  have hlift : N.mkQ ∘ lift = b := by
    funext j
    exact submoduleQuotientFamilyLift_mkQ
      (⊤ : Submodule K E) N b (by intro k; simp) j
  have hliftLI : LinearIndependent K (N.mkQ ∘ lift) := by
    rw [hlift]
    exact b.linearIndependent
  have hliftSpan :
      (Submodule.span K (Set.range lift)).map N.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hlift]
    exact b.span_eq
  have hkernelLI : LinearIndependent K kernel := by
    dsimp [kernel]
    exact linearIndependent_submodule_basis_coe N
      (Module.finBasisOfFinrankEq K N rfl)
  have hkernelSpan : Submodule.span K (Set.range kernel) = N := by
    dsimp [kernel]
    exact span_submodule_basis_coe N (Module.finBasisOfFinrankEq K N rfl)
  exact NormalForm.PullbackBasis.quotientPullbackCompletionBasis N lift kernel
    hliftLI hliftSpan hkernelLI hkernelSpan

/-- The post-Step-1 basis-(26) refinements: perform the dimension-preserving
shear of the `A₁₁` split (Step 3), then pass to the Lemma A.2, Lemma A.3 and `A₇` coordinates. -/
noncomputable def FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (S.fullA7CoefficientIndex H →₀ F2) :=
  (FinePartition.A11.AmbientShear.fineA11AmbientShear A H).trans
    (S.fullA7CoordinateEquiv A hnormal hUsup H)

/-- The complete basis-(26) coefficient equivalence: first perform the
Step-1 `p`-pivot re-coordination, then the Step-1 Y-pivot re-coordination, then
the Step-1 Z-pivot re-coordination, then every post-Step-1 refinement.

`Φ_P` is **innermost** and that order is forced.  `Φ_P` reads the core `p`
block and writes into the pure-left (`u`) block; `Φ_Y` reads the Lemma A.2 projection
and writes into the core `p` block; `Φ_Z` reads the same projection and writes
into the core `q` block.  So `Φ_P` commutes with `Φ_Z` exactly, and `Φ_Y`
commutes with `Φ_Z` exactly
(`FinePartition.Step1.step1YAmbientShear_step1ZAmbientShear_comm`), but `Φ_P`
does **not** commute with `Φ_Y`: `N_P ∘ N_Y = pureLeftWrite ∘ step1PCorrection ∘
step1YSupportedCorrection ∘ a2Read` is nonzero in general.  Applying `Φ_P`
first is the order the semantic family
`Basis26.NormalForm.step1SemanticCoefficientEquiv` encodes, and it is
the order that keeps the Step-1 guarantees: `Φ_Y` and `Φ_Z` read only the Lemma A.2 data,
which `Φ_P` preserves (`FinePartition.Step1.a2Projection_step1AmbientShear`), while `Φ_P`'s
own guarantee — that the chosen A₈/A₁₀ row lifts become `u`-free — concerns
fourth-row kernel vectors, which `Φ_Y` and `Φ_Z` fix outright. -/
noncomputable def FinePartition.SevenBlockData.fullBasis26CoordinateEquiv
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) ≃ₗ[F2]
      (S.fullA7CoefficientIndex H →₀ F2) :=
  (FinePartition.Step1.step1AmbientShear A H).trans
    ((FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)).trans
      ((FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection S H)).trans
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H)))

/-- The mapped basis-(26) basis of the first-three quotient ambient. -/
noncomputable def FinePartition.SevenBlockData.basis26FirstThreeQuotientBasis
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis (S.fullA7CoefficientIndex H) F2
      (NormalForm.BlockCount.FirstThreeQuotientAmbient A) :=
  Module.Basis.ofRepr
    ((NormalForm.firstThreeBasis
      A hnormal hPairDis hUsup).repr.trans
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H))

/-- Pull the mapped basis-(26) basis through the first-three intersection into
the fourwise quotient ambient. -/
noncomputable def FinePartition.SevenBlockData.basis26FourwiseQuotientBasis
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis
      (S.fullA7CoefficientIndex H ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
      F2
      ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  Basis26.pullbackQuotientBasis
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
    (S.basis26FirstThreeQuotientBasis A hnormal hUsup H)

/-- The final mapped basis-(26) basis of the original generated ambient. -/
noncomputable def FinePartition.SevenBlockData.basis26OriginalAmbientBasis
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
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    Module.Basis
      ((S.fullA7CoefficientIndex H ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
      F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  Basis26.pullbackQuotientBasis
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A)
    (S.basis26FourwiseQuotientBasis A hnormal hUsup H)

/-- Existence of the mapped basis (26) for every positive normal form (`hnormal`): there are a
complement `U`, seven-block data `S` and a fine partition `H` together with a basis of the
original ambient `Fin (fourRowSpaceDim A) → F2` indexed by the basis-(26) coefficient index
followed by the two kernel blocks.  All complement, Lemma A.2, fine-partition, `A₇` and `A₁₁`
objects are constructed internally; the basis returned is `S.basis26OriginalAmbientBasis`, but
the statement records only its index type. -/
theorem Basis26.exists_mappedBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Nonempty
      (Σ' (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
          (hPairDis :
            Disjoint
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
                NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
          (S : FinePartition.SevenBlockData A hPairDis)
          (H :
            FinePartition.TriangularPartition
              (K := F2) (P := NormalForm.BlockCount.CoreP A)
              (Q := NormalForm.BlockCount.CoreQ A)
              (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
              (NormalForm.BlockCount.corePQBlock A hPairDis)),
        Module.Basis
          ((S.fullA7CoefficientIndex H ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
          F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) := by
  classical
  obtain ⟨U, _hUdis, hUsup, hPairDis, _n1, _n2, _n3, _n4, _n5, _n6, _n7,
      _coeffLift, _coeffKernel, _hEvalLI, _hEvalSpan⟩ :=
    NormalForm.Positive.positiveNormal_exists_originalPullbackData A hnormal
  obtain ⟨S⟩ :=
    FinePartition.exists_sevenBlockData A hPairDis
  obtain ⟨H⟩ := FinePartition.Wiring.exists_generalFinePartition A hPairDis
  exact ⟨⟨U, hPairDis, S, H,
    S.basis26OriginalAmbientBasis A hnormal hUsup H⟩⟩

end Grassmann.Pseudorandom
