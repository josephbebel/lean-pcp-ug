import Grassmann.Pseudorandom.FinePartition.Wiring

/-!
# Fourth-row rank bounds

Rank counts used for `Term₂` of equation (30) (Lemma 7.3, §7) of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006); "fourth
row" means the matrix `M₄`.  The vectors of `rowspan(M₄)` (in form-(18) coordinates) with no
`a, y, z` component form the kernel
`fourthA2Kernel` of the projection onto the coordinates of Lemma A.2, i.e. what is left after
the seven Lemma A.2 blocks `A₁ … A₇` of basis (19).  The file counts the non-`Δ₀` indices
`Δ₁, Δ_{[2:m]}, Ω₁, Ω₂` of a Lemma A.3 triangular partition of the mixed `p,q` part of that
kernel (the families `A₈ … A₁₁`), defines the count `|Γ|` of the `A₁₂` pure-left pivots `u_i`
and its complement `|Γ̄|`, and shows that these counts fit inside the dimension of
`fourthA2Kernel`
(`fineNonDelta_add_fourthGamma_le_fourthA2Kernel_finrank`) and hence inside the number `i` of
rows of each matrix (`sharedEq29A7_fourthRankFit`).
-/

namespace Grassmann.Pseudorandom

open Boolean

noncomputable section

/-- The total size of the fourteen blocks in the exponent `d₂` of Lemma 7.3 (the bound on
`Term₂`), each counted once: `r24, Δtail, Ω₁, Ω₂, Γ, ψ₇ᵇ, σ₁, σ₂, σ₃, σ₄, φ₅, φ₆, ψ₇ᵃ, Δ₁`. -/
def FinePartition.FourthRowRank.termTwoRankBlockCount
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a delta1 : ℕ) : ℕ :=
  (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
    ((sigma1 + sigma3 + phi5 + psi7a) +
      (sigma2 + sigma4 + phi6 + delta1))

/-- The rank fit for Lemma 7.3 at the block sizes `H`: the total size
`termTwoRankBlockCount` of the blocks of `d₂` is at most `i`, the number of rows of each
`M_s`. -/
def FinePartition.FourthRowRank.termTwoRankBlocksFit
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (H : NormalForm.Blocks A) : Prop :=
  FinePartition.FourthRowRank.termTwoRankBlockCount H.r24 H.deltaTail H.omega1 H.omega2
    H.gamma H.psi7b H.sigma1 H.sigma2 H.sigma3 H.sigma4 H.phi5 H.phi6
    H.psi7a H.delta1 ≤ i

/-- The number of non-`Δ₀` indices of a Lemma A.3 triangular partition of the mixed `p,q`
block `corePQBlock`: `|Δ₁| + |Δtail| + |Ω₁| + |Ω₂|`. -/
def FinePartition.FourthRowRank.fineNonDeltaCount
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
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
        (NormalForm.BlockCount.corePQBlock A hPairDis)) : ℕ :=
  Fintype.card H.delta1 + Fintype.card H.deltaTail + Fintype.card H.omega1 +
    Fintype.card H.omega2

/-- The non-`Δ₀` index count is at most the dimension of the mixed `p,q` block `corePQBlock`,
whose basis consists of these indices plus one more A₁₁ copy of `Ω₂`. -/
theorem FinePartition.FourthRowRank.fineNonDeltaCount_le_corePQBlock_finrank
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
    FinePartition.FourthRowRank.fineNonDeltaCount H ≤
      Module.finrank F2 (NormalForm.BlockCount.corePQBlock A hPairDis) := by
  classical
  have hW := Module.finrank_eq_card_basis H.wBasis
  simp only [Fintype.card_sum] at hW ⊢
  unfold FinePartition.FourthRowRank.fineNonDeltaCount
  omega

/-- The non-`Δ₀` index count is at most the dimension of the kernel `fourthA2Kernel` of the
projection of the `M₄` coefficients onto the Lemma A.2 coordinates `a, y, z`. -/
theorem FinePartition.FourthRowRank.fineNonDeltaCount_le_fourthA2Kernel_finrank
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
    FinePartition.FourthRowRank.fineNonDeltaCount H ≤
      Module.finrank F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  calc
    FinePartition.FourthRowRank.fineNonDeltaCount H ≤
        Module.finrank F2 (NormalForm.BlockCount.corePQBlock A hPairDis) :=
      FinePartition.FourthRowRank.fineNonDeltaCount_le_corePQBlock_finrank A H
    _ ≤ Module.finrank F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
      rw [NormalForm.BlockCount.corePQBlock]
      exact Submodule.finrank_map_le _ _

/-- The coefficient space on the pure-left `u` block of the generated
form-(18) coordinates. -/
abbrev FinePartition.FourthRowRank.PureLeftCoeff
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A →₀ F2

/-- Inclusion of a pure-left `u` coordinate into the full generated form-(18)
variable index. -/
def FinePartition.FourthRowRank.pureLeftVariableIncl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U :=
  NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U

theorem FinePartition.FourthRowRank.pureLeftVariableIncl_injective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Function.Injective (FinePartition.FourthRowRank.pureLeftVariableIncl A U) := by
  intro a b hab
  simpa [FinePartition.FourthRowRank.pureLeftVariableIncl,
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] using hab

/-- Pure-left `u`-coordinate readout from the full generated form-(18)
coefficient space. -/
def FinePartition.FourthRowRank.pureLeftProj
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
  Finsupp.lcomapDomain
    (FinePartition.FourthRowRank.pureLeftVariableIncl A U)
    (FinePartition.FourthRowRank.pureLeftVariableIncl_injective A U)

/-- The mixed `p,q` projection `corePQProjOnFourth` restricted to the kernel `fourthA2Kernel`. -/
def FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A :=
  (NormalForm.BlockCount.corePQProjOnFourth A hPairDis).comp
    (NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype

/-- The fourth-row kernel remaining after its mixed `p,q` block has been
removed.  The A₁₂ pure-left pivots are selected from this subspace. -/
def FinePartition.FourthRowRank.fourthAfterPQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Submodule F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
  LinearMap.ker (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis)

/-- Pure-left readout on the fourth-row residual after the Lemma A.2 blocks and the mixed `p,q`
pivots have been removed. -/
def FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    FinePartition.FourthRowRank.fourthAfterPQ A hPairDis →ₗ[F2]
      FinePartition.FourthRowRank.PureLeftCoeff A :=
  (FinePartition.FourthRowRank.pureLeftProj A U).comp
    ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype.comp
      ((NormalForm.BlockCount.fourthA2Kernel A hPairDis).subtype.comp
        (FinePartition.FourthRowRank.fourthAfterPQ A hPairDis).subtype))

/-- The paper's A₁₂ count `|Γ|`: the rank of the pure-left projection remaining
after the seven Lemma A.2 blocks and the mixed `p,q` pivots. -/
noncomputable def FinePartition.FourthRowRank.fourthGamma
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) : ℕ :=
  Module.finrank F2
    (LinearMap.range (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis))

/-- The complementary pure-left count `|Γ̄|`: the dimension of a chosen complement
(`a7GraphCodomainComplement`) of the `A₁₂` projection range in the full pure-left coordinate
space. -/
noncomputable def FinePartition.FourthRowRank.fourthGammaBar
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) : ℕ :=
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  Module.finrank F2
    (FinePartition.PQ.a7GraphCodomainComplement (K := F2)
      (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis))

/-- A bijection between the pure-left coordinate index and `Fin |Γ| ⊕ Fin |Γ̄|`, obtained from
the cardinality identity `|u| = |Γ| + |Γ̄|` (it is not a split of the `u` coordinates
themselves). -/
noncomputable def FinePartition.FourthRowRank.fourthGammaSplitEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ≃
      (Fin (FinePartition.FourthRowRank.fourthGamma A hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) := by
  letI : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  letI : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
    Submodule.addCommGroup _
  let f := FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
  have hcard :
      Fintype.card (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) =
        FinePartition.FourthRowRank.fourthGamma A hPairDis +
          FinePartition.FourthRowRank.fourthGammaBar A hPairDis := by
    have hdim := FinePartition.PQ.finrank_codomain_eq_range_add_complement (K := F2) f
    simpa [f, FinePartition.FourthRowRank.fourthGamma, FinePartition.FourthRowRank.fourthGammaBar,
      Module.finrank_finsupp] using hdim
  exact (Fintype.equivFin _).trans ((finCongr hcard).trans finSumFinEquiv.symm)

/-- The non-`Δ₀` count of the `A₈`–`A₁₁` blocks plus the `A₁₂` count `|Γ|` is at most the
dimension of the kernel `fourthA2Kernel` (rank–nullity for the mixed `p,q` projection). -/
theorem FinePartition.FourthRowRank.fineNonDelta_add_fourthGamma_le_fourthA2Kernel_finrank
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
    FinePartition.FourthRowRank.fineNonDeltaCount H + FinePartition.FourthRowRank.fourthGamma A hPairDis ≤
      Module.finrank F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  let fPQ := FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
  let fU := FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
  have hFine :
      FinePartition.FourthRowRank.fineNonDeltaCount H ≤
        Module.finrank F2 (LinearMap.range fPQ) := by
    have hBlock :
        NormalForm.BlockCount.corePQBlock A hPairDis = LinearMap.range fPQ := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨v.1, v.2, rfl⟩
    rw [← hBlock]
    exact FinePartition.FourthRowRank.fineNonDeltaCount_le_corePQBlock_finrank A H
  have hGamma :
      FinePartition.FourthRowRank.fourthGamma A hPairDis ≤
        Module.finrank F2 (LinearMap.ker fPQ) := by
    change Module.finrank F2 (LinearMap.range fU) ≤
      Module.finrank F2 (LinearMap.ker fPQ)
    exact LinearMap.finrank_range_le fU
  have hRankNullity := LinearMap.finrank_range_add_finrank_ker (K := F2) fPQ
  omega

/-- `|Γ| + |Γ̄|` equals the number `pureLeftCount` of pure-left coordinates. -/
theorem FinePartition.FourthRowRank.fourthGamma_add_fourthGammaBar
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    FinePartition.FourthRowRank.fourthGamma A hPairDis +
        FinePartition.FourthRowRank.fourthGammaBar A hPairDis =
      NormalForm.BlockCounts.pureLeftCount A := by
  have hcard := Fintype.card_congr
    (FinePartition.FourthRowRank.fourthGammaSplitEquiv A hPairDis)
  rw [NormalForm.BlockCounts.pureLeftCount, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_sum, Fintype.card_fin] using hcard.symm

/-- The rank fit for `M₄`: if the non-`Δ₀` count of `H` plus `gamma` is at most
the dimension of the kernel `fourthA2Kernel`, then the dimension of the four-wise intersection,
plus the sizes `n₁, …, n₇` of the seven Lemma A.2 blocks, plus the non-`Δ₀` count, plus `gamma`,
is at most the number `i` of rows. -/
theorem FinePartition.FourthRowRank.sharedEq29A7_fourthRankFit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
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
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (gamma : ℕ)
    (hDeltaGamma :
      FinePartition.FourthRowRank.fineNonDeltaCount H + gamma ≤
        Module.finrank F2 (NormalForm.BlockCount.fourthA2Kernel A hPairDis)) :
    Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) +
        (S.n1 + S.n2 + S.n3 + S.n4 + S.n5 + S.n6 + S.n7 +
          FinePartition.FourthRowRank.fineNonDeltaCount H +
            gamma) ≤
      i := by
  let : AddCommGroup
      ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
    Submodule.addCommGroup _
  have hSeven :
      LinearIndependent F2
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7) :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
      S.hA S.hY S.hZ
  have hA2rank := finrank_span_eq_card hSeven
  rw [S.hspan] at hA2rank
  have hA2card :
      Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) =
        S.n1 + S.n2 + S.n3 + S.n4 + S.n5 + S.n6 + S.n7 := by
    simpa [FourCorrelation.Lemma52.SevenBlockIndex, Nat.add_assoc] using hA2rank
  let q := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  have hRange : LinearMap.range q =
      NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis :=
    NormalForm.Assembly.generatedFactor_fourthA2ProjectionMap_range_eq A hPairDis
  have hRankNullity := LinearMap.finrank_range_add_finrank_ker (K := F2) q
  have hFourthCoeff :=
    NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq_rowspace
      A hnormal hPairDis hUsup
  have hRows :=
    (NormalForm.Assembly.firstThreeQuotient_finrank_splits
      A).2.2.2
  dsimp [q, NormalForm.BlockCount.fourthA2Kernel] at hRankNullity hDeltaGamma
  rw [hRange, hA2card, hFourthCoeff] at hRankNullity
  have hReduced :
      S.n1 + S.n2 + S.n3 + S.n4 + S.n5 + S.n6 + S.n7 +
          FinePartition.FourthRowRank.fineNonDeltaCount H +
            gamma ≤
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) := by
    calc
      _ = (S.n1 + S.n2 + S.n3 + S.n4 + S.n5 + S.n6 + S.n7) +
            (FinePartition.FourthRowRank.fineNonDeltaCount H +
              gamma) := by
        simp [Nat.add_assoc]
      _ ≤ (S.n1 + S.n2 + S.n3 + S.n4 + S.n5 + S.n6 + S.n7) +
            Module.finrank F2
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis).ker :=
        Nat.add_le_add_left hDeltaGamma _
      _ = Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :=
        hRankNullity
  calc
    _ ≤ Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) +
          Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) :=
      Nat.add_le_add_left hReduced _
    _ = Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
      Nat.add_comm _ _
    _ = i := hRows

end

end Grassmann.Pseudorandom
