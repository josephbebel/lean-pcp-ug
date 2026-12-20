import Grassmann.Pseudorandom.Basis26.FourthRowQt.GammaBlock

/-!
# Forward substitution for the row-4 `Qt` static display

Part of the proof of Lemma 7.3 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006). `Qt` is the block of static coordinates private to
`M₄` (Lean index `3`) in `Term₂` of equation (30): `r(4)\r(2)`, `Δtail = Δ_{[2:m]}`, `Ω₁`, `Ω₂`,
`Γ` and `Ψ₇b`. A *readout* is the linear map that reads off these coordinates of a vector of
`rowspan(M₄)`.

The module `Basis26.FourthRowQt.StaticReadout` computes the row-4 static readout matrix: in the
row order `Ψ₇b < Δtail < Ω < Γ` against the column order `A7K < A₉ < A₁₀ < {A₁₂, A₁₁}` (where
`A7K` is the kernel part `A₇b` of `A₇` from Step 2 of §5.5) it is lower triangular, with
identity diagonal blocks at `Ψ₇b`, `Δtail` and `Ω` and a surjective diagonal block at `Γ`
(`Basis26.FourthRowQt.GammaBlock`). This file inverts it: every standard basis vector of the
static readout space is the readout of a vector of the fourth row space with static coefficient
(`Basis26.RoutingData.single_mem_fourthStaticReach`). The resulting static family
(`Basis26.RoutingData.exists_fourthQtStaticFamily_of_triangular`) is used in
`Basis26.exists_fourthRowWithBasis26LawAndQt`, for the static rows of the fourth matrix needed
in Lemma 7.3.

## The argument

Instead of inverting the matrix symbolically, forward substitution is run as a sequence of
submodule membership steps. Let

    reach := { readout x | x : PhysicalRowSpace A 3, physicalToCoefficient x is static }

(`Basis26.RoutingData.fourthStaticReach`, a submodule of `data.FourthQtStaticIndex → F2`). Each
static basis column gives one explicit member of `reach`, and
`Grassmann.Pseudorandom.single_mem_of_mem_of_forall_ne` extracts a standard basis vector from a
member whose other nonzero slots are already known to have their standard basis vectors in
`reach`.

Because the matrix is lower triangular, the slots are obtained in the order

    Γ  →  Ω  →  Δtail  →  Ψ₇b

`Γ` first (its witness lies in the `{A₁₂, A₁₁}` columns, which every earlier row annihilates),
and `Ψ₇b` last (its column may have nonzero entries in every other block). These four
forward-substitution steps are numbered 1–4 below; they are not the Steps 1–3 of §5.5.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-! ### The generic forward-substitution step -/

/-- One forward-substitution step: if `v ∈ V`, `v k = 1`, and `Pi.single j 1 ∈ V` for every
`j ≠ k` with `v j ≠ 0`, then `Pi.single k 1 ∈ V`.

This is all the linear algebra the triangular inversion needs: the entries below the diagonal
are never computed, because the corresponding standard basis vectors have already been obtained
in earlier steps. -/
theorem single_mem_of_mem_of_forall_ne
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Submodule F2 (κ → F2)}
    {v : κ → F2} (hv : v ∈ V) {k : κ} (hk : v k = 1)
    (h : ∀ j, j ≠ k → v j ≠ 0 → (Pi.single j (1 : F2) : κ → F2) ∈ V) :
    (Pi.single k (1 : F2) : κ → F2) ∈ V := by
  classical
  have hsum :
      (v k • (Pi.single k (1 : F2) : κ → F2)) +
          ∑ j ∈ Finset.univ.erase k, v j • (Pi.single j (1 : F2) : κ → F2) = v := by
    rw [Finset.add_sum_erase Finset.univ
      (fun j => v j • (Pi.single j (1 : F2) : κ → F2)) (Finset.mem_univ k)]
    exact piSingleExpansion v
  rw [hk, one_smul] at hsum
  have hmem :
      (∑ j ∈ Finset.univ.erase k, v j • (Pi.single j (1 : F2) : κ → F2)) ∈ V := by
    refine Submodule.sum_mem _ ?_
    intro j hj
    by_cases hj0 : v j = 0
    · rw [hj0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (h j (Finset.ne_of_mem_erase hj) hj0)
  have hrewrite :
      (Pi.single k (1 : F2) : κ → F2) =
        v - ∑ j ∈ Finset.univ.erase k, v j • (Pi.single j (1 : F2) : κ → F2) :=
    eq_sub_of_add_eq hsum
  rw [hrewrite]
  exact Submodule.sub_mem _ hv hmem

/-! ### Injectivity of the diagonal-block pivot indices

The `Δtail` and `Ω` diagonal blocks are identity blocks because distinct pivots occupy distinct
matched-basis indices. Both index maps are `H.partition.symm` composed with an injective `Sum`
embedding. -/

section Indices

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]
variable [FiniteDimensional K (P × Q)]
  {hPQ : Module.finrank K P = Module.finrank K Q} {W : Submodule K (P × Q)}

/-- Distinct `Δtail` pivots occupy distinct matched `q`-basis indices. -/
theorem FinePartition.deltaTailQIndex_injective
    (H : FinePartition.TriangularPartition (K := K) hPQ W) :
    Function.Injective (FinePartition.deltaTailQIndex H) := by
  intro a b hab
  simpa using H.partition.symm.injective hab

/-- Distinct `Δtail`/`Ω₁`/`Ω₂` pivots occupy distinct matched `p`-basis
indices. -/
theorem FinePartition.tailOmegaPIndex_injective
    (H : FinePartition.TriangularPartition (K := K) hPQ W) :
    Function.Injective (FinePartition.tailOmegaPIndex H) := by
  intro a b hab
  rcases a with j | (o | o) <;> rcases b with j' | (o' | o') <;>
    simpa using H.partition.symm.injective hab

end Indices

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {hi : 0 < i}
  {hnormal :
    ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  {hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}

/-! ### The readout depends only on the coefficient

Each of the five nonempty slots of `data.fourthSelectedReadout` factors through
`Basis26.FourthRow.physicalToCoefficient` (module `Basis26.FourthRowQt.StaticReadout`).
Combining the five factorizations, the readout of a vector of the fourth row space depends only
on its coefficient. -/

/-- Two vectors of the fourth row space with the same form-(18) coefficient have the same row-4
static readout.

So a statement about all vectors with a given coefficient follows from one such vector. -/
theorem Basis26.RoutingData.fourthSelectedReadout_congr_coefficient
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (x y : Basis26.PhysicalRowSpace A 3)
    (h :
      Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x =
        Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup y) :
    data.fourthSelectedReadout (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) =
      data.fourthSelectedReadout
        (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) := by
  funext k
  rcases k with ((((q | q) | q) | q) | q) | gamma
  · -- `r24 = Fin n1` is empty (`data.hn1`), so this slot is vacuous.
    exact (Fin.cast data.hn1 q).elim0
  · rw [data.fourthSelectedReadout_deltaTailSlot_coefficient x q,
      data.fourthSelectedReadout_deltaTailSlot_coefficient y q, h]
  · rw [data.fourthSelectedReadout_omega1Slot_coefficient x q,
      data.fourthSelectedReadout_omega1Slot_coefficient y q, h]
  · rw [data.fourthSelectedReadout_omega2Slot_coefficient x q,
      data.fourthSelectedReadout_omega2Slot_coefficient y q, h]
  · rw [data.fourthSelectedReadout_psi7bSlot_coefficient x q,
      data.fourthSelectedReadout_psi7bSlot_coefficient y q, h]
  · rw [data.fourthSelectedReadout_gammaSlot_coefficient x gamma,
      data.fourthSelectedReadout_gammaSlot_coefficient y gamma, h]

/-! ### The static coefficient submodule and the reachable readouts -/

/-- The submodule of fourth-row form-(18) coefficients whose expansion in
`Basis26.FourthRow.liveStaticCoefficientBasis` is supported on the static half. -/
def Basis26.FourthRow.staticCoefficientSubmodule
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    Submodule F2
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis) :=
  Submodule.comap (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.toLinearMap
    (Finsupp.supported F2 F2
      (Set.range (Sum.inr : Basis26.FourthRow.StaticIndex S H →
        Basis26.FourthRow.CoefficientSplitIndex S H)))

/-- The static basis columns themselves are static coefficients. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (s : Basis26.FourthRow.StaticIndex S H) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H (Sum.inr s) ∈
      Basis26.FourthRow.staticCoefficientSubmodule S H := by
  classical
  simp only [Basis26.FourthRow.staticCoefficientSubmodule, Submodule.mem_comap,
    LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.mem_supported]
  intro a ha
  have : a = Sum.inr s := by
    simpa using Finsupp.support_single_subset ha
  exact ⟨s, this.symm⟩

/-- A static coefficient's expansion vanishes on the whole live `K₄` half. -/
theorem Basis26.FourthRow.repr_eq_zero_of_mem_staticCoefficientSubmodule
    {S : FinePartition.SevenBlockData A hPairDis}
    {H : Basis26.FinePartition A hPairDis}
    {c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis}
    (hc : c ∈ Basis26.FourthRow.staticCoefficientSubmodule S H)
    (j : Basis26.FourthRow.K4Index S H) :
    (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr c (Sum.inl j) = 0 := by
  classical
  by_contra hne
  have hmem :
      Sum.inl j ∈
        ((Basis26.FourthRow.liveStaticCoefficientBasis S H).repr c).support :=
    Finsupp.mem_support_iff.mpr hne
  have hsub :=
    (Finsupp.mem_supported _ _).mp
      (Submodule.mem_comap.mp hc)
  obtain ⟨s, hs⟩ := hsub hmem
  simp at hs

/-- The Step 1 `y`-pivot shear fixes every static column of the fourth-row coefficient basis.
The `A₇b` (A7-kernel) columns are fixed because the `A₇` rows have no `y` pivot; the other
static columns lie in the post-A2 kernel (the coefficient vectors with zero Lemma A.2 `(a, y, z)`
projection). -/
theorem Basis26.FourthRow.step1YAmbientShear_liveStaticCoefficientBasis_static
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (s : Basis26.FourthRow.StaticIndex S H) :
    FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (Basis26.FourthRow.liveStaticCoefficientBasis S H (Sum.inr s)).1 =
      (Basis26.FourthRow.liveStaticCoefficientBasis S H (Sum.inr s)).1 := by
  rcases s with psi | rest
  · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel]
    change FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (Basis26.FourthRow.a7AmbientLift A S H (S.a7KernelVector H psi)) = _
    exact Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
      A S H (S.a7KernelVector H psi)
  · apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    have hkernel :=
      Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
        A S H rest
    change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (Basis26.FourthRow.liveStaticCoefficientBasis S H
          (Sum.inr (Sum.inr rest))) = 0 at hkernel
    unfold NormalForm.Assembly.generatedFactorFourthA2ProjectionMap at hkernel
    simp only [LinearMap.comp_apply] at hkernel
    exact
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
        (by simpa using hkernel)

/-- The Step 1 `y`-pivot shear fixes every element of the static coefficient submodule. -/
theorem Basis26.FourthRow.step1YAmbientShear_eq_self_of_mem_staticCoefficientSubmodule
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (hc : c ∈ Basis26.FourthRow.staticCoefficientSubmodule S H) :
    FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H) c.1 = c.1 := by
  let b := Basis26.FourthRow.liveStaticCoefficientBasis S H
  have hzero (k : Basis26.FourthRow.K4Index S H) :
      b.repr c (Sum.inl k) = 0 := by
    exact Basis26.FourthRow.repr_eq_zero_of_mem_staticCoefficientSubmodule hc k
  have hrepr := congrArg Subtype.val (b.sum_repr c)
  rw [← hrepr]
  have hcoe :
      ((↑(∑ j, (b.repr c) j • b j) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2)) =
        ∑ j, (b.repr c) j • (b j).1 := by
    change (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis).subtype (∑ j, (b.repr c) j • b j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul]
    rfl
  rw [hcoe]
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rcases j with k | s
  · rw [hzero k]
    simp
  · congr 1
    exact
      Basis26.FourthRow.step1YAmbientShear_liveStaticCoefficientBasis_static
        A S H s

/-- The reachable readouts: the image, under the row-4 static readout, of the vectors of the
fourth row space whose coefficient lies in the static coefficient submodule.

Forward substitution proves `Pi.single k 1 ∈ fourthStaticReach` for every slot `k`
(`single_mem_fourthStaticReach`), hence `fourthStaticReach = ⊤`. -/
def Basis26.RoutingData.fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup) :
    Submodule F2 (data.FourthQtStaticIndex → F2) :=
  Submodule.map
    (data.fourthSelectedReadout.comp (Basis26.PhysicalRowSpace A 3).subtype)
    (Submodule.comap
      (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup)
      (Basis26.FourthRow.staticCoefficientSubmodule
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition))

/-- Membership in `fourthStaticReach`, unfolded. -/
theorem Basis26.RoutingData.mem_fourthStaticReach_iff
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (v : data.FourthQtStaticIndex → F2) :
    v ∈ data.fourthStaticReach ↔
      ∃ x : Basis26.PhysicalRowSpace A 3,
        Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x ∈
            Basis26.FourthRow.staticCoefficientSubmodule
              (Basis26.source A hPairDis).sharedA2
              (Basis26.source A hPairDis).finePartition ∧
          data.fourthSelectedReadout
              (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) = v := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- The readout of a vector of the fourth row space with static coefficient lies in
`fourthStaticReach`. Each column of the triangular matrix enters the argument this way: choose
the coefficient, realize it by `physicalToCoefficient_surjective`, and take its readout. -/
theorem Basis26.RoutingData.mem_fourthStaticReach_of_staticCoefficient
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    {c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis}
    (hc : c ∈ Basis26.FourthRow.staticCoefficientSubmodule
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition)
    {x : Basis26.PhysicalRowSpace A 3}
    (hx : Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x = c) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
      data.fourthStaticReach :=
  (data.mem_fourthStaticReach_iff _).mpr ⟨x, hx ▸ hc, rfl⟩

/-! ### The readout as an explicit function of the coefficient

`Basis26.RoutingData.fourthSelectedReadout_congr_coefficient` says the readout factors through
`physicalToCoefficient`; this section names the factorization (`coefficientReadout`), so that
each column of the triangular matrix can be evaluated by unfolding definitions instead of
choosing a vector of the row space. -/

/-- The row-4 static readout as a function of the coefficient. The five nonempty slots are the
functionals tabulated in the module docstring of `Basis26.FourthRowQt.StaticReadout`; the `r24`
slot is empty by `data.hn1`. -/
def Basis26.RoutingData.coefficientReadout
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis) :
    data.FourthQtStaticIndex → F2
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl q)))) => (Fin.cast data.hn1 q).elim0
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) =>
      (Basis26.source A hPairDis).finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProj A U
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection
              (Basis26.source A hPairDis).sharedA2
              (Basis26.source A hPairDis).finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection
                (Basis26.source A hPairDis).sharedA2
                (Basis26.source A hPairDis).finePartition) c.1)))
        (FinePartition.deltaTailQIndex (Basis26.source A hPairDis).finePartition
          ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
            (Fin.cast data.countsMatch.deltaTail_eq q)))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr q))) =>
      (Basis26.source A hPairDis).finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis c)
        (FinePartition.tailOmegaPIndex (Basis26.source A hPairDis).finePartition
          (Sum.inr (Sum.inl
            ((Basis26.source A hPairDis).omega1IndexEquiv.symm
              (Fin.cast data.countsMatch.omega1_eq q)))))
  | Sum.inl (Sum.inl (Sum.inr q)) =>
      (Basis26.source A hPairDis).finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis c)
        (FinePartition.tailOmegaPIndex (Basis26.source A hPairDis).finePartition
          (Sum.inr (Sum.inr
            ((Basis26.source A hPairDis).omega2IndexEquiv.symm
              (Fin.cast data.countsMatch.omega2_eq q)))))
  | Sum.inl (Sum.inr q) =>
      (Basis26.source A hPairDis).a7PsiCoordinate A hnormal hUsup
        (Fin.cast data.countsMatch.psi7b_eq q) c.1
  | Sum.inr gamma =>
      Finsupp.linearEquivFunOnFinite F2 F2 _
        (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
          A (Basis26.source A hPairDis).finePartition
          (FinePartition.FourthRowRank.pureLeftProj A U
            (FinePartition.Step1.step1AmbientShear A
              (Basis26.source A hPairDis).finePartition c.1)))
        (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma))

/-! #### Slotwise unfolding of `coefficientReadout`

All five lemmas hold by `rfl`; they let the column computations below use `rw` instead of
`show`. -/

/-- The `Δtail` slot of the coefficient readout. -/
theorem Basis26.RoutingData.coefficientReadout_deltaTailSlot
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (q : Fin data.deltaTail) :
    data.coefficientReadout c
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) =
      (Basis26.source A hPairDis).finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProj A U
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection
              (Basis26.source A hPairDis).sharedA2
              (Basis26.source A hPairDis).finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection
                (Basis26.source A hPairDis).sharedA2
                (Basis26.source A hPairDis).finePartition) c.1)))
        (FinePartition.deltaTailQIndex (Basis26.source A hPairDis).finePartition
          ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
            (Fin.cast data.countsMatch.deltaTail_eq q))) :=
  rfl

/-- The `Ω₁` slot of the coefficient readout. -/
theorem Basis26.RoutingData.coefficientReadout_omega1Slot
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (q : Fin data.omega1) :
    data.coefficientReadout c (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) =
      (Basis26.source A hPairDis).finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis c)
        (FinePartition.tailOmegaPIndex (Basis26.source A hPairDis).finePartition
          (Sum.inr (Sum.inl
            ((Basis26.source A hPairDis).omega1IndexEquiv.symm
              (Fin.cast data.countsMatch.omega1_eq q))))) :=
  rfl

/-- The `Ω₂` slot of the coefficient readout. -/
theorem Basis26.RoutingData.coefficientReadout_omega2Slot
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (q : Fin data.omega2) :
    data.coefficientReadout c (Sum.inl (Sum.inl (Sum.inr q))) =
      (Basis26.source A hPairDis).finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis c)
        (FinePartition.tailOmegaPIndex (Basis26.source A hPairDis).finePartition
          (Sum.inr (Sum.inr
            ((Basis26.source A hPairDis).omega2IndexEquiv.symm
              (Fin.cast data.countsMatch.omega2_eq q))))) :=
  rfl

/-- The `Ψ₇b` slot of the coefficient readout. -/
theorem Basis26.RoutingData.coefficientReadout_psi7bSlot
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (q : Fin data.psi7b) :
    data.coefficientReadout c (Sum.inl (Sum.inr q)) =
      (Basis26.source A hPairDis).a7PsiCoordinate A hnormal hUsup
        (Fin.cast data.countsMatch.psi7b_eq q) c.1 :=
  rfl

/-- The `Γ` slot of the coefficient readout. -/
theorem Basis26.RoutingData.coefficientReadout_gammaSlot
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (gamma : Fin data.gamma) :
    data.coefficientReadout c (Sum.inr gamma) =
      Finsupp.linearEquivFunOnFinite F2 F2 _
        (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
          A (Basis26.source A hPairDis).finePartition
          (FinePartition.FourthRowRank.pureLeftProj A U
            (FinePartition.Step1.step1AmbientShear A
              (Basis26.source A hPairDis).finePartition c.1)))
        (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma)) :=
  rfl

/-- On a coefficient in the post-A2 kernel (zero Lemma A.2 `(a, y, z)` projection) both Step 1
shears act as the identity, so the `Δtail` slot of the coefficient readout is the plain core-`q`
projection. -/
theorem Basis26.RoutingData.coefficientReadout_deltaTailSlot_of_fourthA2Kernel
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis)
    (hc : c ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (q : Fin data.deltaTail) :
    data.coefficientReadout c
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) =
      (Basis26.source A hPairDis).finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProjOnFourth A hPairDis c)
        (FinePartition.deltaTailQIndex (Basis26.source A hPairDis).finePartition
          ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
            (Fin.cast data.countsMatch.deltaTail_eq q))) := by
  have ha2 :=
    Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel (U := U) A c hc
  rw [data.coefficientReadout_deltaTailSlot,
    FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
      A U _ _ ha2,
    FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
      A U _ _ ha2]
  rfl

/-- For a vector of the fourth row space with static coefficient, the row-4 static readout equals
`coefficientReadout` of its coefficient (the Step 1 `y`-pivot shear fixes static coefficients). -/
theorem Basis26.RoutingData.fourthSelectedReadout_eq_coefficientReadout
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    (x : Basis26.PhysicalRowSpace A 3)
    (hx : Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x ∈
      Basis26.FourthRow.staticCoefficientSubmodule
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) =
      data.coefficientReadout
        (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x) := by
  funext k
  rcases k with ((((q | q) | q) | q) | q) | gamma
  · exact (Fin.cast data.hn1 q).elim0
  · exact data.fourthSelectedReadout_deltaTailSlot_coefficient x q
  · rw [data.coefficientReadout_omega1Slot,
      data.fourthSelectedReadout_omega1Slot_coefficient]
    rw [Basis26.FourthRow.step1YAmbientShear_eq_self_of_mem_staticCoefficientSubmodule
      A (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition _ hx,
      NormalForm.BlockCount.corePProjOnFourth_apply]
  · rw [data.coefficientReadout_omega2Slot,
      data.fourthSelectedReadout_omega2Slot_coefficient]
    rw [Basis26.FourthRow.step1YAmbientShear_eq_self_of_mem_staticCoefficientSubmodule
      A (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition _ hx,
      NormalForm.BlockCount.corePProjOnFourth_apply]
  · exact data.fourthSelectedReadout_psi7bSlot_coefficient x q
  · exact data.fourthSelectedReadout_gammaSlot_coefficient x gamma

/-- The coefficient readout of any static coefficient lies in `fourthStaticReach`. This is how
each column of the triangular system enters. -/
theorem Basis26.RoutingData.coefficientReadout_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    {c : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis}
    (hc : c ∈ Basis26.FourthRow.staticCoefficientSubmodule
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition) :
    data.coefficientReadout c ∈ data.fourthStaticReach := by
  obtain ⟨x, hx⟩ :=
    Basis26.FourthRow.physicalToCoefficient_surjective A hnormal hPairDis hUsup c
  refine (data.mem_fourthStaticReach_iff _).mpr ⟨x, hx ▸ hc, ?_⟩
  rw [data.fourthSelectedReadout_eq_coefficientReadout x (hx ▸ hc), hx]

/-! ### From reachability back to the slotwise statement -/

/-- If every standard basis vector lies in `fourthStaticReach`, the slotwise `Qt` static display
holds: for every slot `k` there is a static coefficient all of whose realizations in the fourth
row space have readout `Pi.single k 1`.

The condition on all realizations follows from
`Basis26.RoutingData.fourthSelectedReadout_congr_coefficient`: the readout depends only on the
coefficient. -/
theorem Basis26.RoutingData.exists_fourthQtStaticCoefficient_of_reach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (k : data.FourthQtStaticIndex)
    (hk : (Pi.single k 1 : data.FourthQtStaticIndex → F2) ∈
      data.fourthStaticReach) :
    ∃ c : Basis26.FourthRow.CoefficientSplitIndex
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition →₀ F2,
      (∀ j : Basis26.FourthRow.K4Index
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition, c (Sum.inl j) = 0) ∧
        ∀ x : Basis26.PhysicalRowSpace A 3,
          Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x =
              (Basis26.FourthRow.liveStaticCoefficientBasis
                (Basis26.source A hPairDis).sharedA2
                (Basis26.source A hPairDis).finePartition).repr.symm c →
            data.fourthSelectedReadout
                (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) =
              Pi.single k 1 := by
  classical
  obtain ⟨x₀, hx₀static, hx₀read⟩ := (data.mem_fourthStaticReach_iff _).mp hk
  refine ⟨(Basis26.FourthRow.liveStaticCoefficientBasis
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition).repr
        (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x₀),
    fun j =>
      Basis26.FourthRow.repr_eq_zero_of_mem_staticCoefficientSubmodule
        hx₀static j,
    ?_⟩
  intro y hy
  rw [LinearEquiv.symm_apply_apply] at hy
  rw [data.fourthSelectedReadout_congr_coefficient y x₀ hy, hx₀read]

/-! ### The four forward-substitution steps

The order is `Γ` first and `Ψ₇b` last. In the row order `Ψ₇b < Δtail < Ω < Γ` the matrix is lower
triangular, so the slot whose witness needs no correction is the last row, `Γ`. Each later step
extracts its standard basis vector from a single column by
`Grassmann.Pseudorandom.single_mem_of_mem_of_forall_ne`, whose hypothesis is supplied by the
steps already taken; so the entries below the diagonal are never computed. -/

/-- Forward-substitution step 1 (`Γ`): every `Γ` standard basis vector is a reachable readout.

The witness is a vector `w` of the window `Basis26.FourthRow.gammaKernelWindow` (spanned by the
`A₁₁` lifts and the `A₁₂`/`A₁₃` part of the post-A2 kernel) whose pure-left readout is the
required final `Γ` basis vector (`Basis26.FourthRow.exists_mem_gammaKernelWindow_pureLeft`). On
this window the three earlier rows vanish: the `Δtail` slot by
`Basis26.FourthRow.coreQRead_deltaTail_eq_zero_of_mem_gammaKernelWindow`, the `Ω` slots by
`Basis26.FourthRow.corePRead_eq_zero_of_mem_gammaKernelWindow`, and the `Ψ₇b` slot by
`Basis26.Source.a7PsiCoordinate_fourthA2Kernel`. Since its core-`p` part vanishes, the Step 1
`p`-pivot shear of §5.5 does not change its pure-left part, and the `Γ` slot reads the required
standard basis vector through `finalPureLeftNumericCoordinateEquiv_gamma`.

The `Γ` index has two halves, initial and absorbed: the `A₁₂` columns give the initial half
and the cleared `A₁₁` combinations (with their `A₁₂` component subtracted) give the absorbed
half; this is proved in `Basis26.FourthRowQt.GammaBlock`. -/
theorem Basis26.RoutingData.gammaSingle_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (g : Fin data.gamma) :
    (Pi.single (Sum.inr g) 1 : data.FourthQtStaticIndex → F2) ∈
      data.fourthStaticReach := by
  classical
  obtain ⟨w, hw, hpl⟩ :=
    Basis26.FourthRow.exists_mem_gammaKernelWindow_pureLeft A
      (Basis26.source A hPairDis).finePartition
      ((FinePartition.A11.FinalPureLeftBasis.finalGammaEquivFin A
          (Basis26.source A hPairDis).finePartition).symm
        (Fin.cast data.countsMatch.gamma_eq g))
  have hstatic :
      (w : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis) ∈
        Basis26.FourthRow.staticCoefficientSubmodule
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition :=
    Basis26.FourthRow.coe_mem_of_mem_gammaKernelWindow A
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition
      (fun _ =>
        Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
          _ _ _)
      (fun _ =>
        Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
          _ _ _)
      hw
  have hval :
      data.coefficientReadout
          (w : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) =
        (Pi.single (Sum.inr g) 1 : data.FourthQtStaticIndex → F2) := by
    funext k
    rcases k with ((((q | q) | q) | q) | q) | gamma
    · exact (Fin.cast data.hn1 q).elim0
    · rw [data.coefficientReadout_deltaTailSlot_of_fourthA2Kernel _
          (w : NormalForm.BlockCount.fourthA2Kernel A hPairDis).2,
        Pi.single_eq_of_ne (by simp),
        NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel]
      exact
        Basis26.FourthRow.coreQRead_deltaTail_eq_zero_of_mem_gammaKernelWindow
          A (Basis26.source A hPairDis).finePartition hw _
    · rw [data.coefficientReadout_omega1Slot, Pi.single_eq_of_ne (by simp),
        NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
        Basis26.FourthRow.corePRead_eq_zero_of_mem_gammaKernelWindow
          A (Basis26.source A hPairDis).finePartition hw,
        map_zero, Finsupp.zero_apply]
    · rw [data.coefficientReadout_omega2Slot, Pi.single_eq_of_ne (by simp),
        NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
        Basis26.FourthRow.corePRead_eq_zero_of_mem_gammaKernelWindow
          A (Basis26.source A hPairDis).finePartition hw,
        map_zero, Finsupp.zero_apply]
    · rw [data.coefficientReadout_psi7bSlot, Pi.single_eq_of_ne (by simp)]
      exact (Basis26.source A hPairDis).a7PsiCoordinate_fourthA2Kernel A hnormal
        hUsup w _
    · have hcoreP :
          NormalForm.BlockCount.corePProj A U
              ((w : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) : _ →₀ F2) = 0 := by
        rw [← NormalForm.BlockCount.corePProjOnFourth_apply,
          NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel]
        exact Basis26.FourthRow.corePRead_eq_zero_of_mem_gammaKernelWindow
          A (Basis26.source A hPairDis).finePartition hw
      rw [data.coefficientReadout_gammaSlot,
        FinePartition.Step1.pureLeftProj_step1AmbientShear_of_corePProj_eq_zero
          A (Basis26.source A hPairDis).finePartition _ hcoreP, hpl,
        FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv_gamma,
        Equiv.apply_symm_apply]
      by_cases hg : gamma = g
      · subst hg
        simp
      · rw [Pi.single_eq_of_ne (by simpa using hg)]
        simp only [Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply]
        refine ite_eq_right ?_
        intro hcontra
        exact hg (by simpa [Fin.ext_iff, eq_comm] using hcontra)
  rw [← hval]
  exact data.coefficientReadout_mem_fourthStaticReach hstatic

/-- Forward-substitution step 2 (`Ω₁`): the `A₁₀` column has `(Ψ₇b, A₁₀) = 0`,
`(Δtail, A₁₀) = 0` and the identity on the joint `Ω₁ ⊕ Ω₂` block; its unknown `Γ` entries are
removed using step 1. -/
theorem Basis26.RoutingData.omega1Single_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (q : Fin data.omega1) :
    (Pi.single (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) 1 :
        data.FourthQtStaticIndex → F2) ∈
      data.fourthStaticReach := by
  classical
  have hmem := data.coefficientReadout_mem_fourthStaticReach
    (Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition
      (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inl
        ((Basis26.source A hPairDis).omega1IndexEquiv.symm
          (Fin.cast data.countsMatch.omega1_eq q))))))))
  refine single_mem_of_mem_of_forall_ne hmem ?_ ?_
  · rw [data.coefficientReadout_omega1Slot,
      Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition
        (Sum.inl ((Basis26.source A hPairDis).omega1IndexEquiv.symm
          (Fin.cast data.countsMatch.omega1_eq q))),
      FinePartition.A8.a10PIndex_eq_tailOmegaPIndex]
    exact Finsupp.single_eq_same
  · rintro (((((q' | q') | q') | q') | q') | g) hne hnz
    · exact (Fin.cast data.hn1 q').elim0
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_deltaTailSlot_of_fourthA2Kernel _
        (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
          A _ _ _)]
      exact Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a10
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition
        (Basis26.source A hPairDis).terminalQ.2 _ _
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_omega1Slot,
        Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition
          (Sum.inl ((Basis26.source A hPairDis).omega1IndexEquiv.symm
            (Fin.cast data.countsMatch.omega1_eq q))),
        FinePartition.A8.a10PIndex_eq_tailOmegaPIndex, Finsupp.single_apply,
        ite_eq_right]
      intro hidx
      have h1 := FinePartition.tailOmegaPIndex_injective
        (Basis26.source A hPairDis).finePartition hidx
      have h2 :
          Fin.cast data.countsMatch.omega1_eq q =
            Fin.cast data.countsMatch.omega1_eq q' :=
        (Basis26.source A hPairDis).omega1IndexEquiv.symm.injective
          (Sum.inl_injective (Sum.inr_injective h1.symm))
      have h3 : q = q' := by simpa using h2
      exact hne (by rw [h3])
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_omega2Slot,
        Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition
          (Sum.inl ((Basis26.source A hPairDis).omega1IndexEquiv.symm
            (Fin.cast data.countsMatch.omega1_eq q))),
        FinePartition.A8.a10PIndex_eq_tailOmegaPIndex, Finsupp.single_apply,
        ite_eq_right]
      intro hidx
      have h1 := FinePartition.tailOmegaPIndex_injective
        (Basis26.source A hPairDis).finePartition hidx
      simp at h1
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_psi7bSlot]
      exact (Basis26.source A hPairDis).a7PsiCoordinate_liveStaticCoefficientBasis_staticRest
        A hnormal hUsup _ _
    · exact data.gammaSingle_mem_fourthStaticReach g

/-- Forward-substitution step 2 (`Ω₂`): the same `A₁₀` column, at an `Ω₂` pivot. -/
theorem Basis26.RoutingData.omega2Single_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (q : Fin data.omega2) :
    (Pi.single (Sum.inl (Sum.inl (Sum.inr q))) 1 :
        data.FourthQtStaticIndex → F2) ∈
      data.fourthStaticReach := by
  classical
  have hmem := data.coefficientReadout_mem_fourthStaticReach
    (Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition
      (Sum.inr (Sum.inl (Sum.inl (Sum.inr (Sum.inr
        ((Basis26.source A hPairDis).omega2IndexEquiv.symm
          (Fin.cast data.countsMatch.omega2_eq q))))))))
  refine single_mem_of_mem_of_forall_ne hmem ?_ ?_
  · rw [data.coefficientReadout_omega2Slot,
      Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition
        (Sum.inr ((Basis26.source A hPairDis).omega2IndexEquiv.symm
          (Fin.cast data.countsMatch.omega2_eq q))),
      FinePartition.A8.a10PIndex_eq_tailOmegaPIndex]
    exact Finsupp.single_eq_same
  · rintro (((((q' | q') | q') | q') | q') | g) hne hnz
    · exact (Fin.cast data.hn1 q').elim0
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_deltaTailSlot_of_fourthA2Kernel _
        (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
          A _ _ _)]
      exact Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a10
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition
        (Basis26.source A hPairDis).terminalQ.2 _ _
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_omega1Slot,
        Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition
          (Sum.inr ((Basis26.source A hPairDis).omega2IndexEquiv.symm
            (Fin.cast data.countsMatch.omega2_eq q))),
        FinePartition.A8.a10PIndex_eq_tailOmegaPIndex, Finsupp.single_apply,
        ite_eq_right]
      intro hidx
      have h1 := FinePartition.tailOmegaPIndex_injective
        (Basis26.source A hPairDis).finePartition hidx
      simp at h1
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_omega2Slot,
        Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition
          (Sum.inr ((Basis26.source A hPairDis).omega2IndexEquiv.symm
            (Fin.cast data.countsMatch.omega2_eq q))),
        FinePartition.A8.a10PIndex_eq_tailOmegaPIndex, Finsupp.single_apply,
        ite_eq_right]
      intro hidx
      have h1 := FinePartition.tailOmegaPIndex_injective
        (Basis26.source A hPairDis).finePartition hidx
      have h2 :
          Fin.cast data.countsMatch.omega2_eq q =
            Fin.cast data.countsMatch.omega2_eq q' :=
        (Basis26.source A hPairDis).omega2IndexEquiv.symm.injective
          (Sum.inr_injective (Sum.inr_injective h1.symm))
      have h3 : q = q' := by simpa using h2
      exact hne (by rw [h3])
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_psi7bSlot]
      exact (Basis26.source A hPairDis).a7PsiCoordinate_liveStaticCoefficientBasis_staticRest
        A hnormal hUsup _ _
    · exact data.gammaSingle_mem_fourthStaticReach g

/-- Forward-substitution step 3 (`Δtail`): the `A₉` column has `(Ψ₇b, A₉) = 0` and the
identity on the `Δtail` block; its unknown `Ω` and `Γ` entries are removed using steps 1
and 2. -/
theorem Basis26.RoutingData.deltaTailSingle_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (q : Fin data.deltaTail) :
    (Pi.single (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) 1 :
        data.FourthQtStaticIndex → F2) ∈
      data.fourthStaticReach := by
  classical
  have hmem := data.coefficientReadout_mem_fourthStaticReach
    (Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition
      (Sum.inr (Sum.inl (Sum.inl (Sum.inl
        ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
          (Fin.cast data.countsMatch.deltaTail_eq q)))))))
  refine single_mem_of_mem_of_forall_ne hmem ?_ ?_
  · rw [data.coefficientReadout_deltaTailSlot_of_fourthA2Kernel _
        (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
          A _ _ _),
      Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a9
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition
        ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
          (Fin.cast data.countsMatch.deltaTail_eq q))]
    exact Finsupp.single_eq_same
  · rintro (((((q' | q') | q') | q') | q') | g) hne hnz
    · exact (Fin.cast data.hn1 q').elim0
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_deltaTailSlot_of_fourthA2Kernel _
        (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
          A _ _ _),
        Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a9
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition
          ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
            (Fin.cast data.countsMatch.deltaTail_eq q)),
        Finsupp.single_apply, ite_eq_right]
      intro hidx
      have h1 := FinePartition.deltaTailQIndex_injective
        (Basis26.source A hPairDis).finePartition hidx
      have h2 :
          Fin.cast data.countsMatch.deltaTail_eq q =
            Fin.cast data.countsMatch.deltaTail_eq q' :=
        (Basis26.source A hPairDis).deltaTailIndexEquiv.symm.injective h1.symm
      have h3 : q = q' := by simpa using h2
      exact hne (by rw [h3])
    · exact data.omega1Single_mem_fourthStaticReach q'
    · exact data.omega2Single_mem_fourthStaticReach q'
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_psi7bSlot]
      exact (Basis26.source A hPairDis).a7PsiCoordinate_liveStaticCoefficientBasis_staticRest
        A hnormal hUsup _ _
    · exact data.gammaSingle_mem_fourthStaticReach g

/-- Forward-substitution step 4 (`Ψ₇b`): the `A7K` column is the identity on the `A₇b`
(A7-kernel) block (`Basis26.Source.a7PsiCoordinate_liveStaticCoefficientBasis_a7Kernel`), and
its entries in the `Δtail`, `Ω` and `Γ` slots are removed using steps 1–3. -/
theorem Basis26.RoutingData.psi7bSingle_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (q : Fin data.psi7b) :
    (Pi.single (Sum.inl (Sum.inr q)) 1 : data.FourthQtStaticIndex → F2) ∈
      data.fourthStaticReach := by
  classical
  have hmem := data.coefficientReadout_mem_fourthStaticReach
    (Basis26.FourthRow.liveStaticCoefficientBasis_mem_staticCoefficientSubmodule
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition
      (Sum.inl (Fin.cast data.countsMatch.psi7b_eq q)))
  refine single_mem_of_mem_of_forall_ne hmem ?_ ?_
  · rw [data.coefficientReadout_psi7bSlot,
      (Basis26.source A hPairDis).a7PsiCoordinate_liveStaticCoefficientBasis_a7Kernel
        A hnormal hUsup (Fin.cast data.countsMatch.psi7b_eq q)
        (Fin.cast data.countsMatch.psi7b_eq q),
      ite_eq_left rfl]
  · rintro (((((q' | q') | q') | q') | q') | g) hne hnz
    · exact (Fin.cast data.hn1 q').elim0
    · exact data.deltaTailSingle_mem_fourthStaticReach q'
    · exact data.omega1Single_mem_fourthStaticReach q'
    · exact data.omega2Single_mem_fourthStaticReach q'
    · refine absurd ?_ hnz
      rw [data.coefficientReadout_psi7bSlot,
        (Basis26.source A hPairDis).a7PsiCoordinate_liveStaticCoefficientBasis_a7Kernel
          A hnormal hUsup (Fin.cast data.countsMatch.psi7b_eq q')
          (Fin.cast data.countsMatch.psi7b_eq q),
        ite_eq_right]
      intro hidx
      have h3 : q' = q := by simpa using hidx
      exact hne (by rw [h3])
    · exact data.gammaSingle_mem_fourthStaticReach g

/-! ### The assembly -/

/-- Every standard basis vector of the static readout space lies in `fourthStaticReach`, by the
four forward-substitution steps. -/
theorem Basis26.RoutingData.single_mem_fourthStaticReach
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (k : data.FourthQtStaticIndex) :
    (Pi.single k 1 : data.FourthQtStaticIndex → F2) ∈ data.fourthStaticReach := by
  rcases k with ((((q | q) | q) | q) | q) | g
  · exact (Fin.cast data.hn1 q).elim0
  · exact data.deltaTailSingle_mem_fourthStaticReach q
  · exact data.omega1Single_mem_fourthStaticReach q
  · exact data.omega2Single_mem_fourthStaticReach q
  · exact data.psi7bSingle_mem_fourthStaticReach q
  · exact data.gammaSingle_mem_fourthStaticReach g

/-- `fourthStaticReach = ⊤`: every vector of the static readout space is the readout of a vector
of the fourth row space with static coefficient. -/
theorem Basis26.RoutingData.fourthStaticReach_eq_top
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex] [Fintype data.FourthQtStaticIndex] :
    data.fourthStaticReach = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  have hy : y = ∑ k : data.FourthQtStaticIndex, y k •
      (Pi.single k 1 : data.FourthQtStaticIndex → F2) := (piSingleExpansion y).symm
  rw [hy]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (data.single_mem_fourthStaticReach k)

/-- The row-4 `Qt` static display, slot by slot: for every static slot `k` there is a static
coefficient `c` (with zero `K4` part) all of whose realizations in the fourth row space have
readout `Pi.single k 1`. -/
theorem Basis26.RoutingData.exists_fourthQtStaticCoefficient_of_triangular
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (k : data.FourthQtStaticIndex) :
    ∃ c : Basis26.FourthRow.CoefficientSplitIndex
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition →₀ F2,
      (∀ j : Basis26.FourthRow.K4Index
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition, c (Sum.inl j) = 0) ∧
        ∀ x : Basis26.PhysicalRowSpace A 3,
          Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x =
              (Basis26.FourthRow.liveStaticCoefficientBasis
                (Basis26.source A hPairDis).sharedA2
                (Basis26.source A hPairDis).finePartition).repr.symm c →
            data.fourthSelectedReadout
                (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) =
              Pi.single k 1 :=
  data.exists_fourthQtStaticCoefficient_of_reach k
    (data.single_mem_fourthStaticReach k)

/-- Every static slot `k` is the readout of a vector of the static window:
`fourthSelectedReadout x = Pi.single k 1` for some `x ∈ staticWindow`. -/
theorem Basis26.RoutingData.exists_fourthQtStaticVector_of_triangular
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex]
    (k : data.FourthQtStaticIndex) :
    ∃ x ∈ Basis26.FourthRow.staticWindow A hnormal hUsup
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition,
      data.fourthSelectedReadout x = Pi.single k 1 := by
  classical
  obtain ⟨c, hc, hread⟩ := data.exists_fourthQtStaticCoefficient_of_triangular k
  obtain ⟨x, hxwindow, hxc⟩ :=
    Basis26.FourthRow.exists_mem_staticWindow_of_staticCoefficient
      A hnormal hUsup (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition c hc
  exact ⟨(x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2), hxwindow, hread x hxc⟩

/-- The row-4 `Qt` static family: vectors `Q k` of the fourth row space, killed by the fourth-row
live map, with `fourthSelectedReadout (Q k) = Pi.single k 1`. These are the hypotheses `hQmem`,
`hQlive` and `hQtheta` of `exists_fullRowRankMap_liveProjection_eq_comp_withStatic`, as used by
`Basis26.exists_fourthRowWithBasis26LawAndQt`. -/
theorem Basis26.RoutingData.exists_fourthQtStaticFamily_of_triangular
    (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)
    [DecidableEq data.FourthQtStaticIndex] :
    ∃ Q : data.FourthQtStaticIndex →
        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2),
      (∀ k, Q k ∈ Basis26.PhysicalRowSpace A 3) ∧
        (∀ k, Basis26.FourthRow.ambientLiveMap A hnormal hUsup
          (Basis26.source A hPairDis).sharedA2
          (Basis26.source A hPairDis).finePartition (Q k) = 0) ∧
          (∀ k, data.fourthSelectedReadout (Q k) = Pi.single k 1) := by
  classical
  obtain ⟨Q, hQW, hQtheta⟩ :=
    exists_staticKroneckerFamily
      (Basis26.FourthRow.staticWindow A hnormal hUsup
        (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition)
      data.fourthSelectedReadout
      data.exists_fourthQtStaticVector_of_triangular
  refine ⟨Q, fun k => (Submodule.mem_inf.mp (hQW k)).1, fun k => ?_, hQtheta⟩
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hQW k)).2

end

end Grassmann.Pseudorandom
