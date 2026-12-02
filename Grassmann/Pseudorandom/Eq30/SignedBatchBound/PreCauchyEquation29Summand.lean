import Grassmann.Pseudorandom.Eq30.SignedBatchBound.ResidualCharacterShearCancel

/-!
# The equation-(29) summand before the Cauchy–Schwarz steps

For equations (29) and (30) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in the proof of Lemma 7.2. Here `K₁, …, K₄` are the §7
variables in which the restrictions `λ₁, …, λ₄` are Fourier-expanded (the live coordinates), and
the fourth source is the frequency of `λ₄`, which also reads static coordinates. This file
defines the equation-(29) summand `MainTheorem.Eq30.translatedRoleCoefficientProduct`, which keeps
the complete fourth-source frequency and the `K₁`–`K₃` translations it induces, and its sum over
the eleven roles `W, …, X` of (29), `MainTheorem.Eq30.translatedRoleCoefficientSum`. Both this
role sum and the complete fourth common-live pullback `MainTheorem.Eq30.fullFourthRolePullback`
are shown to equal the full-source constraint sum
`MainTheorem.Eq30.fullFourthSourceConstraintSum`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The equation-(29) summand at a static assignment, an eleven-role frequency `paper` and a
fourth-static frequency: the restricted four-coefficient product at the translated source
`MainTheorem.Eq30.translatedSource`. Unlike `paperRoleCoefficientProduct`, it keeps the complete
fourth-source frequency and the `K₁`–`K₃` translations induced by the outer-batch `σ` terms. -/
noncomputable def MainTheorem.Eq30.translatedRoleCoefficientProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) : ℝ :=
  MainTheorem.Eq30.restrictedSourceProduct
    data hnormal B F rows static
      (MainTheorem.Eq30.translatedSource data hnormal fourthStatic paper)

/-- If the live maps of the first three rows are `K₁`, `K₂`, `K₃` composed with their source maps,
then at a complete equation-(29) source the restricted four-coefficient product equals the `M₄`
restricted Fourier coefficient at the complete fourth frequency times the fixed-static partial
coefficients of `M₃`, `M₂`, `M₁` at their live frequencies. The `M₄` factor stays indexed by the
complete source. -/
theorem MainTheorem.Eq30.restrictedSourceProduct_eq_partialCoefficients
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal))
    (source : MainTheorem.Eq30.PaperSource data V) :
    MainTheorem.Eq30.restrictedSourceProduct
        data hnormal B F rows static source =
      fourierCoeff B
            (MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
              (data.fourthCoefficientSourceMap hnormal) static)
            (data.source.completeFourthFrequency source) *
          MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 2 static
            (dualFrequencyAction
              (Basis26.ThirdRow.k3Map data) source.1.2.2.1) *
        MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 1 static
          (dualFrequencyAction
            (Basis26.SecondRow.k2Map data) source.1.2.1) *
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 0 static
        (dualFrequencyAction (Basis26.FirstRow.k1Map data) source.1.1) := by
  classical
  unfold MainTheorem.Eq30.restrictedSourceProduct
    MainTheorem.Eq30.normalizedCoefficientProduct
  rw [← MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F rows 2 (Basis26.ThirdRow.sourceMap data hnormal)
      (Basis26.ThirdRow.k3Map data) hthird
      (Basis26.ThirdRow.k3Map_injective data hnormal) static]
  rw [← MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F rows 1 (Basis26.SecondRow.sourceMap data hnormal)
      (Basis26.SecondRow.k2Map data) hsecond
      (Basis26.SecondRow.k2Map_injective data) static]
  rw [← MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
    data B F rows 0 (Basis26.FirstRow.sourceMap data)
      (Basis26.FirstRow.k1Map data) hfirst
      (Basis26.FirstRow.k1Map_injective data) static]

/-- The translated role sum at a fixed static assignment: the sum over the fourth-static frequency
and the eleven-role frequency of `translatedRoleCoefficientProduct`. -/
noncomputable def MainTheorem.Eq30.translatedRoleCoefficientSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ := by
  exact ∑ fourthStatic,
    ∑ paper : Eq29.PaperFrequency.Product V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count,
      MainTheorem.Eq30.translatedRoleCoefficientProduct
        data hnormal B F rows static paper fourthStatic

/-- The full-source constraint sum at a fixed static assignment: `Eq29.fullFourthConstraintSum`
of the restricted four-coefficient product, with the constraint given by the fourth residual
`fourthResidualAfterThirdShear`. This is the form before the equation-(29) residual-translation
reindexing. -/
noncomputable def MainTheorem.Eq30.fullFourthSourceConstraintSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ := by
  exact Eq29.fullFourthConstraintSum
    data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count
      (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup)
      (fun source => MainTheorem.Eq30.restrictedSourceProduct
        data hnormal B F rows static source)

/-- The translated role sum equals the full-source constraint sum, by the equation-(29)
reindexing `Eq29.fullFourthConstraint_reindex`. -/
theorem MainTheorem.Eq30.translatedRoleCoefficientSum_eq_fullSourceConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.translatedRoleCoefficientSum
        data hnormal B F rows static =
      MainTheorem.Eq30.fullFourthSourceConstraintSum
        data hnormal B F rows static := by
  unfold MainTheorem.Eq30.fullFourthSourceConstraintSum
  have hreindex := Eq29.fullFourthConstraint_reindex
      (V := V)
      (Static := Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition)
      B hB
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count
      (data.source.fourthResidualAfterThirdShear A hnormal data.hUsup)
      (fun source => MainTheorem.Eq30.restrictedSourceProduct
        data hnormal B F rows static source)
  symm
  rw [hreindex]
  unfold MainTheorem.Eq30.translatedRoleCoefficientSum
  apply Finset.sum_congr rfl
  intro fourthStatic _
  apply Finset.sum_congr rfl
  intro paper _
  unfold MainTheorem.Eq30.translatedRoleCoefficientProduct
  apply congrArg (fun source : MainTheorem.Eq30.PaperSource data V =>
    MainTheorem.Eq30.restrictedSourceProduct
      data hnormal B F rows static source)
  exact (MainTheorem.Eq30.translatedSource_eq_fullFourthResidualTranslation
    data hnormal fourthStatic paper).symm

/-- The common-live pullback with the complete fourth coefficient source: the live average of
the product of the four restricted row factors, pulled back along `K₁`, `K₂`, `K₃` and the full
`K4 ⊕ Static` map `fourthMapAfterThirdShear`. Unlike `paperRoleCommonLivePullback`, the fourth
factor uses the full map. -/
noncomputable def MainTheorem.Eq30.fullFourthRolePullback
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  Probability.avg (fun x : HVertex data.source.simultaneousLiveIndex V =>
    MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
      (Basis26.FirstRow.sourceMap data) static
      (tupleLinearMapAction
        (eq29ClearedK1Map data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) x) *
    MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
      (Basis26.SecondRow.sourceMap data hnormal) static
      (tupleLinearMapAction
        (eq29ClearedK2Map data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) x) *
    MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
      (Basis26.ThirdRow.sourceMap data hnormal) static
      (tupleLinearMapAction
        (eq29ClearedK3Map data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank
          data.source.a7ComplementCount data.source.delta1Count) x) *
    MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
      (data.fourthCoefficientSourceMap hnormal) static
      (tupleLinearMapAction
        (data.source.fourthMapAfterThirdShear A hnormal data.hUsup) x))

/-- Rearranges a frequency tuple `(f₄, f₃, f₂, f₁)`, with `f₄` on `K4 ⊕ Static`, into the complete
source `((f₁, f₂, f₃, f₄ ∘ Sum.inl), f₄ ∘ Sum.inr)`. -/
def MainTheorem.Eq30.fullFourthSourceOfFrequency
    {V Static : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (frequency :
      ((Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 ⊕ Static → V) ×
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V) ×
      (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) ×
    (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V))) :
    Eq29.FullFourthSource V Static sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 :=
  ((frequency.2.2.2, frequency.2.2.1, frequency.2.1,
    fun k => frequency.1 (Sum.inl k)),
    fun s => frequency.1 (Sum.inr s))

/-- The bijection between complete source tuples and the frequency tuples of the full common-live
Fourier expansion. Only the fourth source changes representation: its `K4` and static pieces are
combined by `Sum.elim`. -/
def MainTheorem.Eq30.fullFourthSourceFrequencyEquiv
    {V Static : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ} :
    Eq29.FullFourthSource V Static sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 ≃
      ((Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 ⊕ Static → V) ×
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V) ×
      (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) ×
    (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)) :=
  { toFun := fun source =>
      (Eq29.fullFourthFrequency source, source.1.2.2.1,
        source.1.2.1, source.1.1)
    invFun := MainTheorem.Eq30.fullFourthSourceOfFrequency
    left_inv := by
      intro source
      apply Prod.ext
      · apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · funext k
              rfl
      · funext s
        rfl
    right_inv := by
      intro frequency
      apply Prod.ext
      · funext coordinate
        cases coordinate with
        | inl k => rfl
        | inr s => rfl
      · rfl }

-- `maxHeartbeats` is raised: at the default, `whnf` times out on the bare `rfl`
-- closing this theorem.
set_option maxHeartbeats 300000 in
/-- The inverse of `fullFourthSourceFrequencyEquiv` is `fullFourthSourceOfFrequency`. -/
@[simp]
theorem MainTheorem.Eq30.fullFourthSourceFrequencyEquiv_symm_apply
    {V Static : Type*}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (frequency :
      ((Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          delta1 ⊕ Static → V) ×
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V) ×
      (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 → V) ×
    (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V))) :
    (MainTheorem.Eq30.fullFourthSourceFrequencyEquiv
        (V := V) (Static := Static)
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)).symm
        frequency =
      MainTheorem.Eq30.fullFourthSourceOfFrequency frequency := by
  rfl

-- `maxHeartbeats` is raised: at the default, `whnf` times out on this theorem's
-- statement.
set_option maxHeartbeats 500000 in
/-- If the live maps of the first three rows are `K₁`, `K₂`, `K₃` composed with their source maps,
the complete fourth common-live pullback equals the full-source constraint sum. -/
theorem MainTheorem.Eq30.fullFourthRolePullback_eq_fullSourceConstraint
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (hfirst : data.paperLiveMap (rows 0) =
      (Basis26.FirstRow.k1Map data).comp (Basis26.FirstRow.sourceMap data))
    (hsecond : data.paperLiveMap (rows 1) =
      (Basis26.SecondRow.k2Map data).comp
        (Basis26.SecondRow.sourceMap data hnormal))
    (hthird : data.paperLiveMap (rows 2) =
      (Basis26.ThirdRow.k3Map data).comp
        (Basis26.ThirdRow.sourceMap data hnormal)) :
    MainTheorem.Eq30.fullFourthRolePullback
        data hnormal F rows static =
      MainTheorem.Eq30.fullFourthSourceConstraintSum
        data hnormal B F rows static := by
  let F₁ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 0)
    (Basis26.FirstRow.sourceMap data) static
  let F₂ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 1)
    (Basis26.SecondRow.sourceMap data hnormal) static
  let F₃ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 2)
    (Basis26.ThirdRow.sourceMap data hnormal) static
  let F₄ := MainTheorem.Eq30.restrictedPaperRowFactor data F (rows 3)
    (data.fourthCoefficientSourceMap hnormal) static
  let residual := data.source.fourthResidualAfterThirdShear
    A hnormal data.hUsup
  let weight : MainTheorem.Eq30.PaperSource data V → ℝ := fun source =>
    MainTheorem.Eq30.restrictedSourceProduct
      data hnormal B F rows static source
  have hweight (source : MainTheorem.Eq30.PaperSource data V) :
      weight source =
        fourierCoeff B F₁ source.1.1 *
            fourierCoeff B F₂ source.1.2.1 *
          fourierCoeff B F₃ source.1.2.2.1 *
        fourierCoeff B F₄
          (data.source.completeFourthFrequency source) := by
    unfold weight F₁ F₂ F₃ F₄
    rw [MainTheorem.Eq30.restrictedSourceProduct_eq_partialCoefficients
      data hnormal B F rows static hfirst hsecond hthird source]
    rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
      data B F rows 2 (Basis26.ThirdRow.sourceMap data hnormal)
      (Basis26.ThirdRow.k3Map data) hthird
      (Basis26.ThirdRow.k3Map_injective data hnormal) static source.1.2.2.1]
    rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
      data B F rows 1 (Basis26.SecondRow.sourceMap data hnormal)
      (Basis26.SecondRow.k2Map data) hsecond
      (Basis26.SecondRow.k2Map_injective data) static source.1.2.1]
    rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_at_injectiveSource
      data B F rows 0 (Basis26.FirstRow.sourceMap data)
      (Basis26.FirstRow.k1Map data) hfirst
      (Basis26.FirstRow.k1Map_injective data) static source.1.1]
    ac_rfl
  have hpullback := MainTheorem.Eq30.avg_fullFourthPullback_eq_sourceConstraint
    (V := V) data hnormal B hB F₁ F₂ F₃ F₄
  dsimp only [F₁, F₂, F₃, F₄] at hpullback
  unfold MainTheorem.Eq30.fullFourthRolePullback
  rw [hpullback]
  unfold MainTheorem.Eq30.fullFourthSourceConstraintSum
    Eq29.fullFourthConstraintSum
  let frequencyEquiv :=
    MainTheorem.Eq30.fullFourthSourceFrequencyEquiv
      (V := V)
      (Static := Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition)
      (sigma1 := data.source.sharedA2.n1)
      (sigma2 := data.source.sharedA2.n2)
      (sigma3 := data.source.sharedA2.n3)
      (sigma4 := data.source.sharedA2.n4)
      (phi5 := data.source.sharedA2.n5)
      (phi6 := data.source.sharedA2.n6)
      (psi7a := data.source.a7Rank)
      (d0Right := data.source.a7ComplementCount)
      (delta1 := data.source.delta1Count)
  let frequencyType :=
    ((Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition → V) ×
      (Eq29.ClearedK3Index data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count → V) ×
    (Eq29.ClearedK2Index data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V) ×
  (Eq29.ClearedK1Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count → V))
  have hequiv :
      (∑ frequency : frequencyType,
          weight (frequencyEquiv.symm frequency) *
            Eq29.fullFourthConstraintIndicator
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count residual
              (frequencyEquiv.symm frequency)) =
        ∑ source, weight source *
          Eq29.fullFourthConstraintIndicator
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count residual source := by
    exact Equiv.sum_comp frequencyEquiv.symm
      (fun source => weight source *
        Eq29.fullFourthConstraintIndicator
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count residual source)
  calc
    _ = ∑ frequency : frequencyType,
          fourierCoeff B F₁ frequency.2.2.2 *
              fourierCoeff B F₂ frequency.2.2.1 *
            fourierCoeff B F₃ frequency.2.1 *
          fourierCoeff B F₄ frequency.1 *
            (if ∀ i,
                dualFrequencyAction
                    (eq29ClearedK1Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) frequency.2.2.2 i +
                  dualFrequencyAction
                    (eq29ClearedK2Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) frequency.2.2.1 i +
                dualFrequencyAction
                  (eq29ClearedK3Map data.source.sharedA2.n1
                    data.source.sharedA2.n2 data.source.sharedA2.n3
                    data.source.sharedA2.n4 data.source.sharedA2.n5
                    data.source.sharedA2.n6 data.source.a7Rank
                    data.source.a7ComplementCount
                    data.source.delta1Count) frequency.2.1 i +
              dualFrequencyAction
                (data.source.fourthMapAfterThirdShear
                  A hnormal data.hUsup) frequency.1 i = 0
              then 1 else 0) := by
      simp only [frequencyType, F₁, F₂, F₃, F₄,
        Fintype.sum_prod_type]
    _ = ∑ frequency : frequencyType,
          weight (frequencyEquiv.symm frequency) *
            Eq29.fullFourthConstraintIndicator
              data.source.sharedA2.n1 data.source.sharedA2.n2
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.sharedA2.n5 data.source.sharedA2.n6
              data.source.a7Rank data.source.a7ComplementCount
              data.source.delta1Count residual
              (frequencyEquiv.symm frequency) := by
      apply Finset.sum_congr rfl
      intro frequency _
      simp only [frequencyEquiv,
        MainTheorem.Eq30.fullFourthSourceFrequencyEquiv_symm_apply,
        MainTheorem.Eq30.fullFourthSourceOfFrequency]
      rw [hweight
        ((frequency.2.2.2, frequency.2.2.1, frequency.2.1,
          fun k => frequency.1 (Sum.inl k)),
          fun s => frequency.1 (Sum.inr s))]
      have hcomplete :
          data.source.completeFourthFrequency
              ((frequency.2.2.2, frequency.2.2.1, frequency.2.1,
                fun k => frequency.1 (Sum.inl k)),
                fun s => frequency.1 (Sum.inr s)) =
            frequency.1 := by
        funext coordinate
        cases coordinate with
        | inl k => rfl
        | inr s => rfl
      rw [hcomplete]
      rw [MainTheorem.Eq30.fullFourthConstraintIndicator_eq_commonLiveIndicator
        hnormal data.hUsup data.source]
      have hcommonEval :
          Basis26.Source.commonLiveFrequency hnormal data.hUsup data.source
              ((frequency.2.2.2, frequency.2.2.1, frequency.2.1,
                fun k => frequency.1 (Sum.inl k)),
                fun s => frequency.1 (Sum.inr s)) =
            fun live =>
              dualFrequencyAction
                    (eq29ClearedK1Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) frequency.2.2.2 live +
                dualFrequencyAction
                    (eq29ClearedK2Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) frequency.2.2.1 live +
                  dualFrequencyAction
                    (eq29ClearedK3Map data.source.sharedA2.n1
                      data.source.sharedA2.n2 data.source.sharedA2.n3
                      data.source.sharedA2.n4 data.source.sharedA2.n5
                      data.source.sharedA2.n6 data.source.a7Rank
                      data.source.a7ComplementCount
                      data.source.delta1Count) frequency.2.1 live +
                dualFrequencyAction
                  (data.source.fourthMapAfterThirdShear
                    A hnormal data.hUsup) frequency.1 live := by
        unfold Basis26.Source.commonLiveFrequency
        rw [hcomplete]
        funext live
        simp only [Pi.add_apply]
      rw [hcommonEval]
    _ = _ := by
      simpa only [weight, residual] using hequiv


end Grassmann.Pseudorandom
