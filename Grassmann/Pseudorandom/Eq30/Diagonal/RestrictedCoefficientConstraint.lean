import Grassmann.Pseudorandom.Eq30.Diagonal.NormalizedSource
import Grassmann.Pseudorandom.Eq30.Diagonal.ConstraintReindex

/-!
# The `K`-frequency sum with the fourth frequency split

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`, on which the
restrictions `λ_s` are Fourier-expanded; the *static* coordinates are the others. This file defines
`splitRestrictedCoefficientConstraint`, the signed sum of products of Fourier coefficients of the
four restrictions over `K₁`-, `K₂`-, `K₃`-, `K₄`-frequencies and a static frequency of the fourth
row with zero combined live frequency. It proves the finite Fubini step splitting a frequency on
`K₄ ⊕ Static` (the full coefficient index of `M₄`) into its two parts
(`sum_completeFourthFrequency`) and that the two ways of writing the zero-frequency condition agree
(`restrictedSourceFrequency_zero_iff_physical`); the *physical* form `physicalFourSourceFrequency`
is the combined live frequency computed with the row maps of basis (26). No Fourier coefficient is
expanded into a sum over row frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- Frequencies on the full coefficient index `K₄ ⊕ Static` of the fourth row. -/
abbrev MainTheorem.Eq30.CompleteFourthFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Basis26.FourthRow.CoefficientSplitIndex
    data.source.sharedA2 data.source.finePartition → V

/-- Frequency tuples `((K₁, K₂, K₃, K₄), static)` of equation (29): frequencies on the four `K`
indices together with a static frequency of the fourth row (`Eq29.FullFourthSource`). -/
abbrev MainTheorem.Eq30.PaperSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type v) :=
  Eq29.FullFourthSource V
    (Basis26.FourthRow.StaticIndex data.source.sharedA2
      data.source.finePartition)
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount data.source.delta1Count

/-- `normalizedCoefficientProduct` at a frequency tuple of `PaperSource`, with the fourth
frequency assembled on `K₄ ⊕ Static` by `completeFourthFrequency`. -/
noncomputable def MainTheorem.Eq30.restrictedSourceProduct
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
    (source : MainTheorem.Eq30.PaperSource data V) : ℝ := by
  classical
  exact MainTheorem.Eq30.normalizedCoefficientProduct
    data hnormal B F rows static (data.source.completeFourthFrequency source)
      source.1.1 source.1.2.1 source.1.2.2.1

/-- The sum over `K₁`-, `K₂`-, `K₃`-, `K₄`-frequencies and a static frequency of the fourth row of
`normalizedCoefficientProduct`, times the indicator that the combined live frequency
`physicalFourSourceFrequency` is zero. -/
noncomputable def MainTheorem.Eq30.splitRestrictedCoefficientConstraint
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
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ := by
  classical
  let K1 := Eq29.ClearedK1Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let K2 := Eq29.ClearedK2Index data.source.sharedA2.n1
    data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let K3 := Eq29.ClearedK3Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let K4 := Eq29.ClearedK4Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count
  let FourthStatic := Basis26.FourthRow.StaticIndex
    data.source.sharedA2 data.source.finePartition
  letI : Fintype (K1 → V) := Pi.instFintype
  letI : Fintype (K2 → V) := Pi.instFintype
  letI : Fintype (K3 → V) := Pi.instFintype
  letI : Fintype (K4 → V) := Pi.instFintype
  exact ∑ first : K1 → V, ∑ second : K2 → V,
    ∑ third : K3 → V, ∑ fourth : K4 → V,
      ∑ fourthStatic : FourthStatic → V,
        MainTheorem.Eq30.normalizedCoefficientProduct
              data hnormal B F rows static
              (Sum.elim fourth fourthStatic) first second third *
          if data.source.physicalFourSourceFrequency A hnormal data.hUsup
              ((first, second, third, fourth), fourthStatic) = 0
            then 1 else 0

/-- A sum over frequencies on `K₄ ⊕ Static` is the double sum over a `K₄`-frequency and a static
frequency of the fourth row. -/
theorem MainTheorem.Eq30.sum_completeFourthFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (weight : MainTheorem.Eq30.CompleteFourthFrequency data V → ℝ) :
    (∑ frequency, weight frequency) =
      ∑ fourth : Eq29.ClearedK4Index data.source.sharedA2.n1
          data.source.sharedA2.n2 data.source.sharedA2.n3
          data.source.sharedA2.n4 data.source.sharedA2.n5
          data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count → V,
        ∑ fourthStatic : Basis26.FourthRow.StaticIndex
            data.source.sharedA2 data.source.finePartition → V,
          weight (Sum.elim fourth fourthStatic) := by
  classical
  let K4 := Eq29.ClearedK4Index data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3
    data.source.sharedA2.n4 data.source.sharedA2.n5
    data.source.sharedA2.n6 data.source.a7Rank data.source.delta1Count
  let FourthStatic := Basis26.FourthRow.StaticIndex
    data.source.sharedA2 data.source.finePartition
  let completeFourthFintype :
      Fintype (MainTheorem.Eq30.CompleteFourthFrequency data V) :=
    inferInstance
  let splitFourth := Equiv.sumArrowEquivProdArrow K4 FourthStatic V
  calc
    (∑ frequency, weight frequency) =
        ∑ pair, weight (splitFourth.symm pair) :=
      (@Equiv.sum_comp
        ((K4 → V) × (FourthStatic → V))
        (MainTheorem.Eq30.CompleteFourthFrequency data V) ℝ
        inferInstance completeFourthFintype inferInstance
        splitFourth.symm weight).symm
    _ = ∑ fourth : K4 → V, ∑ fourthStatic : FourthStatic → V,
        weight (Sum.elim fourth fourthStatic) := by
      rw [Fintype.sum_prod_type]
      rfl

/-- Reversing four summands does not change their sum. -/
theorem MainTheorem.Eq30.reverseFourSum_eq
    {G : Type*} [AddCommMonoid G] (first second third fourth : G) :
    fourth + third + second + first =
      first + second + third + fourth := by
  ac_rfl

/-- `dualFrequencyAction` does not depend on the `Fintype` instance on the coefficient index. -/
theorem MainTheorem.Eq30.dualFrequencyAction_fintypeIrrel
    {κ ι V : Type*} [AddCommMonoid V] [Module F2 V]
    (fintype₁ fintype₂ : Fintype κ)
    (decidableEq₁ decidableEq₂ : DecidableEq κ)
    (map : (κ → F2) →ₗ[F2] (ι → F2)) (frequency : κ → V) :
    @dualFrequencyAction κ ι V fintype₁ decidableEq₁ inferInstance
        inferInstance map frequency =
      @dualFrequencyAction κ ι V fintype₂ decidableEq₂ inferInstance
        inferInstance map frequency := by
  cases Subsingleton.elim fintype₁ fintype₂
  cases Subsingleton.elim decidableEq₁ decidableEq₂
  rfl

/-- For a frequency tuple of `PaperSource`, the combined live frequency
`normalizedSourceFrequency` vanishes if and only if `physicalFourSourceFrequency` does. -/
theorem MainTheorem.Eq30.restrictedSourceFrequency_zero_iff_physical
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : MainTheorem.Eq30.PaperSource data V) :
    MainTheorem.Eq30.normalizedSourceFrequency data hnormal
        (data.source.completeFourthFrequency source, source.1.1,
          source.1.2.1, source.1.2.2.1) = 0 ↔
      data.source.physicalFourSourceFrequency A hnormal data.hUsup source = 0 := by
  classical
  let firstLive := dualFrequencyAction
    (eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count) source.1.1
  let secondLive := dualFrequencyAction
    (eq29ClearedK2Map data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count) source.1.2.1
  let thirdLive := dualFrequencyAction
    (data.source.thirdRowMap A) source.1.2.2.1
  let fourthLive := dualFrequencyAction
    (data.source.fourthSourceLiveMap A hnormal data.hUsup)
      (data.source.completeFourthFrequency source)
  have hnormalized :
      MainTheorem.Eq30.normalizedSourceFrequency data hnormal
          (data.source.completeFourthFrequency source, source.1.1,
            source.1.2.1, source.1.2.2.1) =
        fourthLive + thirdLive + secondLive + firstLive := by
    rw [MainTheorem.Eq30.normalizedSourceFrequency]
    unfold Basis26.FirstRow.k1Map Basis26.SecondRow.k2Map
      Basis26.ThirdRow.k3Map
    simp only [firstLive, secondLive, thirdLive, fourthLive]
  have hphysical :
      data.source.physicalFourSourceFrequency A hnormal data.hUsup source =
        firstLive + secondLive + thirdLive + fourthLive := by
    rw [Basis26.Source.physicalFourSourceFrequency]
    rw [show dualFrequencyAction
          (eq29ClearedK1Map data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) source.1.1 =
        firstLive from rfl]
    rw [show dualFrequencyAction
          (eq29ClearedK2Map data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
            data.source.a7ComplementCount data.source.delta1Count) source.1.2.1 =
        secondLive from rfl]
    rw [show dualFrequencyAction
          (data.source.thirdRowMap A) source.1.2.2.1 =
        thirdLive from rfl]
    apply congrArg (firstLive + secondLive + thirdLive + ·)
    unfold fourthLive
    apply MainTheorem.Eq30.dualFrequencyAction_fintypeIrrel
      (κ := Basis26.FourthRow.CoefficientSplitIndex
        data.source.sharedA2 data.source.finePartition)
      (ι := data.source.simultaneousLiveIndex) (V := V)
  have hfrequency :
      MainTheorem.Eq30.normalizedSourceFrequency data hnormal
          (data.source.completeFourthFrequency source, source.1.1,
            source.1.2.1, source.1.2.2.1) =
        data.source.physicalFourSourceFrequency A hnormal data.hUsup source :=
    hnormalized.trans ((MainTheorem.Eq30.reverseFourSum_eq
      firstLive secondLive thirdLive fourthLive).trans hphysical.symm)
  rw [hfrequency]

end Grassmann.Pseudorandom
