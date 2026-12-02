import Grassmann.Pseudorandom.Basis26.FirstRowSupport.Basic
import Grassmann.Pseudorandom.Basis26.Migrated.FirstCoeff
import Grassmann.Pseudorandom.Basis26.ThirdRow.Routing
import Grassmann.Pseudorandom.Eq30.IndicatorReshape.TermOnePointwiseDomination
import Grassmann.Pseudorandom.Lemma72.M1Restriction
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm
import Grassmann.Pseudorandom.RowSpace.AvoidFirstCardinality
import Grassmann.Pseudorandom.Theorem215.TermOne.PrefixArithmetic

/-!
# Coefficient maps in the basis (26) coordinates

Definitions for Term₁ of the Cauchy–Schwarz bound (30), which pairs `λ₁` (matrix `M₁`) with `λ₃`
(`M₃`), in the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The coordinates split into *static* ones, held
fixed in §7 (`CleanKAmbientStaticIndex`), and *live* ones, the variables of the `K_s` expansions
(`CleanKVariableIndex`). A Term₁ role tuple `(shared, left, freq)` consists of the Lemma 7.2
frequency blocks `shared = (W,Y,D)`, `left = (Q,N,P,T)` and `freq = (Z,B)` of equation (29).
The `K₃` source of `λ₃` reads the slots `A1, …, A4` (the live copies `a_{Σ₁}, …, a_{Σ₄}`, not the
families of basis (19)) and `PQ0`, `PQ0pp`, `PQ1` (the coordinates `(p+q)_{Δ₀'}`, `(p+q)_{Δ₀''}`,
`(p+q)_{Δ₁}`); the `K₃TargetP` coordinates are the live coordinates these slots hit, with the
`(p+q)` slots read on their `p` copies (`eq29ClearedK3TargetP`).

* `Basis26.NormalForm.reprCoeffFullRowRankMap`: the row maps `C s` of the normal form, read in
  the coordinates of the basis `form18Basis`, as a `FullRowRankMap`.
* `termOneCreprFin`, `termOneReprSplit`: the same map with its index relabelled as
  `Fin (card form18BasisIndex)`, and the split of that index into static and live coordinates.
* `termOneLiveFreqOfRoles`, `termOneThirdLiveFreqOfRoles`, `termOneK1SourceOfRoles`,
  `termOneK3SourceOfRoles`: the frequencies determined by a Term₁ role tuple
  `(shared, left, freq)`.
* `termOneK1OnK3TargetPOfRoles`: the first-factor K₁ frequency on the third-factor `K₃TargetP`
  coordinates.

The remaining lemmas evaluate the K₃ source slot by slot, show that it determines the shared and
`(Z,B)` blocks, and derive the role constraints
`termOneK1OnK3TargetP_sum_eq_K3SourceOfRoles_constraints`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v

/--
The coefficient map of the normal form in basis (26) coordinates, as a `FullRowRankMap`: the row
map `data.HN.normalForm.C s` into the four-rowspace ambient `Fin (fourRowSpaceDim A)`, followed by
the change of basis `form18Basis.repr` and `Finsupp.linearEquivFunOnFinite`, so that its values
lie in `form18BasisIndex → F2`.

It is built with `FullRowRankMap.codomainLinEquivAction`, so injectivity is inherited and the
pair-square invariance `tupleLinearMapAction_codomainLinEquivAction` applies. Unlike
`codomainEquivAction`, which relabels the codomain index along an equivalence, this is a linear
change of basis.
-/
noncomputable def Basis26.NormalForm.reprCoeffFullRowRankMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4) :
    FullRowRankMap (Fin i) data.form18BasisIndex := by
  letI := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  exact FullRowRankMap.codomainLinEquivAction
    (data.form18Basis.repr.trans
      (Finsupp.linearEquivFunOnFinite F2 F2 data.form18BasisIndex))
    (data.HN.normalForm.C s)

/--
As a linear map, `data.reprCoeffFullRowRankMap s` is the coefficient map
`data.reprCoeffMapFun s`; the two agree by `rfl`.
-/
@[simp] theorem Basis26.NormalForm.coe_reprCoeffFullRowRankMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) (s : Fin 4) :
    ((data.reprCoeffFullRowRankMap s :
        FullRowRankMap (Fin i) data.form18BasisIndex) :
      (Fin i → F2) →ₗ[F2] (data.form18BasisIndex → F2)) =
      data.reprCoeffMapFun s := by
  rfl

/--
An enumeration `data.form18BasisIndex ≃ Fin (card form18BasisIndex)` of the basis index, used to
present the coefficient maps with the index type `Fin d` required by
`CommonAmbient.Factor.commonAmbientFactor`.
-/
def termOneReprAmbientEquiv {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] :
    data.form18BasisIndex ≃ Fin (Fintype.card data.form18BasisIndex) :=
  Fintype.equivFin data.form18BasisIndex

/--
The coefficient map `data.reprCoeffFullRowRankMap s` with its codomain index relabelled to
`Fin (card form18BasisIndex)` along `termOneReprAmbientEquiv`. Its `dualFrequencyAction` is
`data.reprCoeffMapFun s` precomposed with the inverse relabelling
(`FullRowRankMap.dualFrequencyAction_codomainEquivAction`).
-/
def termOneCreprFin {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] (s : Fin 4) :
    FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex)) :=
  FullRowRankMap.codomainEquivAction (termOneReprAmbientEquiv data)
    (data.reprCoeffFullRowRankMap s)

/--
The split of the relabelled index `Fin (card form18BasisIndex)` into static and live
coordinates: the block split
`data.blockSplitEquiv : form18BasisIndex ≃ CleanKAmbientStaticIndex ⊕ CleanKVariableIndex`
composed with the inverse of `termOneReprAmbientEquiv`.
-/
def termOneReprSplit {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] :
    Fin (Fintype.card data.form18BasisIndex) ≃
      CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 :=
  (termOneReprAmbientEquiv data).symm.trans data.blockSplitEquiv

/--
The live frequency determined by a Term₁ role tuple `(shared, left, freq)`: the cleared `λ₁`
frequency `T1` of §7, applied to the forced-product frequency obtained from the tuple through
`forcedProductEquivTermOneRoles`. It is a function on the live index `CleanKVariableIndex`.
-/
def termOneLiveFreqOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  Eq29.ClearedFrequency.T1
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The cleared `λ₃` frequency `T3` of §7 determined by a Term₁ role tuple `(shared, left, freq)`,
defined like `termOneLiveFreqOfRoles` with `T3` in place of `T1`. It reads the shared
`(W,Y,D)` block, the residual `(Z,B)` block, and the slots `S0`, `X1`, which are zero for a
forced-product frequency. It is the live-frequency counterpart of `termOneK3SourceOfRoles`.
-/
def termOneThirdLiveFreqOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  Eq29.ClearedFrequency.T3
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The K₁ source frequency determined by a Term₁ role tuple: `eq29ClearedK1SourceOf` applied to the
forced-product frequency of `(shared, left, freq)`. It is a function on the seven K₁ coordinate
blocks, and it is the value to which the Term₁ condition constrains
`dualFrequencyAction m1K1SourceMap x`. -/
def termOneK1SourceOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
  eq29ClearedK1SourceOf
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The K₃ source frequency determined by a Term₁ role tuple: `eq29ClearedK3SourceOf` applied to the
forced-product frequency of `(shared, left, freq)`. Unlike the K₁ source, it reads the residual
`(Z,B)` block; it has the zero coordinates `S0 = 0`, `X1 = 0` and does not depend on the
private-left role (`termOneK3SourceOfRoles_left_irrel`).
-/
def termOneK3SourceOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
  eq29ClearedK3SourceOf
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The first-factor K₁ frequency on the third-factor `K₃TargetP` coordinates, defined by cases:
zero on the four `A`-slots of the `AYZ` copies, and `left.Q`, `shared.D`, `left.N` on the three
shared `P` slots.
-/
def termOneK1OnK3TargetPOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Zero V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1 → V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl _))) => 0
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr _))) => 0
  | Sum.inl (Sum.inl (Sum.inr _)) => 0
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl (Sum.inl i)) => left.Q i
  | Sum.inr (Sum.inl (Sum.inr i)) => shared.D i
  | Sum.inr (Sum.inr i) => left.N i

/-- The Term₁ K₃ source `termOneK3SourceOfRoles` does not depend on the private-left role block. -/
theorem termOneK3SourceOfRoles_left_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneK3SourceOfRoles data shared left freq =
      termOneK3SourceOfRoles data shared left' freq := by
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]

/-- On the slot `A1` (`a_{Σ₁}`), the K₃ source of a role tuple is the shared `W` block. -/
theorem termOneK3SourceOfRoles_A1 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.sigma1) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) =
      shared.W i := by
  rfl

/-- On the slot `A2` (`a_{Σ₂}`), the K₃ source of a role tuple is the shared `Y` block. -/
theorem termOneK3SourceOfRoles_A2 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.sigma2) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =
      shared.Y i := by
  rfl

/-- On the slot `A3` (`a_{Σ₃}`), the K₃ source of a role tuple is the residual `Z` block. -/
theorem termOneK3SourceOfRoles_A3 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.sigma3) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inl (Sum.inl (Sum.inr i))) =
      freq.Z i := by
  rfl

/-- On the slot `A4` (`a_{Σ₄}`), the K₃ source of a role tuple is the residual `B` block. -/
theorem termOneK3SourceOfRoles_A4 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.sigma4) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inl (Sum.inr i)) =
      freq.B i := by
  rfl

/-- On the slot `PQ0` (`(p+q)_{Δ₀'}`), the K₃ source of a role tuple is zero (`S0 = 0`). -/
theorem termOneK3SourceOfRoles_PQ0 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.psi7a) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inr (Sum.inl (Sum.inl i))) =
      0 := by
  rfl

/-- On the slot `PQ0pp` (`(p+q)_{Δ₀''}`), the K₃ source of a role tuple is the shared `D`
block. -/
theorem termOneK3SourceOfRoles_PQ0pp {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.d0Right) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inr (Sum.inl (Sum.inr i))) =
      shared.D i := by
  rfl

/-- On the slot `PQ1` (`(p+q)_{Δ₁}`), the K₃ source of a role tuple is zero (`X1 = 0`). -/
theorem termOneK3SourceOfRoles_PQ1 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) (i : Fin data.HN.carriers.delta1) :
    termOneK3SourceOfRoles data shared left freq
        (Sum.inr (Sum.inr i)) =
      0 := by
  rfl

/--
The Term₁ K₃ source determines the shared `(W,Y,D)` block and the residual `(Z,B)` block: if
`termOneK3SourceOfRoles data shared left freq = termOneK3SourceOfRoles data shared' left' freq'`,
then `shared = shared'` and `freq = freq'`. The private-left block is not read
(`termOneK3SourceOfRoles_left_irrel`).
-/
theorem termOneK3SourceOfRoles_injective_shared_freq {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq freq' : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (h : termOneK3SourceOfRoles data shared left freq =
        termOneK3SourceOfRoles data shared' left' freq') :
    shared = shared' ∧ freq = freq' := by
  classical
  obtain ⟨W, Y, D⟩ := shared
  obtain ⟨W', Y', D'⟩ := shared'
  obtain ⟨Z, Bfreq⟩ := freq
  obtain ⟨Z', Bfreq'⟩ := freq'
  have hslot : ∀ k,
      termOneK3SourceOfRoles data ⟨W, Y, D⟩ left ⟨Z, Bfreq⟩ k =
        termOneK3SourceOfRoles data ⟨W', Y', D'⟩ left' ⟨Z', Bfreq'⟩ k :=
    fun k => congrFun h k
  have hW : W = W' := by
    funext i
    simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
  have hY : Y = Y' := by
    funext i
    simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  have hZ : Z = Z' := by
    funext i
    simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inr i)))
  have hB : Bfreq = Bfreq' := by
    funext i
    simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inl (Sum.inr i))
  have hD : D = D' := by
    funext i
    simpa [termOneK3SourceOfRoles, eq29ClearedK3SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles] using
      hslot (Sum.inr (Sum.inl (Sum.inr i)))
  exact ⟨by rw [hW, hY, hD], by rw [hZ, hB]⟩

/--
If the sum of two first-factor readouts `termOneK1OnK3TargetPOfRoles` equals a K₃ source tuple
`termOneK3SourceOfRoles data shared3 left3 freq3`, then `shared3.W = 0`, `shared3.Y = 0`,
`freq3.Z = 0`, `freq3.B = 0`, `left1.Q = left2.Q`, `left1.N = left2.N`, and
`shared3.D = shared1.D + shared2.D`. The `A`-slots of the readouts are zero, which gives the first
four; the `PQ0` and `PQ1` slots, where the K₃ source is zero, give the `Q` and `N` equalities; and
the `PQ0pp` slot gives the `D` identity.
-/
theorem termOneK1OnK3TargetP_sum_eq_K3SourceOfRoles_constraints
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared1 shared2 shared3 : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 left3 : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1 data.HN.carriers.phi5
      data.HN.carriers.phi6)
    (freq3 : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (h :
      (fun k =>
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k) =
        termOneK3SourceOfRoles data shared3 left3 freq3) :
    shared3.W = 0 ∧ shared3.Y = 0 ∧ freq3.Z = 0 ∧ freq3.B = 0 ∧
      left1.Q = left2.Q ∧ left1.N = left2.N ∧
        shared3.D = fun i => shared1.D i + shared2.D i := by
  classical
  have hslot :
      ∀ k,
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
            termOneK1OnK3TargetPOfRoles data shared2 left2 k =
          termOneK3SourceOfRoles data shared3 left3 freq3 k :=
    fun k => congrFun h k
  have hW : shared3.W = 0 := by
    funext i
    have hi := hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
    rw [termOneK3SourceOfRoles_A1 data shared3 left3 freq3 i] at hi
    simpa [termOneK1OnK3TargetPOfRoles] using hi.symm
  have hY : shared3.Y = 0 := by
    funext i
    have hi := hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    rw [termOneK3SourceOfRoles_A2 data shared3 left3 freq3 i] at hi
    simpa [termOneK1OnK3TargetPOfRoles] using hi.symm
  have hZ : freq3.Z = 0 := by
    funext i
    have hi := hslot (Sum.inl (Sum.inl (Sum.inr i)))
    rw [termOneK3SourceOfRoles_A3 data shared3 left3 freq3 i] at hi
    simpa [termOneK1OnK3TargetPOfRoles] using hi.symm
  have hB : freq3.B = 0 := by
    funext i
    have hi := hslot (Sum.inl (Sum.inr i))
    rw [termOneK3SourceOfRoles_A4 data shared3 left3 freq3 i] at hi
    simpa [termOneK1OnK3TargetPOfRoles] using hi.symm
  have hQ : left1.Q = left2.Q := by
    funext i
    have hi := hslot (Sum.inr (Sum.inl (Sum.inl i)))
    rw [termOneK3SourceOfRoles_PQ0 data shared3 left3 freq3 i] at hi
    exact (add_eq_zero_iff_eq_of_f2 (left1.Q i) (left2.Q i)).mp
      (by simpa [termOneK1OnK3TargetPOfRoles] using hi)
  have hN : left1.N = left2.N := by
    funext i
    have hi := hslot (Sum.inr (Sum.inr i))
    rw [termOneK3SourceOfRoles_PQ1 data shared3 left3 freq3 i] at hi
    exact (add_eq_zero_iff_eq_of_f2 (left1.N i) (left2.N i)).mp
      (by simpa [termOneK1OnK3TargetPOfRoles] using hi)
  have hD : shared3.D = fun i => shared1.D i + shared2.D i := by
    funext i
    have hi := hslot (Sum.inr (Sum.inl (Sum.inr i)))
    rw [termOneK3SourceOfRoles_PQ0pp data shared3 left3 freq3 i] at hi
    simpa [termOneK1OnK3TargetPOfRoles] using hi.symm
  exact ⟨hW, hY, hZ, hB, hQ, hN, hD⟩

end Grassmann.Pseudorandom
