import Grassmann.Pseudorandom.Eq30.Diagonal.PartialFourierTransport
import Grassmann.Pseudorandom.Eq30.RowSource

/-!
# Basis-(26) and form-(18) coordinates of a row source

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30). A source
frequency `source` transported through the `s`-th row (the matrix `A s`, the paper's `M_{s+1}`)
has a static part (on the coordinates held fixed) and a live part (on the variables that §7
Fourier-expands) in two coordinate systems: the basis-(26) coordinates
(`paperRowSourceStaticFrequency`, `paperRowSourceLiveFrequency`) and the form-(18) coordinates
(`termOneD1RowSourceStaticFrequency`, `termOneD1RowSourceLiveFrequency`, assembled through the
splitting `termOneReprSplit`). The two complete frequency vectors correspond under the dual of the
coordinate change `form18ToBasis26CoordinateEquiv`, and hence so do the associated characters.
The static and live parts are not matched separately: the coordinate change is triangular and may
mix them.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The basis-(26) frequency vector of a row source (static and live parts together), pulled back
along the inverse of `form18ToBasis26CoordinateEquiv`, is the form-(18) frequency vector whose
static and live parts are `termOneD1RowSourceStaticFrequency` and
`termOneD1RowSourceLiveFrequency`. -/
theorem MainTheorem.Eq30.semanticSourceFrequency_eq_rawSplit
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (s : Fin 4) (source : Fin idx.1 → V) :
    dualFrequencyAction
        (data.form18ToBasis26CoordinateEquiv hnormal).symm.toLinearMap
        (Sum.elim
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) s source)
          (MainTheorem.Eq30.paperRowSourceLiveFrequency data
            (data.paperRows hnormal) s source)) =
      fun coordinate =>
        Sum.elim
          (termOneD1RowSourceStaticFrequency data s source)
          (termOneD1RowSourceLiveFrequency data s source)
          (termOneReprSplit data coordinate) := by
  rw [MainTheorem.Eq30.form18FiberFrequency_of_paperSource
    data hnormal s source]
  funext coordinate
  generalize hcoordinate :
    termOneReprSplit data coordinate = splitCoordinate
  rcases splitCoordinate with staticCoordinate | liveCoordinate
  · have hcoordinate' :
        coordinate =
          (termOneReprSplit data).symm (Sum.inl staticCoordinate) := by
      apply (termOneReprSplit data).injective
      rw [hcoordinate, (termOneReprSplit data).apply_symm_apply]
    rw [hcoordinate']
    rfl
  · have hcoordinate' :
        coordinate =
          (termOneReprSplit data).symm (Sum.inr liveCoordinate) := by
      apply (termOneReprSplit data).injective
      rw [hcoordinate, (termOneReprSplit data).apply_symm_apply]
    rw [hcoordinate']
    rfl

/-- The character of a row source's basis-(26) frequency vector at an assignment equals the
character of its form-(18) frequency vector at the assignment transformed by
`form18ToBasis26CoordinateEquiv`. -/
theorem MainTheorem.Eq30.semanticSourceCharacter_eq_rawCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (source : Fin idx.1 → V)
    (assignment : data.source.simultaneousSplitIndex A → V) :
    hCharacter B
        (Sum.elim
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) s source)
          (MainTheorem.Eq30.paperRowSourceLiveFrequency data
            (data.paperRows hnormal) s source))
        assignment =
      hCharacter B
        (fun coordinate =>
          Sum.elim
            (termOneD1RowSourceStaticFrequency data s source)
            (termOneD1RowSourceLiveFrequency data s source)
            (termOneReprSplit data coordinate))
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          assignment) := by
  rw [data.paperSourceFrequency_eq_form18Action hnormal s source]
  have hraw :
      dualFrequencyAction
          ((termOneCreprFin data s :
            FullRowRankMap
              (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2))
          source =
        fun coordinate =>
          Sum.elim
            (termOneD1RowSourceStaticFrequency data s source)
            (termOneD1RowSourceLiveFrequency data s source)
            (termOneReprSplit data coordinate) := by
    rw [← MainTheorem.Eq30.semanticSourceFrequency_eq_rawSplit
      data hnormal s source]
    rw [MainTheorem.Eq30.form18FiberFrequency_of_paperSource
      data hnormal s source]
  rw [hraw]
  exact (hCharacter_tupleLinearMapAction B
    (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
    (fun coordinate =>
      Sum.elim
        (termOneD1RowSourceStaticFrequency data s source)
        (termOneD1RowSourceLiveFrequency data s source)
        (termOneReprSplit data coordinate))
    assignment).symm

end Grassmann.Pseudorandom
