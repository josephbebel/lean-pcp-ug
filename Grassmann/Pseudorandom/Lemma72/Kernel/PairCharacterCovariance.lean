import Grassmann.Pseudorandom.Lemma72.Disintegration.SourceCoordinateIdentity

/-!
# Pair characters under the coordinate change in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The source characters in the basis-(26) ("semantic")
and form-(18) ("raw") coordinates agree after the triangular coordinate change between them.
On both sides the coordinates split into *live* ones (the §7 variables `K₁, …, K₄`, which are
Fourier-expanded) and *static* ones (held fixed). For a pair of sources of one row (one matrix
`M_s`) with equal raw live frequency, the two live characters cancel and only the raw static
character remains (`semanticRowPairCharacter_eq_form18`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- A character on a sum index type `Static ⊕ Live` whose live frequency vanishes depends only
on the static coordinates. -/
theorem hCharacter_sum_static_of_live_zero
    {Static Live V : Type*} [Fintype Static] [Fintype Live]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (frequency assignment : Static ⊕ Live → V)
    (hlive : ∀ coordinate : Live, frequency (Sum.inr coordinate) = 0) :
    hCharacter B frequency assignment =
      hCharacter B
        (fun coordinate : Static => frequency (Sum.inl coordinate))
        (fun coordinate : Static => assignment (Sum.inl coordinate)) := by
  classical
  unfold hCharacter
  rw [Fintype.prod_sum_type]
  have hliveProduct :
      (∏ coordinate : Live,
        walsh B (frequency (Sum.inr coordinate))
          (assignment (Sum.inr coordinate))) = 1 := by
    apply Finset.prod_eq_one
    intro coordinate _
    rw [hlive coordinate]
    simp [walsh]
  rw [hliveProduct, mul_one]

/-- Equal raw live frequencies make the sum of two complete row frequencies
purely static in the form-(18) split. -/
theorem MainTheorem.Eq30.rawSourcePair_eq_staticSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s : Fin 4) (first second : Fin idx.1 → V)
    (hLive :
      termOneD1RowSourceLiveFrequency data s first =
        termOneD1RowSourceLiveFrequency data s second) :
    (fun coordinate =>
        Sum.elim
            (termOneD1RowSourceStaticFrequency data s first)
            (termOneD1RowSourceLiveFrequency data s first)
            (termOneReprSplit data coordinate) +
          Sum.elim
            (termOneD1RowSourceStaticFrequency data s second)
            (termOneD1RowSourceLiveFrequency data s second)
            (termOneReprSplit data coordinate)) =
      fun coordinate =>
        Sum.elim
          (fun staticCoordinate =>
            termOneD1RowSourceStaticFrequency data s first staticCoordinate +
              termOneD1RowSourceStaticFrequency data s second staticCoordinate)
          0 (termOneReprSplit data coordinate) := by
  funext coordinate
  generalize hcoordinate : termOneReprSplit data coordinate = splitCoordinate
  rcases splitCoordinate with staticCoordinate | liveCoordinate
  · simp
  · change
      termOneD1RowSourceLiveFrequency data s first liveCoordinate +
          termOneD1RowSourceLiveFrequency data s second liveCoordinate = 0
    rw [congrFun hLive liveCoordinate, add_self_eq_zero_of_f2]

/-- The form-(18) static assignment obtained by applying the primal coordinate
change to a semantic assignment whose live part is zero. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.form18StaticAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : data.source.simultaneousStaticIndex A → V) :
    termOneD1StaticIndex data → V :=
  fun coordinate =>
    tupleLinearMapAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (Sum.elim static 0)
      ((termOneReprSplit data).symm (Sum.inl coordinate))

/-- The semantic static character product of two sources in one row. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.semanticRowPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (static : data.source.simultaneousStaticIndex A → V) : ℝ :=
  hCharacter B
      (MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) s first)
      static *
    hCharacter B
      (MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) s second)
      static

/-- The raw static character of the summed source pair after transporting the
semantic static assignment to form-(18) coordinates. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.form18RowPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (static : data.source.simultaneousStaticIndex A → V) : ℝ :=
  hCharacter B
    (fun coordinate =>
      termOneD1RowSourceStaticFrequency data s first coordinate +
        termOneD1RowSourceStaticFrequency data s second coordinate)
    (MainTheorem.Eq30.form18StaticAssignment data hnormal static)

/-- The complete raw form-(18) character product of two sources, evaluated on
the assignment transported from semantic static coordinates. -/
@[irreducible]
noncomputable def MainTheorem.Eq30.form18FullRowPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (static : data.source.simultaneousStaticIndex A → V) : ℝ :=
  let assignment :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim static 0)
  hCharacter B
      (fun coordinate =>
        Sum.elim
          (termOneD1RowSourceStaticFrequency data s first)
          (termOneD1RowSourceLiveFrequency data s first)
          (termOneReprSplit data coordinate))
      assignment *
    hCharacter B
      (fun coordinate =>
        Sum.elim
          (termOneD1RowSourceStaticFrequency data s second)
          (termOneD1RowSourceLiveFrequency data s second)
          (termOneReprSplit data coordinate))
      assignment

/-- A semantic static character is the complete raw source character evaluated
on the transported assignment with zero semantic live coordinates. -/
theorem MainTheorem.Eq30.semanticStaticCharacter_eq_rawCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (source : Fin idx.1 → V)
    (static : data.source.simultaneousStaticIndex A → V) :
    hCharacter B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) s source)
        static =
      hCharacter B
        (fun coordinate =>
          Sum.elim
            (termOneD1RowSourceStaticFrequency data s source)
            (termOneD1RowSourceLiveFrequency data s source)
            (termOneReprSplit data coordinate))
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim static 0)) := by
  calc
    _ = hCharacter B
        (Sum.elim
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) s source)
          (MainTheorem.Eq30.paperRowSourceLiveFrequency data
            (data.paperRows hnormal) s source))
        (Sum.elim static 0) := by
      rw [hCharacter_sumElim]
      simp
    _ = _ := MainTheorem.Eq30.semanticSourceCharacter_eq_rawCharacter
      data hnormal B s source (Sum.elim static 0)

/-- The semantic static character product of two sources of row `s` equals the full raw
form-(18) character product on the transported assignment; no relation between the two raw live
frequencies is assumed. -/
theorem MainTheorem.Eq30.semanticRowPairCharacter_eq_form18Full
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (static : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.semanticRowPairCharacter
        data hnormal B s first second static =
      MainTheorem.Eq30.form18FullRowPairCharacter
        data hnormal B s first second static := by
  unfold MainTheorem.Eq30.semanticRowPairCharacter
    MainTheorem.Eq30.form18FullRowPairCharacter
  rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawCharacter
    data hnormal B s first static]
  rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawCharacter
    data hnormal B s second static]

/-- When two raw row sources have equal live frequency, their character product
depends only on the static projection of the assignment. -/
theorem MainTheorem.Eq30.rawSourcePairCharacter_eq_static
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (hLive :
      termOneD1RowSourceLiveFrequency data s first =
        termOneD1RowSourceLiveFrequency data s second)
    (assignment : Fin (Fintype.card data.form18BasisIndex) → V) :
    hCharacter B
        (fun coordinate =>
          Sum.elim
            (termOneD1RowSourceStaticFrequency data s first)
            (termOneD1RowSourceLiveFrequency data s first)
            (termOneReprSplit data coordinate))
        assignment *
      hCharacter B
        (fun coordinate =>
          Sum.elim
            (termOneD1RowSourceStaticFrequency data s second)
            (termOneD1RowSourceLiveFrequency data s second)
            (termOneReprSplit data coordinate))
        assignment =
      hCharacter B
        (fun staticCoordinate =>
          termOneD1RowSourceStaticFrequency data s first staticCoordinate +
            termOneD1RowSourceStaticFrequency data s second staticCoordinate)
        (fun staticCoordinate =>
          assignment ((termOneReprSplit data).symm (Sum.inl staticCoordinate))) := by
  rw [← hCharacter_add]
  rw [show
      (fun coordinate =>
          Sum.elim
              (termOneD1RowSourceStaticFrequency data s first)
              (termOneD1RowSourceLiveFrequency data s first)
              (termOneReprSplit data coordinate) +
            Sum.elim
              (termOneD1RowSourceStaticFrequency data s second)
              (termOneD1RowSourceLiveFrequency data s second)
              (termOneReprSplit data coordinate)) =
        fun coordinate =>
          Sum.elim
            (fun staticCoordinate =>
              termOneD1RowSourceStaticFrequency data s first staticCoordinate +
                termOneD1RowSourceStaticFrequency data s second staticCoordinate)
            0 (termOneReprSplit data coordinate) from
      MainTheorem.Eq30.rawSourcePair_eq_staticSum
        data s first second hLive]
  rw [hCharacter_comp_equiv B (termOneReprSplit data).symm]
  simp only [Equiv.apply_symm_apply]
  exact hCharacter_sum_static_of_live_zero B _ _ (by
    intro liveCoordinate
    simp)

/-- If the two sources `first`, `second` of row `s` have equal raw live frequency (`hLive`), the
semantic static character product equals the raw static character of the summed pair,
`form18RowPairCharacter`. -/
theorem MainTheorem.Eq30.semanticRowPairCharacter_eq_form18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (s : Fin 4) (first second : Fin idx.1 → V)
    (hLive :
      termOneD1RowSourceLiveFrequency data s first =
        termOneD1RowSourceLiveFrequency data s second)
    (static : data.source.simultaneousStaticIndex A → V) :
    MainTheorem.Eq30.semanticRowPairCharacter
        data hnormal B s first second static =
      MainTheorem.Eq30.form18RowPairCharacter
        data hnormal B s first second static := by
  unfold MainTheorem.Eq30.semanticRowPairCharacter
    MainTheorem.Eq30.form18RowPairCharacter
  rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawCharacter
    data hnormal B s first static]
  rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawCharacter
    data hnormal B s second static]
  rw [MainTheorem.Eq30.rawSourcePairCharacter_eq_static
    data B s first second hLive]
  unfold MainTheorem.Eq30.form18StaticAssignment
  rfl

end Grassmann.Pseudorandom
