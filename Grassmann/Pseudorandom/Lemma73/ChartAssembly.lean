import Grassmann.Pseudorandom.Lemma73.PrivateSupport

/-!
# Lemma 7.3: ingredients of the row-4 chart

Ingredients of the row-4 chart presentation `termTwoHoistedChartFiber` in the proof of Lemma 7.3
of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect expansion" (ECCC
TR18-006): the count transport of the Term2 role tails, the `K₄` slot of the translated paper
source, the static shift induced by the key alone with its three windows, and the private readout
of row 4 in shift form.

## Main results

* the Term2 role-tail count transport (`termTwoSharedTail_cast`, `termTwoLeftTail_cast`,
  `termTwoSharedTail_countEquiv_symm`, `termTwoLeftTail_countEquiv_symm`,
  `termTwoRoleTail_countEquiv_symm`), the analogue of the row-1 transport in
  `Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor`;
* `termTwoSourcePaper_k4_eq`: the residual translation fixes the `K₄` source, so the `M₄`
  frequency of `paperRoleTranslatedSource` is the paper `K₄` role source;
* the three windows of the key-only static shift (`m4HoistedKeyShift`/`…Prefix`/`…QtTranslate`/
  `…RoleShift`, `m4HoistedKeyShift_eq_append`, `m4HoistedLayoutShift`, `…_add`);
* the row-4 private readout in shift form, `m4FinalPrivateStaticShift` and
  `m4HoistedPrivateShift_exists_append`, built from `Grassmann.Pseudorandom.Lemma73.PrivateSupport`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-! ## The Term2 role-tail count transport -/

/-- Casting a shared `(W,Z,P,Q)` record along an equality of its four counts
does not change its tail readout. -/
theorem termTwoSharedTail_cast {V : Type v} {a b c d a' b' c' d' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (h : Eq29.ClearedFrequency.TermTwoShared V a b c d =
      Eq29.ClearedFrequency.TermTwoShared V a' b' c' d')
    (s : Eq29.ClearedFrequency.TermTwoShared V a b c d)
    (j : Fin (a' + b' + c' + d')) (j' : Fin (a + b + c + d))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termTwoSharedTail (cast h s) j = termTwoSharedTail s j' := by
  subst ha; subst hb; subst hc; subst hd
  have hs : cast h s = s := rfl
  rw [hs]
  exact congrArg (termTwoSharedTail s) (Fin.ext hjj)

/-- Casting a private-left `(Y,B,T,N)` record along an equality of its four
counts does not change its tail readout. -/
theorem termTwoLeftTail_cast {V : Type v} {a b c d a' b' c' d' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (h : Eq29.ClearedFrequency.TermTwoLeft V a b c d =
      Eq29.ClearedFrequency.TermTwoLeft V a' b' c' d')
    (s : Eq29.ClearedFrequency.TermTwoLeft V a b c d)
    (j : Fin (a' + b' + c' + d')) (j' : Fin (a + b + c + d))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termTwoLeftTail (cast h s) j = termTwoLeftTail s j' := by
  subst ha; subst hb; subst hc; subst hd
  have hs : cast h s = s := rfl
  rw [hs]
  exact congrArg (termTwoLeftTail s) (Fin.ext hjj)

/-- The Term2 shared tail is unchanged by the count transport `termTwoSharedCountEquiv`. -/
theorem MainTheorem.Eq30.termTwoSharedTail_countEquiv_symm
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (j : Fin (data.source.sharedA2.n1 + data.source.sharedA2.n3 +
      data.source.sharedA2.n5 + data.source.a7Rank))
    (j' : Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
      data.HN.carriers.phi5 + data.HN.carriers.psi7a))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termTwoSharedTail
        ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared) j =
      termTwoSharedTail shared j' := by
  have hcast : (MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared =
      cast (by rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma3_eq,
        data.countsMatch.phi5_eq, data.countsMatch.psi7a_eq]) shared := rfl
  rw [hcast]
  exact termTwoSharedTail_cast data.countsMatch.sigma1_eq
    data.countsMatch.sigma3_eq data.countsMatch.phi5_eq
    data.countsMatch.psi7a_eq _ shared j j' hjj

/-- The Term2 private-left tail is unchanged by the count transport `termTwoLeftCountEquiv`. -/
theorem MainTheorem.Eq30.termTwoLeftTail_countEquiv_symm
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (j : Fin (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
      data.source.sharedA2.n6 + data.source.delta1Count))
    (j' : Fin (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
      data.HN.carriers.phi6 + data.HN.carriers.delta1))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    termTwoLeftTail
        ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm left) j =
      termTwoLeftTail left j' := by
  have hcast : (MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm left =
      cast (by rw [data.countsMatch.sigma2_eq, data.countsMatch.sigma4_eq,
        data.countsMatch.phi6_eq, data.countsMatch.delta1_eq]) left := rfl
  rw [hcast]
  exact termTwoLeftTail_cast data.countsMatch.sigma2_eq
    data.countsMatch.sigma4_eq data.countsMatch.phi6_eq
    data.countsMatch.delta1_eq _ left j j' hjj

/-- The complete Term2 role tail is unchanged by the count transport. -/
theorem MainTheorem.Eq30.termTwoRoleTail_countEquiv_symm
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (j : Fin ((data.source.sharedA2.n1 + data.source.sharedA2.n3 +
        data.source.sharedA2.n5 + data.source.a7Rank) +
      (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
        data.source.sharedA2.n6 + data.source.delta1Count)))
    (j' : Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
        data.HN.carriers.phi6 + data.HN.carriers.delta1)))
    (hjj : (j : ℕ) = (j' : ℕ)) :
    Fin.append
        (termTwoSharedTail
          ((MainTheorem.Eq30.termTwoSharedCountEquiv data V).symm shared))
        (termTwoLeftTail
          ((MainTheorem.Eq30.termTwoLeftCountEquiv data V).symm left)) j =
      Fin.append (termTwoSharedTail shared) (termTwoLeftTail left) j' := by
  have h1 : data.HN.carriers.sigma1 = data.source.sharedA2.n1 :=
    data.countsMatch.sigma1_eq
  have h2 : data.HN.carriers.sigma2 = data.source.sharedA2.n2 :=
    data.countsMatch.sigma2_eq
  have h3 : data.HN.carriers.sigma3 = data.source.sharedA2.n3 :=
    data.countsMatch.sigma3_eq
  have h4 : data.HN.carriers.sigma4 = data.source.sharedA2.n4 :=
    data.countsMatch.sigma4_eq
  have h5 : data.HN.carriers.phi5 = data.source.sharedA2.n5 :=
    data.countsMatch.phi5_eq
  have h6 : data.HN.carriers.phi6 = data.source.sharedA2.n6 :=
    data.countsMatch.phi6_eq
  have h7 : data.HN.carriers.psi7a = data.source.a7Rank :=
    data.countsMatch.psi7a_eq
  have hde : data.HN.carriers.delta1 = data.source.delta1Count :=
    data.countsMatch.delta1_eq
  by_cases hlt : (j : ℕ) < data.source.sharedA2.n1 + data.source.sharedA2.n3 +
      data.source.sharedA2.n5 + data.source.a7Rank
  · rw [finAppend_apply_of_lt _ _ j hlt,
      finAppend_apply_of_lt _ _ j' (by omega)]
    exact MainTheorem.Eq30.termTwoSharedTail_countEquiv_symm
      data shared _ _ hjj
  · have hjlt := j.isLt
    have hjlt' := j'.isLt
    rw [finAppend_apply_of_ge _ _ j (by omega) (by omega),
      finAppend_apply_of_ge _ _ j' (by omega) (by omega)]
    exact MainTheorem.Eq30.termTwoLeftTail_countEquiv_symm
      data left _ _ (by simp only []; omega)

/-! ## The `K₄` slot of the translated paper source -/

/-- The equation-(29) residual translation leaves the `K₄` source fixed, so the `M₄` frequency of
`paperRoleTranslatedSource` is the paper `K₄` role source. Analogue of
`MainTheorem.Eq30.termTwoSourcePaper_k2_eq` without a residual shift: on `K₄` the translation is
the identity. -/
theorem MainTheorem.Eq30.termTwoSourcePaper_k4_eq
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (S : Eq29.ClearedFrequency.TermTwoShared V data.source.sharedA2.n1
      data.source.sharedA2.n3 data.source.sharedA2.n5 data.source.a7Rank)
    (L : Eq29.ClearedFrequency.TermTwoLeft V data.source.sharedA2.n2
      data.source.sharedA2.n4 data.source.sharedA2.n6
      data.source.delta1Count)
    (R : Eq29.PaperFrequency.TermTwoResidual V data.source.a7ComplementCount
      data.source.a7Rank data.source.delta1Count) :
    (MainTheorem.Eq30.paperRoleTranslatedSource data hnormal
        (MainTheorem.Eq30.termTwoSourcePaperOfRoles data V S L R)).2.2.2 =
      Eq29.PaperFrequency.termTwoK4SourceOfRoles S L R := by
  funext k
  rcases k with (((((i | i) | i) | i) | i) | i) | (i | i) <;> rfl

/-! ## The key-only shift and its three windows -/

/-- The Lemma 7.3 key-only semantic static assignment: the semantic static assignment whose outer
part is `common` (with zero remaining outer coordinates) and whose four final batches are zero. -/
noncomputable def MainTheorem.Eq30.m4HoistedKeyStatic
    (data : Basis26.NormalForm A) (V : Type v)
    [AddCommMonoid V] [Module F2 V]
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) :
    HVertex (data.source.simultaneousStaticIndex A) V :=
  MainTheorem.Eq30.semanticStaticOfFinalBatches data V
    ((MainTheorem.Eq30.termTwoStaticOuterEquiv data V).symm (common, 0))
    0 0 0 0

/-- The static shift of an arbitrary semantic static assignment, read in the Term2 three-window
layout `[prefix][Qt][roles]`. Row-1 analogue: `MainTheorem.Eq30.m1HoistedLayoutShift`. -/
noncomputable def MainTheorem.Eq30.m4HoistedLayoutShift
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (statik : HVertex (data.source.simultaneousStaticIndex A) V) :
    Fin ((idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V :=
  fun j =>
    tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 3)) statik
      (Fin.cast (termTwoPrefixRankLayout_data data) j)

/-- The Term-2 layout shift is additive in the static assignment. -/
theorem MainTheorem.Eq30.m4HoistedLayoutShift_add
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.m4HoistedLayoutShift data hnormal (first + second) =
      MainTheorem.Eq30.m4HoistedLayoutShift data hnormal first +
        MainTheorem.Eq30.m4HoistedLayoutShift data hnormal second := by
  classical
  funext j
  simp only [MainTheorem.Eq30.m4HoistedLayoutShift, Pi.add_apply,
    tupleLinearMapAction_add]

/-- The static shift induced by the Lemma 7.3 key alone, in the Term-2
three-window layout. -/
noncomputable def MainTheorem.Eq30.m4HoistedKeyShift
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) :=
  MainTheorem.Eq30.m4HoistedLayoutShift data hnormal
    (MainTheorem.Eq30.m4HoistedKeyStatic data V common)

/-- The fixed prefix of the row-4 chart: the prefix window of the key-only shift. -/
noncomputable def MainTheorem.Eq30.m4HoistedKeyPrefix
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) :
    HVertex (Fin (idx.1 -
      ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
            data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
          (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
            data.HN.carriers.phi6 + data.HN.carriers.delta1))))) V :=
  fun i =>
    MainTheorem.Eq30.m4HoistedKeyShift data hnormal common (Fin.castAdd _ i)

/-- The fixed `t`-block translate of the row-4 chart: the `Qt` window of the key-only shift. -/
noncomputable def MainTheorem.Eq30.m4HoistedKeyQtTranslate
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) :
    Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.gamma + data.HN.carriers.psi7b) → V :=
  fun i =>
    MainTheorem.Eq30.m4HoistedKeyShift data hnormal common
      (Fin.natAdd _ (Fin.castAdd _ i))

/-- The role window of the key-only shift. It need not vanish; it contributes an `hCharacter`
sign, which disappears in the coefficient square. -/
noncomputable def MainTheorem.Eq30.m4HoistedKeyRoleShift
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) :
    Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
        data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V :=
  fun i =>
    MainTheorem.Eq30.m4HoistedKeyShift data hnormal common
      (Fin.natAdd _ (Fin.natAdd _ i))

/-- The key-only shift is the append of its three windows. -/
theorem MainTheorem.Eq30.m4HoistedKeyShift_eq_append
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (common : MainTheorem.Eq30.TermTwoCommonOuterIndex data → V) :
    MainTheorem.Eq30.m4HoistedKeyShift data hnormal common =
      Fin.append
        (MainTheorem.Eq30.m4HoistedKeyPrefix data hnormal common)
        (Fin.append
          (MainTheorem.Eq30.m4HoistedKeyQtTranslate data hnormal common)
          (MainTheorem.Eq30.m4HoistedKeyRoleShift data hnormal common)) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    rfl
  · intro rest
    rw [Fin.append_right]
    refine Fin.addCases ?_ ?_ rest
    · intro i
      rw [Fin.append_left]
      rfl
    · intro i
      rw [Fin.append_right]
      rfl

/-! ## The row-4 private readout, in shift form -/

/-- The row-4 private readout in shift form: there is a bijection `D` from the final M4 private
batch onto the six-slot `t`-block coordinates such that the row-4 static map applied to the
private-only semantic static assignment of `values` equals `m4PhysicalQtSourceMap` applied to
`D values`.

This is the row-4 counterpart of `MainTheorem.Eq30.m1FinalPrivateStaticShift`. The bijection is
`MainTheorem.Eq30.m4PrivateBatchCarrierEquiv` and the equality is
`MainTheorem.Eq30.m4FinalPrivateShift_eq_carrier`, which rests on:

1. the support law `MainTheorem.Eq30.m4FinalPrivateSemanticStatic_support`, a 13-way case split
   over `simultaneousStaticIndex` whose `r(4) ∖ r(2)` case is empty by
   `Basis26.NormalForm.r24_eq_zero`;
2. the pure-left pairing of the `Γ` slot,
   `MainTheorem.Eq30.gammaOnlyStaticPairing_eq_pureLeftReadout`, with
   `MainTheorem.Eq30.finalPureLeftAmbientReadout_gamma_eq_m4Source` (definitional: the `Γ` case of
   `Basis26.fourthQtCarrierReadout` is `Basis26.physicalPureLeftReadout` at
   `NormalForm.ambientBasis`).

Unlike row 1, row 4 splits into a `Γ`-free and a `Γ`-only part inside the same outer function,
not as `private ⊕ gammaBar`, and its readout is diagonal rather than block-triangular: the `Γ`
source row differs from the five atomic ones
(`Basis26.NormalForm.m4FourthRowPhysicalQtSourceRow_injective`), so both off-diagonal blocks
vanish and the bijection is an explicit regrouping of coordinates. -/
theorem MainTheorem.Eq30.m4FinalPrivateStaticShift
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ D : MainTheorem.Eq30.FinalM4PrivateBatch data V ≃
        ((FourthInputQtStaticIndex data.HN.carriers.n1
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.psi7b ⊕
          Fin data.HN.carriers.gamma) → V),
      ∀ values : MainTheorem.Eq30.FinalM4PrivateBatch data V,
        tupleLinearMapAction (data.paperStaticMap (data.paperRows hnormal 3))
            (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V values) =
          tupleLinearMapAction data.m4PhysicalQtSourceMap (D values) :=
  ⟨MainTheorem.Eq30.m4PrivateBatchCarrierEquiv data V,
    fun values =>
      MainTheorem.Eq30.m4FinalPrivateShift_eq_carrier data hnormal values⟩

/-- The row-4 private readout in the three-window shift form: there is a bijection `E` from the
final M4 private batch onto the `t`-block window such that the layout shift of the private-only
semantic static assignment of `values` is `Fin.append 0 (Fin.append (E values) 0)`, i.e. it is
supported on the `t`-block window.

Row-1 analogues: `MainTheorem.Eq30.m1FinalPrivateStaticShift` and
`MainTheorem.Eq30.m1HoistedPrivateShift_eq_append`. The proof combines
`MainTheorem.Eq30.m4FinalPrivateStaticShift` with
`MainTheorem.Eq30.tupleLinearMapAction_m4PhysicalQtSourceMap_hoisted`, which rewrites the
`Qt` source map in the `Fin.append` layout. Since the row-4 readout is diagonal, no
block-triangular argument (as `bijective_of_blockTriangularSum` for row 1) is needed. -/
theorem MainTheorem.Eq30.m4HoistedPrivateShift_exists_append
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ E : MainTheorem.Eq30.FinalM4PrivateBatch data V ≃
        (Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V),
      ∀ values : MainTheorem.Eq30.FinalM4PrivateBatch data V,
        MainTheorem.Eq30.m4HoistedLayoutShift data hnormal
            (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V values) =
          Fin.append
            (0 : Fin (idx.1 -
              ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                    data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                  (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                    data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V)
            (Fin.append (E values)
              (0 : Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                  data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                  data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V)) := by
  classical
  obtain ⟨D, hD⟩ :=
    MainTheorem.Eq30.m4FinalPrivateStaticShift data hnormal (V := V)
  -- `E` is `D` read in the `t`-window's own contiguous order.
  refine ⟨D.trans (Equiv.arrowCongr data.m4QtWindowEquiv (Equiv.refl V)),
    fun values => ?_⟩
  have hbeta :=
    MainTheorem.Eq30.tupleLinearMapAction_m4PhysicalQtSourceMap_hoisted data
      (D values)
  show (fun j => tupleLinearMapAction
      (data.paperStaticMap (data.paperRows hnormal 3))
      (MainTheorem.Eq30.m4FinalPrivateSemanticStatic data V values)
      (Fin.cast (termTwoPrefixRankLayout_data data) j)) = _
  rw [hD values]
  exact hbeta

end Grassmann.Pseudorandom
