import Grassmann.Pseudorandom.Lemma72.Kernel.PairCharacterCovariance
import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixPair
import Grassmann.Pseudorandom.Eq30.RowMaps
import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic

/-!
# Lemma 7.2 prefix-frequency factorization

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30): a *source* is a
frequency `T` on the rows of the first matrix `M₁ = A 0` (Lean index `0`), transported to the
ambient coordinates of basis (26). Its *live* frequency is the part on the live coordinates (the
variables that §7 Fourier-expands) and its *static* frequency the part on the static coordinates
(held fixed). When two sources have the same live frequency, their eq. (29) role frequencies
(the blocks `W, Y, Z, …` of (29)) agree. Over `F₂` those role contributions cancel, so the summed
static frequency lies in the image of the full-rank prefix/tail frequency map, and the summed
static character does not depend on the complementary kernel coordinate. This is the coordinate
identity behind the common-prefix reindexing in equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The sum of the static frequencies of two `M₁` (row-`0`) sources with equal live frequency lies
in the image of the prefix/tail frequency map. -/
theorem MainTheorem.Eq30.rowZeroPairStaticFrequency_eq_prefixTailAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (first second : Fin idx.1 → V)
    (hLive :
      termOneD1RowSourceLiveFrequency data 0 first =
        termOneD1RowSourceLiveFrequency data 0 second) :
    ∃ shift : Fin (termOneD1PrefixStaticTailLength data) → V,
      dualFrequencyAction
          ((termOneD1StaticPrefixTailFullRowRankMap data hb :
            FullRowRankMap (Fin (termOneD1PrefixStaticTailLength data))
              (termOneD1StaticIndex data)) :
            (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
              (termOneD1StaticIndex data → F2))
          shift =
        fun coordinate =>
          termOneD1RowSourceStaticFrequency data 0 first coordinate +
            termOneD1RowSourceStaticFrequency data 0 second coordinate := by
  classical
  let firstLayout := (termOneD1LayoutEquiv data).symm first
  let secondLayout := (termOneD1LayoutEquiv data).symm second
  have hfirstSource :
      termOneD1LayoutFrequency data firstLayout = first := by
    exact (termOneD1LayoutEquiv data).apply_symm_apply first
  have hsecondSource :
      termOneD1LayoutFrequency data secondLayout = second := by
    exact (termOneD1LayoutEquiv data).apply_symm_apply second
  have hfirstLive :
      termOneD1LayoutRowZeroLiveShift data firstLayout =
        termOneD1RowSourceLiveFrequency data 0 first := by
    unfold termOneD1LayoutRowZeroLiveShift
    rw [termOneD1RowSourceLiveFrequency_eq_repr]
    rw [hfirstSource]
    funext live
    exact (data.dualFrequencyAction_m1LiveCoeffMap_apply first live).symm
  have hsecondLive :
      termOneD1LayoutRowZeroLiveShift data secondLayout =
        termOneD1RowSourceLiveFrequency data 0 second := by
    unfold termOneD1LayoutRowZeroLiveShift
    rw [termOneD1RowSourceLiveFrequency_eq_repr]
    rw [hsecondSource]
    funext live
    exact (data.dualFrequencyAction_m1LiveCoeffMap_apply second live).symm
  have hlayoutLive :
      termOneD1LayoutRowZeroLiveShift data firstLayout =
        termOneD1LayoutRowZeroLiveShift data secondLayout := by
    rw [hfirstLive, hsecondLive, hLive]
  have hroleFrequency :
      termOneLiveFreqOfRoles data firstLayout.2.1 firstLayout.2.2
          ({ Z := 0, B := 0 } :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4) =
        termOneLiveFreqOfRoles data secondLayout.2.1 secondLayout.2.2
          ({ Z := 0, B := 0 } :
            Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
              data.HN.carriers.sigma4) := by
    rw [← termOneD1LayoutRowZeroLiveShift_eq_roleFrequency
      data hb firstLayout]
    rw [← termOneD1LayoutRowZeroLiveShift_eq_roleFrequency
      data hb secondLayout]
    exact hlayoutLive
  let zeroResidual :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  have hroleSource :
      termOneK1SourceOfRoles data firstLayout.2.1 firstLayout.2.2 zeroResidual =
        termOneK1SourceOfRoles data secondLayout.2.1 secondLayout.2.2
          zeroResidual := by
    apply dualFrequencyAction_eq29ClearedK1Map_injective
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1
    rw [← termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map,
      ← termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map]
    exact hroleFrequency
  have hroles :
      firstLayout.2 = secondLayout.2 := by
    have hparts := termOneK1SourceOfRoles_injective_roles data
      firstLayout.2.1 secondLayout.2.1 firstLayout.2.2 secondLayout.2.2
      zeroResidual zeroResidual hroleSource
    exact Prod.ext hparts.1 hparts.2
  refine ⟨fun coordinate =>
    Fin.append firstLayout.1.1 firstLayout.1.2 coordinate +
      Fin.append secondLayout.1.1 secondLayout.1.2 coordinate, ?_⟩
  rw [dualFrequencyAction_add]
  change
    (fun coordinate =>
      termOneD1PrefixTailStaticFrequency data hb
          firstLayout.1.1 firstLayout.1.2 coordinate +
        termOneD1PrefixTailStaticFrequency data hb
          secondLayout.1.1 secondLayout.1.2 coordinate) = _
  rw [termOneD1RowSourceStaticFrequency_eq_staticCoeffMap,
    termOneD1RowSourceStaticFrequency_eq_staticCoeffMap]
  rw [← hfirstSource, ← hsecondSource]
  rw [← termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap,
    ← termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap]
  rw [termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role
    data hb firstLayout.1.1 firstLayout.1.2
      firstLayout.2.1 firstLayout.2.2]
  rw [termOneD1LayoutRowZeroStaticShift_eq_prefixTail_add_role
    data hb secondLayout.1.1 secondLayout.1.2
      secondLayout.2.1 secondLayout.2.2]
  rw [hroles]
  funext coordinate
  let role :=
    termOneD1RoleStaticShift data
      secondLayout.2.1 secondLayout.2.2 coordinate
  calc
    _ = (termOneD1PrefixTailStaticFrequency data hb
          firstLayout.1.1 firstLayout.1.2 coordinate +
        termOneD1PrefixTailStaticFrequency data hb
          secondLayout.1.1 secondLayout.1.2 coordinate) + 0 := by
      rw [add_zero]
    _ = (termOneD1PrefixTailStaticFrequency data hb
          firstLayout.1.1 firstLayout.1.2 coordinate +
        termOneD1PrefixTailStaticFrequency data hb
          secondLayout.1.1 secondLayout.1.2 coordinate) + (role + role) := by
      rw [add_self_eq_zero_of_f2]
    _ = _ := by
      dsimp only [role]
      abel

/-- Once the two `M₁` (row-`0`) sources have the same live frequency, their summed
static character depends only on the prefix/tail values and not on the
complementary kernel coordinate. -/
theorem MainTheorem.Eq30.rowZeroPairCharacter_kernel_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (first second : Fin idx.1 → V)
    (hLive :
      termOneD1RowSourceLiveFrequency data 0 first =
        termOneD1RowSourceLiveFrequency data 0 second)
    (values : TermOneD1PrefixTailAssignment data V)
    (kernel₁ kernel₂ :
      TermOneD1StaticPrefixTailKernel (V := V) data hb) :
    hCharacter B
        (fun coordinate =>
          termOneD1RowSourceStaticFrequency data 0 first coordinate +
            termOneD1RowSourceStaticFrequency data 0 second coordinate)
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, kernel₁)) =
      hCharacter B
        (fun coordinate =>
          termOneD1RowSourceStaticFrequency data 0 first coordinate +
            termOneD1RowSourceStaticFrequency data 0 second coordinate)
        ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
          (values, kernel₂)) := by
  obtain ⟨shift, hshift⟩ :=
    MainTheorem.Eq30.rowZeroPairStaticFrequency_eq_prefixTailAction
      data hb first second hLive
  rw [← hshift]
  let C := termOneD1StaticPrefixTailFullRowRankMap data hb
  rw [← hCharacter_tupleLinearMapAction B
    (C : (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
      (termOneD1StaticIndex data → F2)) shift]
  rw [← hCharacter_tupleLinearMapAction B
    (C : (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
      (termOneD1StaticIndex data → F2)) shift]
  apply congrArg (hCharacter B shift)
  change tupleLinearMapAction
      (C : (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
        (termOneD1StaticIndex data → F2))
      ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
        (values, kernel₁)) =
    tupleLinearMapAction
      (C : (Fin (termOneD1PrefixStaticTailLength data) → F2) →ₗ[F2]
        (termOneD1StaticIndex data → F2))
      ((termOneD1StaticPrefixTailKernelEquiv data hb).symm
        (values, kernel₂))
  simp [termOneD1StaticPrefixTailKernelEquiv, C]

end Grassmann.Pseudorandom
