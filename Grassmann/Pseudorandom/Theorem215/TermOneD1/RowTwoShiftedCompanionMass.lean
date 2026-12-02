import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.Migrated.SecondThirdCoeff
import Grassmann.Pseudorandom.Theorem215.TermOneD1.FirstPairRowZeroIndicatorShift

/-!
# The fixed-static shifted row-2 companion mass

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), D1 case of Term₁ (the `termOneD1…` declarations, with
the four frequencies grouped into the first/third pair `(T₁, T₃)` and the companion pair
`(T₂, T₄)`). Term₁ of the Cauchy–Schwarz bound (30) pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`);
"row 0" and "row 2" are the coefficient maps of `M₁` and `M₃` (Lean indices are 0-based).
*Static* and *live* are the coordinate blocks `CleanKAmbientStaticIndex` (held fixed in §7) and
`CleanKVariableIndex` (the variables of the `K_s` expansions), separated by `termOneReprSplit`.
The role-diagonal indicator compares the Lemma 7.2 role blocks `shared = (W,Y,D)` and
`left = (Q,N,P,T)` of equation (29) of `T₁` and `T₃`.

The file proves:

* the indicator that the row-0 frequency of a first/third pair vanishes is the product of the
  indicator that its static component vanishes and the role-diagonal indicator, pointwise and
  in the signed first-pair sum;
* the row-0 shift `termOneD1FirstPairRowZeroSplitShift` is its static and live components
  glued along `termOneReprSplit`;
* the static/live pair indicator equals the indicator that the row-2 frequency of the companion
  pair equals the row-0 shift of the first/third pair;
* the companion fiber at that shift equals the fixed-static shifted mass
  `termOneD1RowTwoFixedStaticShiftedCompanionMass`.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
For a first/third pair `x`, the indicator that the row-0 frequency `termOneD1FirstPairRowFreq x`
is zero equals the indicator that its static component `termOneD1FirstPairRowZeroStaticShift x`
is zero, times the role-diagonal indicator (equal `shared` and equal `left` blocks).
-/
theorem termOneD1FirstPairRowFreq_zeroIndicator_eq_staticShiftZero_mul_roleDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (x : termOneD1FirstPairIndex data V) :
    (if termOneD1FirstPairRowFreq data x = fun _ => (0 : V) then
        (1 : ℝ) else 0) =
      (if termOneD1FirstPairRowZeroStaticShift data x = fun _ => (0 : V) then
          (1 : ℝ) else 0) *
        termOneD1FirstPairRoleDiagonalIndicator data x := by
  classical
  rcases x with
    ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
      ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
  let freq0 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
  let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
  let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V :=
    ((T1, fun _ => (0 : V)), (T3, fun _ => (0 : V)))
  let xPack : termOneD1FirstPairIndex data V :=
    (((pref1, Qt1), (shared1, left1)), ((pref2, Qt2), (shared2, left2)))
  have hsplit :=
    MainTheorem.RoleReindexing.termOne_rankLayout_rowZeroIndicator_eq_static_mul_rolesEq
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq0 freq0
  have hstatic :=
    termOneD1FirstPairRowZeroStaticShift_zeroIndicator_eq_splitPairStatic
      data xPack
  have hstaticQ :
      (if termOneD1FirstPairRowZeroStaticShift data xPack = fun _ => (0 : V) then
          (1 : ℝ) else 0) =
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
          (1 : ℝ) else 0) := by
    exact hstatic
  calc
    (if termOneD1FirstPairRowFreq data xPack = fun _ => (0 : V) then
        (1 : ℝ) else 0)
        =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
          (1 : ℝ) else 0) *
        termOneD1FirstPairRoleDiagonalIndicator data xPack := by
          change
            (if
                (dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                    (fun r => T1 r + T3 r)) = fun _ => (0 : V) then
              (1 : ℝ)
            else 0) =
              (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
                (1 : ℝ) else 0) *
                termOneD1FirstPairRoleDiagonalIndicator data xPack
          rw [termOneD1FirstPairRoleDiagonalIndicator]
          exact hsplit
    _ =
      (if termOneD1FirstPairRowZeroStaticShift data xPack = fun _ => (0 : V) then
          (1 : ℝ) else 0) *
        termOneD1FirstPairRoleDiagonalIndicator data xPack := by
          rw [← hstaticQ]

open Boolean
/--
The signed sum over first/third pairs of `termOneD1FirstPairCoeff x` against the indicator that
the row-0 frequency of `x` is zero equals the same sum against the product of the static-shift
zero indicator and the role-diagonal indicator (summed form of
`termOneD1FirstPairRowFreq_zeroIndicator_eq_staticShiftZero_mul_roleDiagonal`).
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_firstPairRowZeroFiber_eq_staticShiftRoleSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (if termOneD1FirstPairRowFreq data x = fun _ => (0 : V) then
            (1 : ℝ) else 0)) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ((if termOneD1FirstPairRowZeroStaticShift data x = fun _ => (0 : V) then
              (1 : ℝ) else 0) *
            termOneD1FirstPairRoleDiagonalIndicator data x) := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  rw [termOneD1FirstPairRowFreq_zeroIndicator_eq_staticShiftZero_mul_roleDiagonal
    data hb x]

open Boolean
/--
The row-0 shift `termOneD1FirstPairRowZeroSplitShift x` is the static component
`termOneD1FirstPairRowZeroStaticShift x` on static coordinates and the live component
`termOneD1FirstPairRowZeroLiveShift x` on live coordinates, glued along `termOneReprSplit`.
-/
theorem termOneD1FirstPairRowZeroSplitShift_eq_staticLive
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (x : termOneD1FirstPairIndex data V) :
    termOneD1FirstPairRowZeroSplitShift data x =
      fun j =>
        Sum.elim
          (termOneD1FirstPairRowZeroStaticShift data x)
          (termOneD1FirstPairRowZeroLiveShift data x)
          (termOneReprSplit data j) := by
  rfl

open Boolean
/--
The fixed-static shifted row-2 companion mass of a first/third pair `x`: the sum over live
frequencies `ξ` of the average over static values `s` of
`χ_{σ(x)}(s) · ĝ_s(ξ) · ĝ_s(ξ + λ(x))`, where `g_s` is the row-2 pullback of the zoom table with
the static coordinates fixed to `s`, `σ(x)` is the static component and `λ(x)` the live component
of the row-0 shift of `x`. It equals the companion fiber at the row-0 shift by
`termOneD1Companion_rowTwoShiftFiber_eq_fixedStaticShifted`.
-/
noncomputable def termOneD1RowTwoFixedStaticShiftedCompanionMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) : ℝ :=
  ∑ liveFreq :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V,
    Probability.avg
      (fun static :
          HVertex
            (CleanKAmbientStaticIndex data.HN.carriers.g data.HN.carriers.rRows
              data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
              data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
              data.HN.carriers.w data.HN.carriers.psi7b) V =>
        hCharacter B (termOneD1FirstPairRowZeroStaticShift data x) static *
          fourierCoeff B
            (fun live :
                HVertex
                  (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1) V =>
              theorem213ZoomLevelTable F idx
                (tupleLinearMapAction
                  ((termOneCreprFin data 2 :
                      FullRowRankMap (Fin idx.1)
                        (Fin (Fintype.card data.form18BasisIndex))) :
                    (Fin idx.1 → F2) →ₗ[F2]
                      (Fin (Fintype.card data.form18BasisIndex) → F2))
                  (fun j => Sum.elim static live (termOneReprSplit data j))))
            liveFreq *
          fourierCoeff B
            (fun live :
                HVertex
                  (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.phi5 data.HN.carriers.phi6
                    data.HN.carriers.psi7a data.HN.carriers.d0Right
                    data.HN.carriers.delta1) V =>
              theorem213ZoomLevelTable F idx
                (tupleLinearMapAction
                  ((termOneCreprFin data 2 :
                      FullRowRankMap (Fin idx.1)
                        (Fin (Fintype.card data.form18BasisIndex))) :
                    (Fin idx.1 → F2) →ₗ[F2]
                      (Fin (Fintype.card data.form18BasisIndex) → F2))
                  (fun j => Sum.elim static live (termOneReprSplit data j))))
            (fun live => liveFreq live + termOneD1FirstPairRowZeroLiveShift data x live))

open Boolean
/--
For a first/third pair `x` and a companion pair `y`, the static/live pair indicator
`termOneD1StaticLivePairIndicator x y` (the static `(0,2)` constraint and the M₁/M₃ live
equation) equals the indicator that the row-2 frequency of `y` equals the row-0 shift
`termOneD1FirstPairRowZeroSplitShift x`.
-/
theorem termOneD1StaticLivePairIndicator_eq_rowTwoShiftIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (x : termOneD1FirstPairIndex data V) (y : termOneD1CompanionPairIndex idx V) :
    termOneD1StaticLivePairIndicator data x y =
      (if termOneD1CompanionPairRowFreq data y =
          termOneD1FirstPairRowZeroSplitShift data x then
        (1 : ℝ) else 0) := by
  classical
  rcases x with ⟨x1, x3⟩
  rcases y with ⟨T2, T4⟩
  unfold termOneD1StaticLivePairIndicator termOneD1FirstCompanionPairStatic
    termOneD1CompanionPairRowFreq termOneD1FirstPairRowZeroSplitShift
  exact
    MainTheorem.RoleReindexing.staticM1M3Live_indicator_eq_rowTwo_shift_indicator
      data (termOneD1LayoutFrequency data x1) T2
        (termOneD1LayoutFrequency data x3) T4

open Boolean
/--
For a fixed first/third pair `x`, the sum over companion pairs `y` of
`termOneD1CompanionPairCoeff y` against the static/live pair indicator equals the companion fiber
at the row-0 shift of `x` (summed form of
`termOneD1StaticLivePairIndicator_eq_rowTwoShiftIndicator`).
-/
theorem termOneD1Companion_staticLivePairSum_eq_rowTwoShiftFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) :
    (∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1CompanionPairCoeff B F y *
          termOneD1StaticLivePairIndicator data x y) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                  (fun k => T2 k + T4 k) =
                termOneD1FirstPairRowZeroSplitShift data x then
              (1 : ℝ) else 0) := by
  classical
  simp only [termOneD1CompanionPairIndex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  rw [termOneD1StaticLivePairIndicator_eq_rowTwoShiftIndicator data x (T2, T4)]
  simp [termOneD1CompanionPairCoeff, termOneD1CompanionPairRowFreq]
  split <;> simp_all

open Boolean
/--
The companion fiber at the row-0 shift of a first/third pair `x` (the sum of `f̂(T₂) f̂(T₄)` over
companion pairs whose row-2 frequency is that shift) equals the fixed-static shifted mass
`termOneD1RowTwoFixedStaticShiftedCompanionMass x`: the static part of the shift survives as a
character on the static values, and the live part shifts the live frequency.
-/
theorem termOneD1Companion_rowTwoShiftFiber_eq_fixedStaticShifted
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (x : termOneD1FirstPairIndex data V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                (fun k => T2 k + T4 k) =
              termOneD1FirstPairRowZeroSplitShift data x then
            (1 : ℝ) else 0)) =
      termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x := by
  classical
  unfold termOneD1RowTwoFixedStaticShiftedCompanionMass
  rw [termOneD1FirstPairRowZeroSplitShift_eq_staticLive data x]
  exact
    MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_eq_fixedStaticShifted
      data B hB F 2
      (termOneD1FirstPairRowZeroStaticShift data x)
      (termOneD1FirstPairRowZeroLiveShift data x)

end Grassmann.Pseudorandom
