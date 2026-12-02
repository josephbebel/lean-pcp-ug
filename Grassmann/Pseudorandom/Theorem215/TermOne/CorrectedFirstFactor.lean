import Grassmann.Pseudorandom.Theorem215.TermOne.RowZeroFiberSplit

/-!
# The Term₁ first factor and the fixed-first/third bounds

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for `Term₁` of equation (30). `Term₁` pairs the
frequencies `T₁`, `T₃` of `λ₁` (matrix `M₁`, Lean row `0`) with `T₂`, `T₄` of `λ₃` (`M₃`, Lean row
`2`), hence the index pair `(0,2)`. The first-factor frequencies are written in the rank layout
`(pref, Qt, shared, left)` of Lemma 3.20, whose role `(shared,left)` consists of the frequency
blocks `(W, Y, D)` and `(Q, N, P, T)` of (29). The *static/M₁/M₃-live* filter requires the
constraints on the static coordinates (those of basis (26) held fixed in §7) and the equality
of the `M₁` and `M₃` coefficients on the live `K` variables. The file proves:

* summed over the shared block `(W,Y,D)`, the first factor `termOneCorrectedFirstFactor` equals
  the signed first/third pair sum with the tail-block and role diagonals;
* the row-0 zero filter on a first/third pair splits into the static `(0,2)` source constraint
  times the role diagonal;
* for fixed `(T₁,T₃)`, the static/M₁/M₃-live source filter is a shifted row-2 fiber indicator, so
  the sum over `(T₂,T₄)` of the filtered coefficient products, and its absolute value, are at
  most the zoom square mass `avg z ↦ F_idx(z)²`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The sum over the shared block `(W,Y,D)` of `termOneCorrectedFirstFactor` equals the signed
first/third pair sum weighted by the tail-block diagonal and role diagonal indicators. This is the
M₁ side of the comparison with the row-zero fiber split
`MainTheorem.RoleReindexing.termOne_D1_firstPairRowZeroFiber_eq_staticRolesEqSum`.
-/
theorem termOneCorrectedFirstFactor_sum_shared_eq_firstPair_tailBlockRoleSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      termOneCorrectedFirstFactor data B F shared) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (termOneD1FirstPairTailBlockDiagonalIndicator data x *
            termOneD1FirstPairRoleDiagonalIndicator data x) := by
  classical
  calc
    (∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      termOneCorrectedFirstFactor data B F shared)
        =
      ∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
        ∑ x : termOneD1FirstPairIndex data V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1FirstPairTailDiagonalIndicator data shared x := by
          apply Finset.sum_congr rfl
          intro shared _
          rw [termOneCorrectedFirstFactor_eq_firstPairTailDiagonalSum]
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right,
          termOneD1FirstPairCoeff data B F x *
            termOneD1FirstPairTailDiagonalIndicator data shared x := by
          rw [Finset.sum_comm]
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (∑ shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            termOneD1FirstPairTailDiagonalIndicator data shared x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (termOneD1FirstPairTailBlockDiagonalIndicator data x *
            termOneD1FirstPairRoleDiagonalIndicator data x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [termOneD1FirstPairTailDiagonalIndicator_sum_shared_eq_tailBlock_mul_roleDiagonal]

open Boolean
/--
Signed first-pair zero-fiber split in the Term₁ layout coordinates.

This is the sum form of
`MainTheorem.RoleReindexing.termOne_rankLayout_rowZeroIndicator_eq_static_mul_rolesEq`: the row-0
zero filter on the first/third frequency pair equals the static `(0,2)` source constraint times
the role diagonal `(shared,left)₁ = (shared,left)₂`. The Fourier coefficient product stays signed,
so the diagonal part can be identified with `termOneCorrectedFirstFactor`.
-/
theorem MainTheorem.RoleReindexing.termOne_D1_firstPairRowZeroFiber_eq_staticRolesEqSum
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
          (if termOneD1FirstPairRowFreq data x = fun _ => 0 then
            (1 : ℝ) else 0)) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            ∑ left1 :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V :=
                        ((T1, fun _ => 0), (T3, fun _ => 0))
                      termOneD1FirstPairCoeff data B F
                        (((pref1, Qt1), (shared1, left1)),
                          ((pref2, Qt2), (shared2, left2))) *
                        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic
                              data 0 2 q then
                            (1 : ℝ) else 0) *
                          termOneD1FirstPairRoleDiagonalIndicator data
                            (((pref1, Qt1), (shared1, left1)),
                              ((pref2, Qt2), (shared2, left2)))) := by
  classical
  let freq0 : Eq29.ClearedFrequency.TermOneFreq V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  unfold termOneD1FirstPairIndex termOneD1LayoutIndex
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
  let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
  let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V :=
    ((T1, fun _ => 0), (T3, fun _ => 0))
  let : Decidable (shared1 = shared2 ∧ left1 = left2) := Classical.propDecidable _
  have hsplit :=
    MainTheorem.RoleReindexing.termOne_rankLayout_rowZeroIndicator_eq_static_mul_rolesEq
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq0 freq0
  have hindicator :
      (if termOneD1FirstPairRowFreq data
            (((pref1, Qt1), (shared1, left1)),
              ((pref2, Qt2), (shared2, left2))) = fun _ => 0 then
          (1 : ℝ) else 0) =
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
          (1 : ℝ) else 0) *
        termOneD1FirstPairRoleDiagonalIndicator data
          (((pref1, Qt1), (shared1, left1)),
            ((pref2, Qt2), (shared2, left2))) := by
    have hrawNested :
        (if termOneD1FirstPairRowFreq data
              (((pref1, Qt1), (shared1, left1)),
                ((pref2, Qt2), (shared2, left2))) = fun _ => 0 then
            (1 : ℝ) else 0) =
          if shared1 = shared2 ∧ left1 = left2 then
            if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
              (1 : ℝ) else 0
          else 0 := by
      have hrow :
          (if termOneD1FirstPairRowFreq data
                (((pref1, Qt1), (shared1, left1)),
                  ((pref2, Qt2), (shared2, left2))) = fun _ => 0 then
              (1 : ℝ) else 0) =
            if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                (fun r =>
                  termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                    termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
              fun _ => 0 then
              (1 : ℝ) else 0 := by
        simp [termOneD1FirstPairRowFreq, termOneD1LayoutFrequency]
        rfl
      have hsplitNested :
          (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                (fun r =>
                  termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                    termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
              fun _ => 0 then
              (1 : ℝ) else 0) =
            if shared1 = shared2 ∧ left1 = left2 then
              if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
                (1 : ℝ) else 0
            else 0 := by
        simpa [q] using hsplit
      exact hrow.trans hsplitNested
    have hraw :
        (if termOneD1FirstPairRowFreq data
              (((pref1, Qt1), (shared1, left1)),
                ((pref2, Qt2), (shared2, left2))) = fun _ => 0 then
            (1 : ℝ) else 0) =
          (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
            (1 : ℝ) else 0) *
          (if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0) := by
      rw [hrawNested]
      by_cases hroles : shared1 = shared2 ∧ left1 = left2
      · by_cases hstatic : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q
        · simp [hroles, hstatic]
        · simp [hroles, hstatic]
      · simp [hroles]
    have hrole :
        (if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0) =
          termOneD1FirstPairRoleDiagonalIndicator data
            (((pref1, Qt1), (shared1, left1)),
              ((pref2, Qt2), (shared2, left2))) := by
      simp [termOneD1FirstPairRoleDiagonalIndicator]
    rw [hraw, hrole]
  rw [hindicator]

open Boolean
/--
For fixed first/third source frequencies, the static `(0,2)` condition times the M₁/M₃ live
condition equals the indicator of the row-2 `termOneCreprFin` fiber shifted by the M₁ side. This
is what allows the shifted source-pair Parseval bound to be applied to the sum over `(T₂,T₄)`.
-/
theorem MainTheorem.RoleReindexing.staticM1M3Live_indicator_eq_rowTwo_shift_indicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T1 T2 T3 T4 : Fin idx.1 → V) :
    ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
          (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
        (1 : ℝ) else 0) *
      (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
        (1 : ℝ) else 0)) =
      (if dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
            (fun k => T2 k + T4 k) =
          fun j =>
            Sum.elim
              (fun static =>
                dualFrequencyAction
                  (data.reprCoeffMapFun 0 :
                    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                  (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
              (fun live =>
                dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live)
              (termOneReprSplit data j) then
        (1 : ℝ) else 0) := by
  classical
  let sourceShift :
      CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
        data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
        data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
        data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → V :=
    Sum.elim
      (fun static =>
        dualFrequencyAction
          (data.reprCoeffMapFun 0 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
      (fun live =>
        dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live)
  have hfull_iff :
      (dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
          (fun k => T2 k + T4 k) =
        fun j => sourceShift (termOneReprSplit data j)) ↔
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
          (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∧
          dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) := by
    rw [dualFrequencyAction_termOneCreprFin_eq_splitFreq_iff data 2
      (fun k => T2 k + T4 k) sourceShift]
    constructor
    · rintro ⟨hstatic, hlive⟩
      constructor
      · intro static
        exact (hstatic static).symm
      · funext live
        have hx := hlive live
        calc
          dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live =
              dualFrequencyAction
                (data.reprCoeffMapFun 2 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                (fun k => T2 k + T4 k) (data.blockSplitEquiv.symm (Sum.inr live)) := by
                exact hx.symm
          _ = dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) live := by
                rw [data.dualFrequencyAction_m3LiveCoeffMap_apply]
    · rintro ⟨hstatic, hlive⟩
      constructor
      · intro static
        exact (hstatic static).symm
      · intro live
        have hx := congrFun hlive live
        calc
          dualFrequencyAction
              (data.reprCoeffMapFun 2 :
                (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
              (fun k => T2 k + T4 k) (data.blockSplitEquiv.symm (Sum.inr live)) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) live := by
              rw [data.dualFrequencyAction_m3LiveCoeffMap_apply]
          _ = dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live := by
              exact hx.symm
  by_cases hstatic :
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
        (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V)
  · by_cases hlive :
        dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)
    · rw [ite_eq_left hstatic, ite_eq_left hlive, ite_eq_left (hfull_iff.mpr ⟨hstatic, hlive⟩)]
      ring
    · have hnotFull :
          ¬ dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            fun j => sourceShift (termOneReprSplit data j) := by
        intro hfull
        exact hlive (hfull_iff.mp hfull).2
      rw [ite_eq_left hstatic, ite_eq_right hlive, ite_eq_right hnotFull]
      ring
  · have hnotFull :
        ¬ dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
            (fun k => T2 k + T4 k) =
          fun j => sourceShift (termOneReprSplit data j) := by
      intro hfull
      exact hstatic (hfull_iff.mp hfull).1
    rw [ite_eq_right hstatic, ite_eq_right hnotFull]
    ring

open Boolean
/--
For fixed `(T₁,T₃)`, the sum over `(T₂,T₄)` of `λ̂(T₂) λ̂(T₄)` times the static/M₁/M₃-live
source filter is at most the zoom square mass `avg z ↦ F_idx(z)²`. The two filter factors form a
single shifted row-2 fiber, to which the shifted source-pair Parseval bound applies.
-/
theorem MainTheorem.RoleReindexing.termOne_companion_staticM1M3Live_sum_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
              (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
            (1 : ℝ) else 0) *
          (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
              dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
            (1 : ℝ) else 0))) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  rw [show
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0))) =
        ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                  (fun k => T2 k + T4 k) =
                fun j =>
                  Sum.elim
                    (fun static =>
                      dualFrequencyAction
                        (data.reprCoeffMapFun 0 :
                          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                        (fun k => T1 k + T3 k)
                        (data.blockSplitEquiv.symm (Sum.inl static)))
                    (fun live =>
                      dualFrequencyAction data.m1LiveCoeffMap
                        (fun k => T1 k + T3 k) live)
                    (termOneReprSplit data j) then
              (1 : ℝ) else 0) from by
        apply Finset.sum_congr rfl
        intro T2 _
        apply Finset.sum_congr rfl
        intro T4 _
        rw [MainTheorem.RoleReindexing.staticM1M3Live_indicator_eq_rowTwo_shift_indicator
          data T1 T2 T3 T4]]
  exact MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_le_zoomAvgSq
    data B hB F 2
    (fun static =>
      dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
    (fun live =>
      dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live)

open Boolean
/--
The bound of `MainTheorem.RoleReindexing.termOne_companion_staticM1M3Live_sum_le_zoomAvgSq` for
the absolute value of the sum, as needed after the triangle inequality in Lemma 7.2.
-/
theorem MainTheorem.RoleReindexing.termOne_companion_staticM1M3Live_sum_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (T1 T3 : Fin idx.1 → V) :
    |(∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
        fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
              (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
            (1 : ℝ) else 0) *
          (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
              dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
            (1 : ℝ) else 0)))| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  rw [show
      (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
              (1 : ℝ) else 0) *
            (if dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) =
                dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) then
              (1 : ℝ) else 0))) =
        ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                  (fun k => T2 k + T4 k) =
                fun j =>
                  Sum.elim
                    (fun static =>
                      dualFrequencyAction
                        (data.reprCoeffMapFun 0 :
                          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
                        (fun k => T1 k + T3 k)
                        (data.blockSplitEquiv.symm (Sum.inl static)))
                    (fun live =>
                      dualFrequencyAction data.m1LiveCoeffMap
                        (fun k => T1 k + T3 k) live)
                    (termOneReprSplit data j) then
              (1 : ℝ) else 0) from by
        apply Finset.sum_congr rfl
        intro T2 _
        apply Finset.sum_congr rfl
        intro T4 _
        rw [MainTheorem.RoleReindexing.staticM1M3Live_indicator_eq_rowTwo_shift_indicator
          data T1 T2 T3 T4]]
  exact MainTheorem.Boundary.termOneCreprFin_sourcePair_shift_abs_le_zoomAvgSq
    data B hB F 2
    (fun static =>
      dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        (fun k => T1 k + T3 k) (data.blockSplitEquiv.symm (Sum.inl static)))
    (fun live =>
      dualFrequencyAction data.m1LiveCoeffMap (fun k => T1 k + T3 k) live)


end Grassmann.Pseudorandom
