import Grassmann.Pseudorandom.Theorem215.Reindexing.FirstThirdRankLayoutReindex

/-!
# Row-zero fiber split for the first term

From the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for Term₁ of the Cauchy–Schwarz bound (30), which pairs
`λ₁` (matrix `M₁`) with `λ₃` (`M₃`). Row `s` of the common-ambient coefficient map
`commonAmbientCoeffMap (termOneCreprFin data)` is the coefficient map of `M_{s+1}` (Lean indices
are 0-based), so row 0 is `M₁`. A frequency in *rank-layout coordinates* is given as
`(pref, Qt, shared, left)` (`termOneRankLayoutFrequency`, the layout of Lemma 3.20): a free
prefix, the block `Qt` of private static batches (the "tail block" below), and the Lemma 7.2
role blocks `shared = (W,Y,D)` and `left = (Q,N,P,T)` of equation (29). *Static* coordinates
are those held fixed in §7, *live* ones the variables of the `K_s` expansions.

For a pair `T₁, T₃` of first-factor frequencies in rank-layout coordinates, the indicator that
row 0 of the common-ambient coefficient map vanishes at `T₁ + T₃` factors as the static
indicator times the indicator that the `(shared, left)` role blocks agree. The file then defines
the role-diagonal and tail-block-diagonal indicators on pairs of rank-layout coordinates, and
evaluates sums and averages of the tail-diagonal indicator over the shared block, which rewrite
the shared/right average of `termOneCorrectedFirstFactor`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Under `hb`, for two rank-layout frequencies `T₁`, `T₃`, the indicator that
`commonAmbientCoeffMap (termOneCreprFin data) 0` vanishes at `T₁ + T₃` equals the static
indicator `sourceFourFreqSplitPairEqStatic data 0 2` times the indicator of
`shared1 = shared2 ∧ left1 = left2`. On the live coordinates the M₁ coefficient map vanishes
exactly when the role blocks agree (`termOne_m1LiveCoeffMap_rankLayout_pair_eq_zero_iff_roles_eq`),
which is the role diagonal of `termOneCorrectedFirstFactor`.
-/
theorem MainTheorem.RoleReindexing.termOne_rankLayout_rowZeroIndicator_eq_static_mul_rolesEq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt1 Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared1 shared2 :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left1 left2 :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq1 freq2 :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    [Decidable (shared1 = shared2 ∧ left1 = left2)] :
    let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V :=
      ((T1, fun _ => 0), (T3, fun _ => 0))
    (if dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
          (fun r => T1 r + T3 r) = fun _ => 0 then
      (1 : ℝ) else 0) =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
        (1 : ℝ) else 0) *
      (if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0) := by
  classical
  let T1 : Fin idx.1 → V := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
  let T3 : Fin idx.1 → V := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
  let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V :=
    ((T1, fun _ => 0), (T3, fun _ => 0))
  have hfullIndicator :
      (if dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            (fun r => T1 r + T3 r) = fun _ => 0 then
        (1 : ℝ) else 0) =
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q then
          (1 : ℝ) else 0) := by
    have hiff := MainTheorem.RoleReindexing.sourceFourFreqSplitPairEq_iff_creprFin data 0 2 q
    by_cases hrow :
        dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            (fun r => T1 r + T3 r) = fun _ => 0
    · have hprop : MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q := by
        apply hiff.mpr
        calc
          dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k => q.1.1 k + q.2.1 k)
              =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun r => T1 r + T3 r) := by
              rfl
          _ = fun _ => 0 := hrow
          _ =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => q.1.2 k + q.2.2 k) := by
              rw [show (fun k => q.1.2 k + q.2.2 k) = fun _ => (0 : V) by
                funext k
                simp [q]]
              symm
              exact dualFrequencyAction_zeroSource
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
      rw [ite_eq_left hrow, ite_eq_left hprop]
    · have hnotProp :
          ¬ MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q := by
        intro hprop
        have hcrepr := hiff.mp hprop
        apply hrow
        calc
          dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun r => T1 r + T3 r)
              =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k => q.1.1 k + q.2.1 k) := by
              rfl
          _ =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => q.1.2 k + q.2.2 k) := hcrepr
          _ = fun _ => 0 := by
              rw [show (fun k => q.1.2 k + q.2.2 k) = fun _ => (0 : V) by
                funext k
                simp [q]]
              exact dualFrequencyAction_zeroSource
                (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
      rw [ite_eq_right hrow, ite_eq_right hnotProp]
  have hsplitIndicator :
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q then
        (1 : ℝ) else 0) =
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
          (1 : ℝ) else 0) *
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q then
          (1 : ℝ) else 0) := by
    have hiff := MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_live data 0 2 q
    by_cases hstatic : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q
    · by_cases hlive : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q
      · rw [ite_eq_left (hiff.mpr ⟨hstatic, hlive⟩), ite_eq_left hstatic, ite_eq_left hlive]
        ring
      · have hnot : ¬ MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q := by
          intro h
          exact hlive (hiff.mp h).2
        rw [ite_eq_right hnot, ite_eq_left hstatic, ite_eq_right hlive]
        ring
    · have hnot : ¬ MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q := by
        intro h
        exact hstatic (hiff.mp h).1
      rw [ite_eq_right hnot, ite_eq_right hstatic]
      ring
  have hlive :
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q then
        (1 : ℝ) else 0) =
      if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0 := by
    have hiffLive :
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q ↔
          dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r) = fun _ => 0 := by
      rw [MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_m1_m3LiveCoeffMap data q]
      constructor
      · intro h
        calc
          dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r)
              = dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) := by
                rfl
          _ = dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) := h
          _ = fun _ => 0 := by
                rw [show (fun k => q.1.2 k + q.2.2 k) = fun _ => (0 : V) by
                  funext k
                  simp [q]]
                exact dualFrequencyAction_zeroSource data.m3LiveCoeffMap
      · intro h
        calc
          dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k)
              = dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r) := by
                rfl
          _ = fun _ => 0 := h
          _ = dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) := by
                rw [show (fun k => q.1.2 k + q.2.2 k) = fun _ => (0 : V) by
                  funext k
                  simp [q]]
                symm
                exact dualFrequencyAction_zeroSource data.m3LiveCoeffMap
    have hm1Indicator :=
      termOne_m1LiveCoeffMap_rankLayout_pair_zeroIndicator_eq_rolesEq
        data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
    have hm1IndicatorT :
        (if dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r) =
            fun _ => 0 then
          (1 : ℝ) else 0) =
        if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0 := by
      simpa [T1, T3] using hm1Indicator
    by_cases hlive : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q
    · calc
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q then
            (1 : ℝ) else 0) = (1 : ℝ) := by
              rw [ite_eq_left hlive]
        _ = (if dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r) =
              fun _ => 0 then
            (1 : ℝ) else 0) := by
              rw [ite_eq_left (hiffLive.mp hlive)]
        _ = if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0 :=
              hm1IndicatorT
    · have hm1 :
          dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r) ≠ fun _ => 0 := by
        intro h
        exact hlive (hiffLive.mpr h)
      calc
        (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q then
            (1 : ℝ) else 0) = (0 : ℝ) := by
              rw [ite_eq_right hlive]
        _ = (if dualFrequencyAction data.m1LiveCoeffMap (fun r => T1 r + T3 r) =
              fun _ => 0 then
            (1 : ℝ) else 0) := by
              rw [ite_eq_right hm1]
        _ = if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0 :=
              hm1IndicatorT
  calc
    (if dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
          (fun r => T1 r + T3 r) = fun _ => 0 then
      (1 : ℝ) else 0)
        = (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q then
            (1 : ℝ) else 0) := hfullIndicator
    _ =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
        (1 : ℝ) else 0) *
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q then
        (1 : ℝ) else 0) := hsplitIndicator
    _ =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
        (1 : ℝ) else 0) *
      (if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0) := by
          rw [hlive]

open Fourier.NormalForm in
/--
The role-diagonal indicator on a pair `x` of rank-layout coordinates: `1` if the two `shared`
blocks and the two `left` blocks agree, `0` otherwise. It is the live part of the row-zero fiber
indicator.
-/
noncomputable def termOneD1FirstPairRoleDiagonalIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) : ℝ := by
  classical
  exact
    if x.1.2.1 = x.2.2.1 ∧ x.1.2.2 = x.2.2.2 then
      (1 : ℝ) else 0

open Fourier.NormalForm in
/--
The tail-block diagonal indicator on a pair `x` of rank-layout coordinates: `1` if `Qt₁ = Qt₂`,
`0` otherwise. Together with `termOneD1FirstPairRoleDiagonalIndicator` it makes up the diagonal
of the corrected first factor; the static coordinates give this part and the live coordinates
give the role diagonal.
-/
noncomputable def termOneD1FirstPairTailBlockDiagonalIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) : ℝ := by
  classical
  exact if x.1.1.2 = x.2.1.2 then (1 : ℝ) else 0

open Fourier.NormalForm in
/--
Summing `termOneD1FirstPairTailDiagonalIndicator data shared x` over the shared block `shared`
gives the product of the tail-block diagonal indicator (`Qt₁ = Qt₂`) and the role-diagonal
indicator (`(shared, left)₁ = (shared, left)₂`).
-/
theorem termOneD1FirstPairTailDiagonalIndicator_sum_shared_eq_tailBlock_mul_roleDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) :
    (∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      termOneD1FirstPairTailDiagonalIndicator data shared x) =
      termOneD1FirstPairTailBlockDiagonalIndicator data x *
        termOneD1FirstPairRoleDiagonalIndicator data x := by
  classical
  rcases x with
    ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
      ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
  unfold termOneD1FirstPairTailDiagonalIndicator
    termOneD1FirstPairTailBlockDiagonalIndicator
    termOneD1FirstPairRoleDiagonalIndicator
  by_cases hq : Qt1 = Qt2
  · by_cases hrole : shared1 = shared2 ∧ left1 = left2
    · rcases hrole with ⟨hshared, hleft⟩
      subst shared2
      subst left2
      simp [hq]
    · rw [ite_eq_right hrole]
      by_cases hleft : left1 = left2
      · have hshared : shared1 ≠ shared2 := by
          intro h
          exact hrole ⟨h, hleft⟩
        rw [mul_zero]
        apply Finset.sum_eq_zero
        intro shared _
        by_cases h1 : shared1 = shared
        · by_cases h2 : shared2 = shared
          · exact False.elim (hshared (h1.trans h2.symm))
          · simp [hq, hleft, h1, h2]
        · simp [hq, hleft, h1]
      · rw [mul_zero]
        apply Finset.sum_eq_zero
        intro shared _
        simp [hq, hleft]
  · rw [ite_eq_right hq]
    simp

open Fourier.NormalForm in
/--
Weighted form of `termOneD1FirstPairTailDiagonalIndicator_sum_shared_eq_tailBlock_mul_roleDiagonal`:
for any weight `phi` on the shared block, the sum of
`termOneD1FirstPairTailDiagonalIndicator data shared x * phi shared` over `shared` equals the
tail-block indicator times the role-diagonal indicator times `phi` at the first pair's shared
block `x.1.2.1`.
-/
theorem termOneD1FirstPairTailDiagonalIndicator_sum_shared_weight_eq_tailBlockRoleWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V)
    (phi :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right → ℝ) :
    (∑ shared :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      termOneD1FirstPairTailDiagonalIndicator data shared x * phi shared) =
      termOneD1FirstPairTailBlockDiagonalIndicator data x *
        termOneD1FirstPairRoleDiagonalIndicator data x * phi x.1.2.1 := by
  classical
  rcases x with
    ⟨⟨⟨pref1, Qt1⟩, ⟨shared1, left1⟩⟩,
      ⟨⟨pref2, Qt2⟩, ⟨shared2, left2⟩⟩⟩
  unfold termOneD1FirstPairTailDiagonalIndicator
    termOneD1FirstPairTailBlockDiagonalIndicator
    termOneD1FirstPairRoleDiagonalIndicator
  by_cases hq : Qt1 = Qt2
  · by_cases hrole : shared1 = shared2 ∧ left1 = left2
    · rcases hrole with ⟨hshared, hleft⟩
      subst shared2
      subst left2
      simp [hq]
    · rw [ite_eq_right hrole]
      by_cases hleft : left1 = left2
      · have hshared : shared1 ≠ shared2 := by
          intro h
          exact hrole ⟨h, hleft⟩
        rw [mul_zero, zero_mul]
        apply Finset.sum_eq_zero
        intro shared _
        by_cases h1 : shared1 = shared
        · by_cases h2 : shared2 = shared
          · exact False.elim (hshared (h1.trans h2.symm))
          · simp [hq, hleft, h1, h2]
        · simp [hq, hleft, h1]
      · rw [mul_zero, zero_mul]
        apply Finset.sum_eq_zero
        intro shared _
        simp [hq, hleft]
  · rw [ite_eq_right hq]
    simp

open Fourier.NormalForm in
/--
The average over `Shared × Right` of `termOneD1FirstPairTailDiagonalIndicator data shared x *
psi shared right` equals the tail-block indicator times the role-diagonal indicator times the
average of `psi x.1.2.1` over `Right`, divided by `|Shared|`.
-/
theorem termOneD1FirstPairTailDiagonalIndicator_avg_sharedRight_eq_tailBlockRole_avgRight_div_card
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V)
    {Right : Type v} [Fintype Right] [Nonempty Right]
    (psi :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right → Right → ℝ) :
    Probability.avg
        (fun sr :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right × Right =>
          termOneD1FirstPairTailDiagonalIndicator data sr.1 x * psi sr.1 sr.2) =
      (termOneD1FirstPairTailBlockDiagonalIndicator data x *
          termOneD1FirstPairRoleDiagonalIndicator data x *
        Probability.avg (fun right : Right => psi x.1.2.1 right)) /
        (Fintype.card
          (Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ) := by
  classical
  let Shared :=
    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right
  let : Nonempty Shared := ⟨x.1.2.1⟩
  have hShared : (Fintype.card Shared : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Shared ≠ 0)
  have hRight : (Fintype.card Right : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Right ≠ 0)
  unfold Probability.avg
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul]
  have hsum :
      (∑ shared : Shared, ∑ right : Right,
          termOneD1FirstPairTailDiagonalIndicator data shared x * psi shared right) =
        ∑ right : Right,
          termOneD1FirstPairTailBlockDiagonalIndicator data x *
            termOneD1FirstPairRoleDiagonalIndicator data x * psi x.1.2.1 right := by
    calc
      (∑ shared : Shared, ∑ right : Right,
          termOneD1FirstPairTailDiagonalIndicator data shared x * psi shared right)
          =
        ∑ right : Right, ∑ shared : Shared,
          termOneD1FirstPairTailDiagonalIndicator data shared x * psi shared right := by
          rw [Finset.sum_comm]
      _ =
        ∑ right : Right,
          termOneD1FirstPairTailBlockDiagonalIndicator data x *
            termOneD1FirstPairRoleDiagonalIndicator data x * psi x.1.2.1 right := by
          apply Finset.sum_congr rfl
          intro right _
          rw [termOneD1FirstPairTailDiagonalIndicator_sum_shared_weight_eq_tailBlockRoleWeight
            (data := data) (x := x) (phi := fun shared : Shared => psi shared right)]
  rw [hsum]
  rw [← Finset.mul_sum]
  field_simp [Shared, hShared, hRight]

open Boolean
/--
The average over the shared block of
`termOneCorrectedFirstFactor data B F shared * avg (psi shared)` equals the sum over pairs `x`
of rank-layout coordinates of `termOneD1FirstPairCoeff data B F x` times the tail-block
indicator, the role-diagonal indicator, and the average of `psi x.1.2.1` over `Right`, divided
by `|Shared|`.
-/
theorem termOneCorrectedFirstFactor_sharedRightAvg_eq_firstPair_tailBlockRoleRightWeightedSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    {Right : Type v} [Fintype Right] [Nonempty Right]
    (psi :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right → Right → ℝ) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right =>
          termOneCorrectedFirstFactor data B F shared * Probability.avg (psi shared)) =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          ((termOneD1FirstPairTailBlockDiagonalIndicator data x *
              termOneD1FirstPairRoleDiagonalIndicator data x *
            Probability.avg (fun right : Right => psi x.1.2.1 right)) /
            (Fintype.card
              (Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ)) := by
  classical
  rw [termOneCorrectedFirstFactor_sharedRightAvg_eq_firstPairTailDiagonalRightWeightedSum
    (data := data) (B := B) (F := F) (psi := psi)]
  apply Finset.sum_congr rfl
  intro x _
  rw [termOneD1FirstPairTailDiagonalIndicator_avg_sharedRight_eq_tailBlockRole_avgRight_div_card
    (data := data) (x := x) (psi := psi)]


end Grassmann.Pseudorandom
