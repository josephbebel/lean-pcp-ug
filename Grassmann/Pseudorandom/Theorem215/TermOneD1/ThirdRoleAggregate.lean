import Grassmann.Pseudorandom.Theorem215.TermOneD1.CompanionFiberParseval

/-!
# Fixed-static forms of the Term₁ D1 third-role aggregate

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30) (`M₁` paired with
`M₃`). `D1` labels the form of `Term₁` with the basis-(26) coordinates split into *static*
coordinates, held fixed, and *live* coordinates, the `K_s` variables that are Fourier-expanded.
Rows are numbered by the Lean index, so the row-0 and row-2 factors are those of `M₁` and `M₃`;
a first/third pair `x` is a pair of rank layouts `(pref, Qt, shared, left)` of `T₁, T₃`.

The file proves that the third-role aggregate, the static/live aggregate and the row product
`termOne_D1_commonAmbientRowProduct` all equal the signed sum over first/third pairs `x` of
`termOneD1FirstPairCoeff x * termOneD1RowTwoFixedStaticShiftedCompanionMass x`, and rewrites
that sum as a common-ambient autocorrelation of the row-0 and row-2 factors, as the static
block average and as the static role average.

It also proves support facts: a nonzero row-2 fixed-static live coefficient
`termOneD1RowTwoFixedStaticLiveCoeff` has its frequency in the image of the M₃ live coefficient
map, so two nonzero translates force the sum of their shifts into that image; and the images of
the cleared `K₁` and `K₃` dual frequency maps meet only in zero. Finally it defines the row-0
static character `termOneD1LayoutRowZeroStaticShift` of a rank layout.

Statements with the hypothesis `hb : data.form18Basis = data.migratedForm18Basis` assume that
the form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The Term₁ D1 third-role aggregate equals the signed sum over first/third pairs `x` of
`termOneD1FirstPairCoeff x * termOneD1RowTwoFixedStaticShiftedCompanionMass x`.
-/
theorem MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_fixedStaticShiftedCompanionMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate data B F =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x := by
  classical
  rw [MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_shiftedCompanionFiberSum
    data hb B F]
  apply Finset.sum_congr rfl
  intro x _
  rw [termOneD1Companion_rowTwoShiftFiber_eq_fixedStaticShifted data B hB F x]

open Boolean
/--
When `data.form18Basis = data.migratedForm18Basis`, the Term₁ D1 static/live aggregate equals
the third-role aggregate: inserting the M₃ third-role range guard does not change the
sum (summed form of
`MainTheorem.FrequencyFilters.rankLayoutPair_staticLiveSum_eq_thirdRoleRangeLiveSum`).
-/
theorem MainTheorem.SignedSquare.termOne_D1_staticLiveAggregate_eq_thirdRoleRangeAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate data B F =
      MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate data B F := by
  classical
  let freq0 : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  unfold MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate
  unfold MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate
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
  exact
    MainTheorem.FrequencyFilters.rankLayoutPair_staticLiveSum_eq_thirdRoleRangeLiveSum
      data hb B F pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2
      freq0 freq0

open Boolean
/--
The Term₁ D1 row product `termOne_D1_commonAmbientRowProduct` equals the signed sum over
first/third pairs `x` of
`termOneD1FirstPairCoeff x * termOneD1RowTwoFixedStaticShiftedCompanionMass x`.
-/
theorem MainTheorem.SignedSquare.termOne_D1_commonAmbientRowProduct_eq_fixedStaticShiftedCompanionMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x := by
  calc
    MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F =
        MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate data B F :=
      (MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate_eq_commonAmbientRowProduct
        data B hB F).symm
    _ =
        MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate data B F :=
      MainTheorem.SignedSquare.termOne_D1_staticLiveAggregate_eq_thirdRoleRangeAggregate
        data hb B F
    _ =
      ∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x :=
        MainTheorem.SignedSquare.termOne_D1_staticLiveThirdRoleRangeAggregate_eq_fixedStaticShiftedCompanionMass
          data hb B hB F

open Boolean
/--
The signed sum `∑_x termOneD1FirstPairCoeff x * termOneD1RowTwoFixedStaticShiftedCompanionMass x`
equals `∑_T (∑_S ĝ₀(S) ĝ₀(T + S)) · (∑_U ĝ₂(U) ĝ₂(T + U))`, where `g₀` and `g₂` are the row-0 and
row-2 common-ambient factors `commonAmbientFactor F idx (termOneCreprFin data) s`.
-/
theorem MainTheorem.SignedSquare.termOne_D1_fixedStaticShiftedCompanionMass_eq_commonAmbientAutocorrelation
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    let row0 : HVertex (Fin (Fintype.card data.form18BasisIndex)) V → ℝ :=
      fun y => CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 0 y
    let row2 : HVertex (Fin (Fintype.card data.form18BasisIndex)) V → ℝ :=
      fun y => CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 2 y
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
      ∑ T : Fin (Fintype.card data.form18BasisIndex) → V,
        (∑ S : Fin (Fintype.card data.form18BasisIndex) → V,
          fourierCoeff B row0 S * fourierCoeff B row0 (fun i => T i + S i)) *
          (∑ U : Fin (Fintype.card data.form18BasisIndex) → V,
            fourierCoeff B row2 U * fourierCoeff B row2 (fun i => T i + U i)) := by
  let row0 : HVertex (Fin (Fintype.card data.form18BasisIndex)) V → ℝ :=
    fun y => CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 0 y
  let row2 : HVertex (Fin (Fintype.card data.form18BasisIndex)) V → ℝ :=
    fun y => CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 2 y
  change
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
      ∑ T : Fin (Fintype.card data.form18BasisIndex) → V,
        (∑ S : Fin (Fintype.card data.form18BasisIndex) → V,
          fourierCoeff B row0 S * fourierCoeff B row0 (fun i => T i + S i)) *
          (∑ U : Fin (Fintype.card data.form18BasisIndex) → V,
            fourierCoeff B row2 U * fourierCoeff B row2 (fun i => T i + U i))
  calc
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
        MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F :=
      (MainTheorem.SignedSquare.termOne_D1_commonAmbientRowProduct_eq_fixedStaticShiftedCompanionMass
        data hb B hB F).symm
    _ =
        MainTheorem.Boundary.commonAmbientPairSqMass F idx (termOneCreprFin data) 0 2 :=
      MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_pairSqMass data F
    _ =
      ∑ T : Fin (Fintype.card data.form18BasisIndex) → V,
        (∑ S : Fin (Fintype.card data.form18BasisIndex) → V,
          fourierCoeff B row0 S * fourierCoeff B row0 (fun i => T i + S i)) *
          (∑ U : Fin (Fintype.card data.form18BasisIndex) → V,
            fourierCoeff B row2 U * fourierCoeff B row2 (fun i => T i + U i)) :=
        MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_autocorrelation_convolution
          B hB F idx (termOneCreprFin data) 0 2

open Boolean
/--
The signed sum `∑_x termOneD1FirstPairCoeff x * termOneD1RowTwoFixedStaticShiftedCompanionMass x`
equals the static block average `termOne_D1_commonAmbientStaticBlockAvg`.
-/
theorem MainTheorem.SignedSquare.termOne_D1_fixedStaticShiftedCompanionMass_eq_staticBlockAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
      MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg data F := by
  calc
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
        MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F := by
        exact
          (MainTheorem.SignedSquare.termOne_D1_commonAmbientRowProduct_eq_fixedStaticShiftedCompanionMass
            data hb B hB F).symm
    _ = MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg data F := by
        exact MainTheorem.StaticDecomposition.termOne_D1_commonAmbientRowProduct_eq_staticBlockAvg data F

open Boolean
/--
The signed sum `∑_x termOneD1FirstPairCoeff x * termOneD1RowTwoFixedStaticShiftedCompanionMass x`
equals the static role average `termOne_D1_commonAmbientStaticRoleAvg`: an outer average over
static values and an inner average over `(shared, left, right)`. In Lemma 7.2 the row-0 factor
then gives the square `termOneCorrectedFirstFactor` over `left`, and the row-2 factor is bounded
by Parseval.
-/
theorem MainTheorem.SignedSquare.termOne_D1_fixedStaticShiftedCompanionMass_eq_staticRoleAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V] [Nonempty V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
      MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticRoleAvg data F := by
  calc
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        termOneD1RowTwoFixedStaticShiftedCompanionMass data B F x) =
        MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg data F :=
      MainTheorem.SignedSquare.termOne_D1_fixedStaticShiftedCompanionMass_eq_staticBlockAvg
        data hb B hB F
    _ = MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticRoleAvg data F :=
      MainTheorem.StaticDecomposition.termOne_D1_commonAmbientStaticBlockAvg_eq_staticRoleAvg data F

open Boolean
/--
The row-2 live Fourier coefficient at a fixed static value: the Fourier coefficient at `liveFreq`
of `live ↦ termOneD1CommonAmbientSplitRowFactor data F 2 static live`. -/
noncomputable def termOneD1RowTwoFixedStaticLiveCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V) : ℝ :=
  fourierCoeff B
    (fun live : HVertex (termOneD1LiveIndex data) V =>
      termOneD1CommonAmbientSplitRowFactor data F 2 static live)
    liveFreq

open Boolean
/--
If the row-2 fixed-static live coefficient at `liveFreq` is nonzero, then `liveFreq` is the M₃
live readout `dualFrequencyAction data.m3LiveCoeffMap T` of some frequency `T`.
-/
theorem termOneD1RowTwoFixedStaticLiveCoeff_ne_zero_imp_exists_source
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (liveFreq : termOneD1LiveIndex data → V)
    (hne : termOneD1RowTwoFixedStaticLiveCoeff data B F static liveFreq ≠ 0) :
    ∃ T : Fin idx.1 → V,
      dualFrequencyAction data.m3LiveCoeffMap T = liveFreq := by
  classical
  have hcleared := commonAmbientFactor_fixedStatic_cleared B hB F idx
    (termOneCreprFin data) 2 (termOneReprSplit data) static liveFreq
  change termOneD1RowTwoFixedStaticLiveCoeff data B F static liveFreq = _ at hcleared
  by_contra hsource
  push Not at hsource
  apply hne
  rw [hcleared]
  apply Finset.sum_eq_zero
  intro T _
  have hguard :
      (fun live : termOneD1LiveIndex data =>
        dualFrequencyAction
          ((termOneCreprFin data 2 :
            FullRowRankMap (Fin idx.1)
              (Fin (Fintype.card data.form18BasisIndex))) :
            (Fin idx.1 → F2) →ₗ[F2]
              (Fin (Fintype.card data.form18BasisIndex) → F2)) T
          ((termOneReprSplit data).symm (Sum.inr live))) ≠ liveFreq := by
    intro heq
    apply hsource T
    funext live
    rw [data.dualFrequencyAction_m3LiveCoeffMap_apply]
    rw [← termOneCreprFin_dualFrequencyAction_split_row data 2 T (Sum.inr live)]
    exact congrFun heq live
  rw [ite_eq_right hguard]
  simp

open Boolean
/--
If the row-2 fixed-static live coefficients at `base + shift₁` and `base + shift₂` are both
nonzero, then `shift₁ + shift₂` (over `F2`, their difference) is the M₃ live readout of some
frequency `T`.
-/
theorem termOneD1RowTwoFixedStaticLiveCoeff_pair_ne_zero_imp_exists_shiftSource
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (termOneD1StaticIndex data) V)
    (base shift1 shift2 : termOneD1LiveIndex data → V)
    (hne1 : termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => base live + shift1 live) ≠ 0)
    (hne2 : termOneD1RowTwoFixedStaticLiveCoeff data B F static
      (fun live => base live + shift2 live) ≠ 0) :
    ∃ T : Fin idx.1 → V,
      dualFrequencyAction data.m3LiveCoeffMap T =
        fun live => shift1 live + shift2 live := by
  obtain ⟨T1, hT1⟩ :=
    termOneD1RowTwoFixedStaticLiveCoeff_ne_zero_imp_exists_source
      data B hB F static _ hne1
  obtain ⟨T2, hT2⟩ :=
    termOneD1RowTwoFixedStaticLiveCoeff_ne_zero_imp_exists_source
      data B hB F static _ hne2
  refine ⟨fun k => T1 k + T2 k, ?_⟩
  rw [dualFrequencyAction_add, hT1, hT2]
  funext live
  change (base live + shift1 live) + (base live + shift2 live) =
    shift1 live + shift2 live
  calc
    (base live + shift1 live) + (base live + shift2 live) =
        (base live + base live) + (shift1 live + shift2 live) := by ac_rfl
    _ = shift1 live + shift2 live := by
      rw [add_self_eq_zero_of_f2, zero_add]

open Boolean
/-- If the cleared `K₁` and `K₃` dual frequency maps send `u` and `w` to the same frequency, then
`u = 0` and `w = 0`: `K₁` has no support on the `K₃` `Q` copies, while every `K₃` source coordinate
is recovered from such a copy. -/
theorem dualFrequencyAction_K1Map_eq_K3Map_imp_eq_zero
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (u : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 → V)
    (w : Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
      d0Right delta1 → V)
    (h :
      dualFrequencyAction
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) u =
        dualFrequencyAction
          (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1) w) :
    u = 0 ∧ w = 0 := by
  classical
  have hw : w = 0 := by
    funext k
    have hk := congrFun h
      (eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k)
    rw [dualFrequencyAction_eq29ClearedK3Map_targetQ] at hk
    have hmissing : ∀ k1 :
        Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1,
        eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k1 ≠
          eq29ClearedK3TargetQ (phi5 := phi5) (phi6 := phi6) k := by
      intro k1
      rcases k1 with (((k1 | k1) | k1) | k1) | ((k1 | k1) | k1) <;>
        rcases k with (((k | k) | k) | k) | ((k | k) | k) <;>
        simp [eq29ClearedK1Target, eq29ClearedK3TargetQ,
          cleanKAYZ_Y1Index, cleanKAYZ_Y2Index, cleanKAYZ_Y5Index,
          cleanKAYZ_Y6Index, cleanKAYZ_A1Index, cleanKAYZ_A2Index,
          cleanKAYZ_A3Index, cleanKAYZ_A4Index, cleanKPQ_P0Index,
          cleanKPQ_P0ppIndex, cleanKPQ_P1Index, cleanKPQ_Q0Index,
          cleanKPQ_Q0ppIndex, cleanKPQ_Q1Index]
    rw [dualFrequencyAction_eq29ClearedK1Map_eq_zero_of_not_target
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 u _
      hmissing] at hk
    exact hk.symm
  have hu : u = 0 := by
    apply dualFrequencyAction_eq29ClearedK1Map_injective
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
    rw [h, hw]
    exact
      (dualFrequencyAction_zeroSource
        (eq29ClearedK3Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
          psi7a d0Right delta1)).trans
        (dualFrequencyAction_zeroSource
          (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1)).symm
  exact ⟨hu, hw⟩

open Boolean
/-- The row-0 static character of one Term₁ rank layout: the dual action of `reprCoeffMapFun 0`
on its frequency, read on the static coordinates. -/
def termOneD1LayoutRowZeroStaticShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1LayoutIndex data V) : termOneD1StaticIndex data → V :=
  fun static =>
    dualFrequencyAction
      (data.reprCoeffMapFun 0 :
        (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
      (termOneD1LayoutFrequency data x)
      (data.blockSplitEquiv.symm (Sum.inl static))

open Boolean
/-- The row-0 static character of a rank layout is the dual action of the static coefficient map
`termOneD1StaticCoeffMap data 0` on its frequency. -/
theorem termOneD1LayoutRowZeroStaticShift_eq_dualFrequencyAction_staticCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1LayoutIndex data V) :
    termOneD1LayoutRowZeroStaticShift data x =
      dualFrequencyAction (termOneD1StaticCoeffMap data 0)
        (termOneD1LayoutFrequency data x) := by
  classical
  funext staticCoord
  unfold termOneD1LayoutRowZeroStaticShift termOneD1StaticCoeffMap
  rw [← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]


end Grassmann.Pseudorandom
