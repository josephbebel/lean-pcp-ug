import Grassmann.Pseudorandom.Eq30.RowSource

/-!
# The row frequency maps of equation (30)

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). A frequency `T` of the zoom-level table is
transported through each of the four rows `M₁, …, M₄` (Lean indices `0, …, 3`) to a live frequency
(`termOneD1RowSourceLiveFrequency`) and a static frequency
(`termOneD1RowSourceStaticFrequency`); the live coordinates are the variables of the §7 inputs
`K₁, …, K₄`, the static ones the rest of basis (26). This file identifies these with the dual
actions of the coefficient maps: the static coefficient map, and the live coefficient maps of the
four rows. For the first and third rows the live frequency is the clean `K1` (resp. `K3`) map,
the coefficient map of `K₁` (resp. `K₃`) with the `σ(·)` terms removed, applied to the `K1`
(resp. `K3`) frequency of `T`, as in equation (29); these two statements assume
`data.form18Basis = data.migratedForm18Basis`, i.e. that `form18Basis` is basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/-- The live frequency transported through row `s` is the dual action of the coordinate map
`reprCoeffMapFun s`, read at the live coordinates. -/
theorem termOneD1RowSourceLiveFrequency_eq_repr
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V) :
    termOneD1RowSourceLiveFrequency data s T =
      fun live => dualFrequencyAction (data.reprCoeffMapFun s) T
        (data.blockSplitEquiv.symm (Sum.inr live)) := by
  funext live
  unfold termOneD1RowSourceLiveFrequency
  rw [termOneCreprFin_dualFrequencyAction_split_row data s T (Sum.inr live)]

open Boolean
/-- The static frequency transported through row `s` is the dual action of
`termOneD1StaticCoeffMap data s`. -/
theorem termOneD1RowSourceStaticFrequency_eq_staticCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (s : Fin 4) (T : Fin idx.1 → V) :
    termOneD1RowSourceStaticFrequency data s T =
      dualFrequencyAction (termOneD1StaticCoeffMap data s) T := by
  funext staticCoord
  unfold termOneD1RowSourceStaticFrequency
  rw [termOneCreprFin_dualFrequencyAction_split_row data s T
    (Sum.inl staticCoord)]
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype
    A data.U
  rw [termOneD1StaticCoeffMap, ← dualFrequencyAction_comp,
    dualFrequencyAction_funLeft_apply]

open Boolean
/-- Equation (29), first row: if `form18Basis` is basis (26), the live frequency transported
through the first row is the dual action of the clean `K1` map `eq29ClearedK1Map` on the `K1`
frequency `dualFrequencyAction data.m1K1SourceMap T`. -/
theorem MainTheorem.Eq30.RowMaps.rowZeroFrequency_eq_k1
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (T : Fin idx.1 → V) :
    termOneD1RowSourceLiveFrequency data 0 T =
      dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (dualFrequencyAction data.m1K1SourceMap T) := by
  calc
    termOneD1RowSourceLiveFrequency data 0 T =
        dualFrequencyAction data.m1LiveCoeffMap T := by
      rw [termOneD1RowSourceLiveFrequency_eq_repr]
      funext live
      exact (data.dualFrequencyAction_m1LiveCoeffMap_apply T live).symm
    _ = _ := by
      rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb),
        ← dualFrequencyAction_comp]

open Boolean
/-- The live frequency transported through the second row is the dual action of the `M₂` live
coefficient map `secondForm18LiveCoordinates`. -/
theorem termOneD1RowSourceLiveFrequency_one_eq_secondForm18
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V) :
    termOneD1RowSourceLiveFrequency data 1 T =
      dualFrequencyAction data.secondForm18LiveCoordinates T := by
  rw [termOneD1RowSourceLiveFrequency_eq_repr]
  funext live
  exact (data.dualFrequencyAction_secondForm18LiveCoordinates T live).symm

open Boolean
/-- The live frequency transported through the third row is the dual action of the `M₃` live
coefficient map `m3LiveCoeffMap`. -/
theorem termOneD1RowSourceLiveFrequency_two_eq_m3
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V) :
    termOneD1RowSourceLiveFrequency data 2 T =
      dualFrequencyAction data.m3LiveCoeffMap T := by
  rw [termOneD1RowSourceLiveFrequency_eq_repr]
  funext live
  exact (data.dualFrequencyAction_m3LiveCoeffMap_apply T live).symm

open Boolean
/-- Equation (29), third row: if `form18Basis` is basis (26), the live frequency transported
through the third row is the dual action of the clean `K3` map `eq29ClearedK3Map` on the `K3`
frequency `dualFrequencyAction data.m3K3SourceMap T`. The proof combines
`termOneD1RowSourceLiveFrequency_two_eq_m3` with `m3LiveCoeffMap_eq_K3Map_comp`. -/
theorem MainTheorem.Eq30.RowMaps.rowTwoFrequency_eq_k3
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (T : Fin idx.1 → V) :
    termOneD1RowSourceLiveFrequency data 2 T =
      dualFrequencyAction
        (eq29ClearedK3Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (dualFrequencyAction data.m3K3SourceMap T) := by
  calc
    termOneD1RowSourceLiveFrequency data 2 T =
        dualFrequencyAction data.m3LiveCoeffMap T :=
      termOneD1RowSourceLiveFrequency_two_eq_m3 data T
    _ = _ := by
      rw [m3LiveCoeffMap_eq_K3Map_comp data
      (Basis26.readsM3Block_of_migrated data hb),
        ← dualFrequencyAction_comp]

open Boolean
/-- The live frequency transported through the fourth row is the dual action of the `M₄` live
coefficient map `m4LiveCoeffMap`. -/
theorem termOneD1RowSourceLiveFrequency_three_eq_m4
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V) :
    termOneD1RowSourceLiveFrequency data 3 T =
      dualFrequencyAction data.m4LiveCoeffMap T := by
  rw [termOneD1RowSourceLiveFrequency_eq_repr]
  funext live
  exact (data.dualFrequencyAction_m4LiveCoeffMap_apply T live).symm

end Grassmann.Pseudorandom
