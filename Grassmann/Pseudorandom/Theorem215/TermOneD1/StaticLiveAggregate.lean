import Grassmann.Pseudorandom.Theorem215.Reindexing.StaticTailSourceSupportBound
import Grassmann.Pseudorandom.Basis26.Migrated.SecondThirdCoeff
import Grassmann.Pseudorandom.Theorem215.TermOneD1.PairSqMassRowTwoSquare

/-!
# The static/live aggregates of Term₁ D1

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), the term pairing
`M₁` with `M₃`. `D1` in the names labels the form of `Term₁` in which the coordinates of basis (26)
are split into *static* coordinates, held fixed, and *live* coordinates, the `K_s` variables on
which the factors are Fourier-expanded (§7). A *rank layout* of a frequency `T : Fin i → V` is its
decomposition `(pref, Qt, shared, left)` into a free prefix, the private `t`-block `Qt` of
Lemma 3.20 and the shared and left role blocks of equation (29); `(T₁, T₃)` is the first/third
pair and `(T₂, T₄)` the companion pair.

The file defines the static/live aggregate `termOne_D1_staticLiveAggregate`, a sum over rank
layouts of `T₁, T₃` and over `T₂, T₄` of `f̂(T₁) f̂(T₃) f̂(T₂) f̂(T₄)` against the static `(0,2)`
constraint (`(0,2)` are the Lean indices of `(M₁, M₃)`) and the M₁/M₃ live equation, and proves
that it equals the row product `termOne_D1_commonAmbientRowProduct`. It also defines the variant
`termOne_D1_staticLiveThirdRoleRangeAggregate` with the M₃ third-role range guard, and proves the
reindexing of the rank-layout sum as a sum over first/third pairs and companion pairs.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The Term₁ D1 static/live aggregate: the sum over rank layouts `(pref, Qt, shared, left)` of `T₁`
and `T₃` and over frequencies `T₂, T₄` of `f̂(T₁) f̂(T₃) f̂(T₂) f̂(T₄)` times the indicator of the
static `(0,2)` constraint `sourceFourFreqSplitPairEqStatic data 0 2` and of the live equation
`M₁(T₁ + T₃) = M₃(T₂ + T₄)`.
-/
noncomputable def MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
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
                    ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
                        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                              (((T1, T2), (T3, T4)) :
                                MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                            (1 : ℝ) else 0) *
                          (if dualFrequencyAction data.m1LiveCoeffMap
                                (fun k => T1 k + T3 k) =
                              dualFrequencyAction data.m3LiveCoeffMap
                                (fun k => T2 k + T4 k) then
                            (1 : ℝ) else 0))

open Boolean
/--
The Term₁ D1 static/live aggregate equals the row product
`MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct`. The proof rewrites the
indicators as the frequency filter of rows 0 and 2 (`M₁` and `M₃`), regroups by the common row
frequency, and applies Parseval (`termOne_D1_rowFiberProduct_eq_commonAmbientRowProduct`).
-/
theorem MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate_eq_commonAmbientRowProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate data B F =
      MainTheorem.RoleReindexing.termOne_D1_commonAmbientRowProduct data F := by
  unfold MainTheorem.StaticDecomposition.termOne_D1_staticLiveAggregate
  rw [MainTheorem.RoleReindexing.termOneRankLayoutPair_staticLiveIndicators_eq_rowZeroFilter
    data B F]
  rw [MainTheorem.FrequencyFilters.termOne_D1_rowZeroSurface_eq_rowFiberLHS data B F]
  rw [MainTheorem.FrequencyFilters.termOne_D1_rowFiberRegroup data B F]
  exact MainTheorem.StaticDecomposition.termOne_D1_rowFiberProduct_eq_commonAmbientRowProduct
    data B hB F

open Boolean
/--
The Term₁ D1 static/live aggregate with the M₃ third-role range guard inserted: each summand is
additionally multiplied by the indicator that some shared and frequency roles of the third map
have live frequencies equal to the M₃ live readout of `T₂ + T₄` on the `K₃` target slices `P`
and `Q` (the live coordinates of the `K₃` variables, with each `(p+q)` block read at its `p` copy,
resp. its `q` copy). When `data.form18Basis = data.migratedForm18Basis` the guard is implied by
the other two constraints (`termOneD1ThirdRoleRangePairIndicator_eq_static_live`).
-/
noncomputable def MainTheorem.StaticDecomposition.termOne_D1_staticLiveThirdRoleRangeAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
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
                    ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
                        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                          fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                        ((if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
                              (((T1, T2), (T3, T4)) :
                                MainTheorem.FourierBounds.SourceFourFreq idx.1 V) then
                            (1 : ℝ) else 0) *
                          ((if ∃ shared3 :
                                Eq29.ClearedFrequency.TermOneShared V
                                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                                  data.HN.carriers.d0Right,
                              ∃ freq3 :
                                Eq29.ClearedFrequency.TermOneFreq V
                                  data.HN.carriers.sigma3 data.HN.carriers.sigma4,
                                (∀ k :
                                  Eq29.ClearedK3Index data.HN.carriers.sigma1
                                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                                    data.HN.carriers.sigma4 data.HN.carriers.psi7a
                                    data.HN.carriers.d0Right data.HN.carriers.delta1,
                                  termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                                      (eq29ClearedK3TargetP
                                        (phi5 := data.HN.carriers.phi5)
                                        (phi6 := data.HN.carriers.phi6) k) =
                                    dualFrequencyAction data.m3LiveCoeffMap
                                      (fun r => T2 r + T4 r)
                                      (eq29ClearedK3TargetP
                                        (phi5 := data.HN.carriers.phi5)
                                        (phi6 := data.HN.carriers.phi6) k)) ∧
                                (∀ k :
                                  Eq29.ClearedK3Index data.HN.carriers.sigma1
                                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                                    data.HN.carriers.sigma4 data.HN.carriers.psi7a
                                    data.HN.carriers.d0Right data.HN.carriers.delta1,
                                  termOneThirdLiveFreqOfRoles data shared3 left1 freq3
                                      (eq29ClearedK3TargetQ
                                        (phi5 := data.HN.carriers.phi5)
                                        (phi6 := data.HN.carriers.phi6) k) =
                                    dualFrequencyAction data.m3LiveCoeffMap
                                      (fun r => T2 r + T4 r)
                                      (eq29ClearedK3TargetQ
                                        (phi5 := data.HN.carriers.phi5)
                                        (phi6 := data.HN.carriers.phi6) k)) then
                              (1 : ℝ) else 0) *
                            (if dualFrequencyAction data.m1LiveCoeffMap
                                  (fun k => T1 k + T3 k) =
                                dualFrequencyAction data.m3LiveCoeffMap
                                  (fun k => T2 k + T4 k) then
                              (1 : ℝ) else 0)))

open Fourier.NormalForm in
/--
A sum over the rank layouts of `T₁` and `T₃` (eight blocks) and over `T₂, T₄` equals the sum over
first/third pairs `x` and companion pairs `y` of the same summand (Fubini on product types).
-/
theorem sum_termOneD1LayoutPair_companionPair_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (f :
      termOneD1LayoutIndex data V → termOneD1LayoutIndex data V →
        (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ) :
    (∑ pref1 :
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
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        f ((pref1, Qt1), (shared1, left1))
                          ((pref2, Qt2), (shared2, left2)) T2 T4) =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          f x.1 x.2 y.1 y.2 := by
  classical
  unfold termOneD1FirstPairIndex termOneD1LayoutIndex termOneD1CompanionPairIndex
  simp only [Fintype.sum_prod_type]

end Grassmann.Pseudorandom
