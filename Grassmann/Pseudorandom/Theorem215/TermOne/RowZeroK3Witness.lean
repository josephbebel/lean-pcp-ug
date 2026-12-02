import Grassmann.Pseudorandom.Theorem215.FourierBounds.SupportedRowFiberBound

/-!
# Row-zero support of the first term and the row-fiber Cauchy–Schwarz bound

From the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for Term₁ of the Cauchy–Schwarz bound (30), which pairs
`λ₁` (matrix `M₁`) with `λ₃` (`M₃`). Row `s` of the common-ambient coefficient map is the
coefficient map of `M_{s+1}` (Lean indices are 0-based), so row 0 is `M₁` and row 2 is `M₃`.
Rank-layout coordinates present a frequency as `(pref, Qt, shared, left)`
(`termOneRankLayoutFrequency`, the layout of Lemma 3.20), with the Lemma 7.2 role blocks
`shared = (W,Y,D)` and `left = (Q,N,P,T)` of equation (29); the `K₃` source is the frequency of
`λ₃` on its `K₃` variables `(a, (p+q)_{Δ₀∪Δ₁})`.

Let `T₁, T₃` be first-factor frequencies in rank-layout coordinates. If row 0 of the
common-ambient coefficient map at `T₁ + T₃` lies in the range of row 2, then some frequency has
M₃ K₃ source equal to the overlap of the two M₁ role readouts, and the overlapping `Q`, `D`, `N`
role blocks of `T₁` and `T₃` agree.

The file also proves a Cauchy–Schwarz bound for four-frequency sums grouped by a common
frequency, identifies the resulting fiber square masses for a single row with the pair-square
mass `commonAmbientPairSqMass`, and applies the bound to the Term₁ sum in rank-layout
coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Under `hb`, if row 0 of `commonAmbientCoeffMap (termOneCreprFin data)` at `T₁ + T₃` (the sum of
two rank-layout frequencies) lies in the range of row 2, then there is a frequency `T` whose M₃
K₃ source `dualFrequencyAction m3K3SourceMap T` equals the sum of the two first-factor readouts
`termOneK1OnK3TargetPOfRoles` on the `P`-copy coordinates. The witness `T` is the preimage under
row 2, and the proof compares the two rows on the live `K₃TargetP` coordinates.
-/
theorem MainTheorem.FourierBounds.termOne_rowZeroRange_imp_exists_m3K3Source_shift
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
    (hfreq :
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) ∈
        Set.range (fun T : Fin idx.1 → V =>
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T)) :
    ∃ T : Fin idx.1 → V,
      dualFrequencyAction data.m3K3SourceMap T =
        fun k =>
          termOneK1OnK3TargetPOfRoles data shared1 left1 k +
            termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
  classical
  let T13 : Fin idx.1 → V := fun k =>
    termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
      termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k
  rcases hfreq with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  have hsplit :=
    (dualFrequencyAction_termOneCreprFin_eq_iff_split data 2 0 T T13).mp hT
  let freq0 : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  funext k
  have hk := hsplit
    (Sum.inr
      (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k))
  calc
    dualFrequencyAction data.m3K3SourceMap T k =
        dualFrequencyAction data.m3LiveCoeffMap T
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := by
          rw [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP]
    _ =
        dualFrequencyAction data.m1LiveCoeffMap T13
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) := by
          rw [data.dualFrequencyAction_m3LiveCoeffMap_apply,
            data.dualFrequencyAction_m1LiveCoeffMap_apply]
          exact hk
    _ =
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
          exact
            termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP data hb
              pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq0 freq0 k

open Boolean
/--
Under `hb`, if row 0 of `commonAmbientCoeffMap (termOneCreprFin data)` at `T₁ + T₃` (the sum of
two rank-layout frequencies) lies in the range of row 2, then `T₁` and `T₃` have equal role
blocks `Q`, `D` and `N`. A preimage `T` gives the equation `M₁(T₁ + T₃) = M₃(T)` on live
coordinates, and `termOne_rankLayout_liveEq_imp_QDN_eq` gives the agreement.
-/
theorem MainTheorem.FourierBounds.termOne_rowZeroRange_imp_QDN_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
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
    (hfreq :
      dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) ∈
        Set.range (fun T : Fin idx.1 → V =>
          dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T)) :
    left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N := by
  classical
  let T13 : Fin idx.1 → V := fun k =>
    termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
      termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k
  rcases hfreq with ⟨T, hT⟩
  let freq0 : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4 := { Z := 0, B := 0 }
  have hsplit :=
    (dualFrequencyAction_termOneCreprFin_eq_iff_split data 2 0 T T13).mp hT
  have hlive :
      dualFrequencyAction data.m1LiveCoeffMap T13 =
        dualFrequencyAction data.m3LiveCoeffMap T := by
    funext live
    rw [data.dualFrequencyAction_m1LiveCoeffMap_apply,
      data.dualFrequencyAction_m3LiveCoeffMap_apply]
    exact (hsplit (Sum.inr live)).symm
  simpa [T13] using
    termOne_rankLayout_liveEq_imp_QDN_eq data hb pref1 pref2 Qt1 Qt2
      shared1 shared2 left1 left2 freq0 freq0 T (fun _ => 0) (by
        simpa using hlive)

/--
Cauchy–Schwarz for four-frequency sums grouped by a common frequency. The sum over pairs
`p = (T₁, T₃)` and `q = (T₂, T₄)` of `f̂(T₁) f̂(T₃) f̂(T₂) f̂(T₄)` restricted to
`Mleft (T₁ + T₃) = Mright (T₂ + T₄)` is at most the product of the square roots of the two fiber
square masses `∑_freq (∑_{p : Mleft (p.1 + p.2) = freq} f̂(p.1) f̂(p.2))²` and its `Mright`
analogue. Here `f̂` is the Fourier coefficient of `theorem213ZoomLevelTable F idx`.
-/
theorem sourcePairCoeff_commonAmbientEq_le_sqrt_fiberSums
    {l d : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (Mleft Mright : (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) :
    (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
        ∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
          (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
            (if dualFrequencyAction Mleft (fun k => p.1 k + p.2 k) =
                dualFrequencyAction Mright (fun k => q.1 k + q.2 k) then
              1 else 0)) ≤
      √(∑ freq : Fin d → V,
          (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (if dualFrequencyAction Mleft (fun k => p.1 k + p.2 k) = freq then
                1 else 0)) ^ 2) *
        √(∑ freq : Fin d → V,
          (∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction Mright (fun k => q.1 k + q.2 k) = freq then
                1 else 0)) ^ 2) := by
  classical
  let coeffLeft : ((Fin idx.1 → V) × (Fin idx.1 → V)) → ℝ := fun p =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
      fourierCoeff B (theorem213ZoomLevelTable F idx) p.2
  let coeffRight : ((Fin idx.1 → V) × (Fin idx.1 → V)) → ℝ := fun q =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
      fourierCoeff B (theorem213ZoomLevelTable F idx) q.2
  let freqLeft : ((Fin idx.1 → V) × (Fin idx.1 → V)) → (Fin d → V) := fun p =>
    dualFrequencyAction Mleft (fun k => p.1 k + p.2 k)
  let freqRight : ((Fin idx.1 → V) × (Fin idx.1 → V)) → (Fin d → V) := fun q =>
    dualFrequencyAction Mright (fun k => q.1 k + q.2 k)
  simpa [coeffLeft, coeffRight, freqLeft, freqRight] using
    (sum_pair_coeff_if_freq_eq_le_sqrt_fiberSums coeffLeft coeffRight
      freqLeft freqRight)

/--
For a single row `s`, the fiber square mass of pairs `(T, T')` grouped by
`commonAmbientCoeffMap C s (T + T')` equals the pair-square mass
`commonAmbientPairSqMass F idx C s s`. This is a fourth-moment mass of the row-`s` factor with
itself, not the zoom-square mass of a single frequency.
-/
theorem commonAmbientCoeffMap_selfFiberSq_eq_pairSqMass
    {l d : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4) :
    (∑ freq : Fin d → V,
      (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
        (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
          (if dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap C s)
                (fun k => p.1 k + p.2 k) = freq then
            1 else 0)) ^ 2) =
      MainTheorem.Boundary.commonAmbientPairSqMass F idx C s s := by
  classical
  rw [MainTheorem.Boundary.commonAmbientPairSqMass_eq_sum_transportPair_sq B hB F idx C s s]
  apply Finset.sum_congr rfl
  intro freq _
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [dualFrequencyAction_add]
  simp [MainTheorem.Boundary.commonAmbientCoeffMap]
  split <;> simp_all

/--
For rows `s` and `t` of the common-ambient coefficient map, the four-frequency sum restricted to
`C_s (T₁ + T₃) = C_t (T₂ + T₄)` is at most
`√(commonAmbientPairSqMass F idx C s s) * √(commonAmbientPairSqMass F idx C t t)`. This is
`sourcePairCoeff_commonAmbientEq_le_sqrt_fiberSums` combined with
`commonAmbientCoeffMap_selfFiberSq_eq_pairSqMass`.
-/
theorem sourcePairCoeff_commonAmbientEq_le_sqrt_selfPairSqMass
    {l d : ℕ} {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V]
    [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s t : Fin 4) :
    (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
        ∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
          (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
              fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
            (if dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap C s)
                  (fun k => p.1 k + p.2 k) =
                dualFrequencyAction
                  (MainTheorem.Boundary.commonAmbientCoeffMap C t)
                  (fun k => q.1 k + q.2 k) then
              1 else 0)) ≤
      √(MainTheorem.Boundary.commonAmbientPairSqMass F idx C s s) *
        √(MainTheorem.Boundary.commonAmbientPairSqMass F idx C t t) := by
  classical
  have hcs :=
    sourcePairCoeff_commonAmbientEq_le_sqrt_fiberSums B F idx
      (MainTheorem.Boundary.commonAmbientCoeffMap C s)
      (MainTheorem.Boundary.commonAmbientCoeffMap C t)
  rw [commonAmbientCoeffMap_selfFiberSq_eq_pairSqMass B hB F idx C s,
    commonAmbientCoeffMap_selfFiberSq_eq_pairSqMass B hB F idx C t] at hcs
  exact hcs

open Boolean
/--
**Term₁ row-fiber Cauchy–Schwarz in rank-layout coordinates.** The Term₁ four-frequency sum,
with `T₁` and `T₃` in rank-layout coordinates and restricted to the condition that row 2 of the
common-ambient map at `T₂ + T₄` equals row 0 at `T₁ + T₃`, is at most the product of the square
roots of the row-0 and row-2 fiber square masses. In Lemma 7.2 the row-0 mass is then compared
with the corrected Term₁ first factor and the row-2 mass with the shifted Parseval zoom mass.
-/
theorem MainTheorem.FourierBounds.termOneRankLayoutPair_rowZeroFilter_le_sqrt_fiberSums
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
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
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 0)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0) ≤
      √(∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
          (∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
                    (fun k => p.1 k + p.2 k) = freq then
                1 else 0)) ^ 2) *
        √(∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
          (∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction
                    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
                    (fun k => q.1 k + q.2 k) = freq then
                1 else 0)) ^ 2) := by
  classical
  let M0 :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0
  let M2 :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2
  have hcs := sourcePairCoeff_commonAmbientEq_le_sqrt_fiberSums B F idx M0 M2
  have hreindex :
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
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction M2 (fun k => T2 k + T4 k) =
                              dualFrequencyAction M0 (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0) =
        ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
          ∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction M0 (fun k => p.1 k + p.2 k) =
                  dualFrequencyAction M2 (fun k => q.1 k + q.2 k) then
                1 else 0) := by
    calc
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
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                            (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                              fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          if dualFrequencyAction M2 (fun k => T2 k + T4 k) =
                              dualFrequencyAction M0 (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0) =
          ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
            ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
              fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                    fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                  (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                    fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                if dualFrequencyAction M2 (fun k => T2 k + T4 k) =
                    dualFrequencyAction M0 (fun k => T1 k + T3 k) then
                  (1 : ℝ) else 0 := by
            exact sum_termOneRankLayoutFrequency_pair_eq_sum data
              (fun T1 T3 =>
                ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                  fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
                      (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                        fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                    if dualFrequencyAction M2 (fun k => T2 k + T4 k) =
                        dualFrequencyAction M0 (fun k => T1 k + T3 k) then
                      (1 : ℝ) else 0)
      _ =
        ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
          ∑ q : (Fin idx.1 → V) × (Fin idx.1 → V),
            (fourierCoeff B (theorem213ZoomLevelTable F idx) p.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) p.2) *
              (fourierCoeff B (theorem213ZoomLevelTable F idx) q.1 *
                fourierCoeff B (theorem213ZoomLevelTable F idx) q.2) *
              (if dualFrequencyAction M0 (fun k => p.1 k + p.2 k) =
                  dualFrequencyAction M2 (fun k => q.1 k + q.2 k) then
                1 else 0) := by
          simp only [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro T1 _
          apply Finset.sum_congr rfl
          intro T3 _
          apply Finset.sum_congr rfl
          intro T2 _
          apply Finset.sum_congr rfl
          intro T4 _
          by_cases h :
              dualFrequencyAction M0 (fun k => T1 k + T3 k) =
                dualFrequencyAction M2 (fun k => T2 k + T4 k)
          · rw [ite_eq_left h, ite_eq_left h.symm]
          · rw [ite_eq_right h]
            have hsymm :
                ¬ dualFrequencyAction M2 (fun k => T2 k + T4 k) =
                  dualFrequencyAction M0 (fun k => T1 k + T3 k) := by
              intro h'
              exact h h'.symm
            rw [ite_eq_right hsymm]
  rw [hreindex]
  exact hcs


end Grassmann.Pseudorandom
