import Grassmann.Pseudorandom.Theorem215.TermOne.SourceFilterRewrite

/-!
# Same-role normalization of the K₃ source indicator

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for `Term₁` of equation (30), which pairs `λ₁` on `M₁`
with `λ₃` on `M₃`. The frequencies `T₁, T₃` of the first factor are written in the rank layout
`(pref, Qt, shared, left)` of Lemma 3.20, whose *role* `(shared, left)` consists of the frequency
blocks `(W, Y, D)` and `(Q, N, P, T)` of (29); `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` are the live variables
of `M₃`, read through its seven-block source map `m3K3SourceMap`. When the role blocks of the
first and third frequencies `(T₁,T₃)` coincide, the K₃-target shift in the M₃ source indicator
cancels in characteristic two, so the indicator becomes the M₃ diagonal condition on the
second/fourth pair `(T₂,T₄)`. The file derives the resulting consequences of the
static/M₁/M₃-live frequency filter (the frequency constraints on the static coordinates and the
equality of the `M₁` and `M₃` live coefficients) and the factorizations of the four zoom
coefficients, pointwise and summed over `(T₂,T₄)`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
Same-role normalization: the indicator of `m3K3SourceMap (T₂ + T₄) = s + s`, where `s` is the
K₃-target shift of a single role assignment, equals the indicator of
`m3K3SourceMap T₂ = m3K3SourceMap T₄`, since `s + s = 0` in characteristic two.
-/
theorem MainTheorem.FrequencyFilters.m3K3SourceMap_shiftedGuard_sameRole
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (T2 T4 : Fin idx.1 → V) :
    (if dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
        fun k =>
          termOneK1OnK3TargetPOfRoles data shared left k +
            termOneK1OnK3TargetPOfRoles data shared left k then
      (1 : ℝ) else 0) =
      if dualFrequencyAction data.m3K3SourceMap T2 =
          dualFrequencyAction data.m3K3SourceMap T4 then
        (1 : ℝ) else 0 := by
  classical
  have hshiftZero :
      (fun k =>
          termOneK1OnK3TargetPOfRoles data shared left k +
            termOneK1OnK3TargetPOfRoles data shared left k) =
        fun _ => 0 := by
    funext k
    exact add_self_eq_zero_of_f2 _
  have hiff :
      dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
          (fun k =>
            termOneK1OnK3TargetPOfRoles data shared left k +
              termOneK1OnK3TargetPOfRoles data shared left k) ↔
        dualFrequencyAction data.m3K3SourceMap T2 =
          dualFrequencyAction data.m3K3SourceMap T4 := by
    rw [hshiftZero]
    exact dualFrequencyAction_add_eq_zero_iff_eq_of_f2 data.m3K3SourceMap T2 T4
  by_cases h :
      dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
        fun k =>
          termOneK1OnK3TargetPOfRoles data shared left k +
            termOneK1OnK3TargetPOfRoles data shared left k
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h]
    have hdiag :
        dualFrequencyAction data.m3K3SourceMap T2 ≠
          dualFrequencyAction data.m3K3SourceMap T4 := by
      intro hdiag
      exact h (hiff.mpr hdiag)
    rw [ite_eq_right hdiag]

open Boolean
/--
K₃-source consequence of the Term₁ rank-layout filter. If the `(T₁,T₃)` pair is one of the
equal-role rank-layout pairs and the four frequencies lie in the static/M₁/M₃-live filter, then
the static constraint holds and the seven-slot K₃ source readout of the `(T₂,T₄)` pair
vanishes.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_imp_static_k3SourceZero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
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
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q ∧
        dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) = fun _ => 0 := by
  classical
  dsimp only
  intro hmem
  have hfilter :=
    (MainTheorem.FourierBounds.rankLayoutPair_mem_staticM1M3LiveFilter_iff
      data hb pref1 pref2 Qt shared left freq T2 T4).mp hmem
  exact ⟨hfilter.1,
    MainTheorem.FourierBounds.m3K3SourceMap_eq_zero_of_m3LiveCoeffMap_eq_zero data
      (fun k => T2 k + T4 k) hfilter.2⟩

open Boolean
/--
For rank-layout Term₁ first/third frequencies, membership in the static/M₁/M₃-live filter
forces the `(T₂,T₄)` pair onto the K₃ diagonal `m3K3SourceMap T₂ = m3K3SourceMap T₄` used in
the M₃ Parseval step.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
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
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      dualFrequencyAction data.m3K3SourceMap T2 =
        dualFrequencyAction data.m3K3SourceMap T4 := by
  classical
  dsimp only
  intro hmem
  have hzero :=
    (MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_imp_static_k3SourceZero
      data hb pref1 pref2 Qt shared left freq T2 T4 hmem).2
  exact (dualFrequencyAction_add_eq_zero_iff_eq_of_f2 data.m3K3SourceMap T2 T4).mp hzero

open Boolean
/--
Indicator form of
`MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_eq`: under
the filter, the M₃ K₃-diagonal indicator equals `1`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_m3K3Indicator_eq_one
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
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
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      (if dualFrequencyAction data.m3K3SourceMap T2 =
          dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0) = 1 := by
  classical
  dsimp only
  intro hmem
  have hdiag :=
    MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_eq
      data hb pref1 pref2 Qt shared left freq T2 T4 hmem
  simp [hdiag]

open Boolean
/--
Source-coefficient split for rank-layout Term₁ first/third frequencies. Under the
static/M₁/M₃-live filter, the M₃ K₃-diagonal indicator is `1`, so the product of the four zoom
coefficients equals the M₁ first/third product times the M₃ diagonal product.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_sourceFourFreqCoeff_eq_m1Product_mul_m3Diagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q =
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap T2 =
                  dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0)) := by
  classical
  dsimp only
  intro hmem
  have hindicator :=
    MainTheorem.FrequencyFilters.rankLayoutPair_mem_staticM1M3LiveFilter_m3K3Indicator_eq_one
      data hb pref1 pref2 Qt shared left freq T2 T4 hmem
  rw [hindicator]
  simp [MainTheorem.FourierBounds.sourceFourFreqCoeff]
  ring

open Boolean
/--
Filtered-summand version of
`MainTheorem.FrequencyFilters.rankLayoutPair_sourceFourFreqCoeff_eq_m1Product_mul_m3Diagonal`.
For a fixed Term₁ rank-layout first/third pair, the four-coefficient summand times the source
filter indicator equals the M₁ prefix-pair product times the M₃ diagonal summand, with the source
filter kept as an indicator.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_m3Filtered
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
      MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
    else 0) =
      (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
            (if dualFrequencyAction data.m3K3SourceMap T2 =
                dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0)) *
        (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          1 else 0) := by
  classical
  dsimp only
  by_cases hmem :
      (let T1 : Fin idx.1 → V :=
        finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append pref1
            (Fin.append Qt
              (Fin.append
                (Fin.append (Fin.append shared.W shared.Y) shared.D)
                (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                  left.T))))
      let T3 : Fin idx.1 → V :=
        finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append pref2
            (Fin.append Qt
              (Fin.append
                (Fin.append (Fin.append shared.W shared.Y) shared.D)
                (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                  left.T))))
      let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
      q ∈
        MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data)
  · have hsplit :=
      MainTheorem.FrequencyFilters.rankLayoutPair_sourceFourFreqCoeff_eq_m1Product_mul_m3Diagonal
        data hb B F pref1 pref2 Qt shared left freq T2 T4 hmem
    rw [ite_eq_left hmem, ite_eq_left hmem, hsplit]
    ring
  · rw [ite_eq_right hmem, ite_eq_right hmem]
    ring

open Boolean
/--
Sum over `(T₂,T₄)` of
`MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_m3Filtered`.
-/
theorem MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeffSum_eq_m1Product_mul_m3Filtered
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref1 pref2 :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) :
    let T1 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref1
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    let T3 : Fin idx.1 → V :=
      finTupleCast (termOnePrefixRankLayout_data data)
        (Fin.append pref2
          (Fin.append Qt
            (Fin.append
              (Fin.append (Fin.append shared.W shared.Y) shared.D)
              (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                left.T))))
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
            MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx ((T1, T2), (T3, T4))
        else 0) =
      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
            fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
              (if dualFrequencyAction data.m3K3SourceMap T2 =
                  dualFrequencyAction data.m3K3SourceMap T4 then (1 : ℝ) else 0)) *
          (if (((T1, T2), (T3, T4)) : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) ∈
              MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
            1 else 0) := by
  classical
  dsimp only
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  exact
    MainTheorem.FrequencyFilters.rankLayoutPair_filteredCoeff_eq_m1Product_mul_m3Filtered
      data hb B F pref1 pref2 Qt shared left freq T2 T4


end Grassmann.Pseudorandom
