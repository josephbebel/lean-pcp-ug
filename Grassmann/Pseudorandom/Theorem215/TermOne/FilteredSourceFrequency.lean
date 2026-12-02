import Grassmann.Pseudorandom.Theorem215.FourierBounds.K3TargetSourceTransport

/-!
# Filtered Term₁ source-frequency sum

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for `Term₁` of equation (30), which pairs the
frequencies `T₁, T₃` of `λ₁` (matrix `M₁`) with `T₂, T₄` of `λ₃` (`M₃`). The first-factor
frequencies are written in the rank layout `(pref, Qt, shared, left)` of Lemma 3.20, whose role
`(shared,left)` consists of the frequency blocks `(W, Y, D)` and `(Q, N, P, T)` of (29). *Live*
coordinates are the §7 variables `K_s` on which the factors are Fourier-expanded; `K₃ = (a,
(p+q)_{Δ₀∪Δ₁})`, and since `M₃` reads `p + q`, its `(p+q)` coordinates have a `P` copy
(`K₃TargetP`) and a `Q` copy (`K₃TargetQ`) among the live coordinates. The file rewrites the
filtered Term₁ source-frequency sum through the first/third rank-layout reindexing, identifies
the signed source filter with the static/M₁/M₃-live filter `SourceFourFreqStaticM1M3LiveFilter`,
and derives what the filter says about the second/fourth pair `(T₂,T₄)`: for equal roles, its
M₃ live pair is zero; in general, it satisfies a shifted K₃-source condition, and its M₃ live
readout lies in the range of the third-factor role readout on the matched K₃ slices.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The filtered Term₁ source-frequency sum after the first/third rank-layout reindexing: the
specialization of `MainTheorem.FourierBounds.sum_sourceFourFreq_eq_termOneRankLayoutPair` to
`StaticM1M3LiveFilter` and the four-coefficient source weight. All M₁ coordinates of the Lemma 7.2
sum appear as `(pref, Qt, shared, left)`, while the M₃ pair is still the raw `(T₂,T₄)` block.
-/
theorem MainTheorem.FourierBounds.sum_staticM1M3LiveFilter_eq_termOneRankLayoutPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q) =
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
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        let T1 := termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                        let T3 := termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                        let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
                        if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
                          MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
                        else 0 := by
  classical
  calc
    (∑ q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data,
        MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q)
        = ∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V,
            if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
              MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
            else 0 := by
          rw [← Finset.sum_filter]
          simp
    _ = _ :=
        MainTheorem.FourierBounds.sum_sourceFourFreq_eq_termOneRankLayoutPair data
          (fun q =>
            if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
              MainTheorem.FourierBounds.sourceFourFreqCoeff B F idx q
            else 0)

open Boolean
/--
The Term₁ signed source filter (the `(0,2)` split-pair equality) is the static/M₁/M₃-live filter
`SourceFourFreqStaticM1M3LiveFilter` of Lemma 7.2.
-/
theorem MainTheorem.FourierBounds.sourceFourFreq_filter_splitPairEq_eq_static_m1_m3LiveCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    ((Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
        (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q)) =
      MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data := by
  classical
  ext q
  simp only [MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_m1_m3LiveCoeffMap data q

open Boolean
/--
For source quadruples whose `(T₁,T₃)` entries are two Term₁ first-factor rank-layout frequencies
with the same `Qt/shared/left` blocks, membership in `StaticM1M3LiveFilter` is equivalent to the
static condition together with the vanishing of the M₃ live readout of `(T₂,T₄)`. The M₁ live
readout of `(T₁,T₃)` vanishes by cancellation between the rank layout and the live map.
-/
theorem MainTheorem.FourierBounds.rankLayoutPair_mem_staticM1M3LiveFilter_iff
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
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data ↔
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q ∧
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) = fun _ => 0 := by
  classical
  dsimp only
  simp only [MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hzero :=
    termOne_m1LiveCoeffMap_rankLayout_pair_eq_zero data hb
      pref1 pref2 Qt shared left freq
  constructor
  · intro h
    exact ⟨h.1, by rw [← h.2, hzero]⟩
  · intro h
    exact ⟨h.1, by rw [hzero, h.2]⟩

open Boolean
/--
For arbitrary Term₁ rank-layout first/third role data, membership in the static/M₁/M₃-live filter
gives the shifted K₃-source condition on `(T₂,T₄)`, where the shift is the sum of the two M₁ live
readouts on the `K₃TargetP` coordinates. For equal roles the shift is zero
(`MainTheorem.FrequencyFilters.m3K3SourceMap_shiftedGuard_sameRole`).
-/
theorem MainTheorem.FourierBounds.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_shift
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
    (T2 T4 : Fin idx.1 → V) :
    let T1 : Fin idx.1 → V :=
      Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
    let T3 : Fin idx.1 → V :=
      Grassmann.Pseudorandom.termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
    let q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V := ((T1, T2), (T3, T4))
    q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data →
      dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
        fun k =>
          termOneK1OnK3TargetPOfRoles data shared1 left1 k +
            termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
  classical
  dsimp only
  intro hmem
  have hfilter :
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
          ((termOneRankLayoutFrequency data pref1 Qt1 shared1 left1, T2),
            (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2, T4)) ∧
        dualFrequencyAction data.m1LiveCoeffMap
            (fun k =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k) := by
    simpa [MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter] using hmem
  funext k
  have htarget := congrFun hfilter.2
    (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6) k)
  rw [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP] at htarget
  exact htarget.symm.trans
    (termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP data hb
      pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2 k)

open Boolean
/--
Live-only form of
`MainTheorem.FourierBounds.rankLayoutPair_mem_staticM1M3LiveFilter_imp_m3K3Source_shift`: for
rank-layout first/third frequencies, equality of the M₁ and M₃ live projections already implies
the shifted `K₃TargetP` condition on `(T₂,T₄)`.
-/
theorem MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3K3Source_shift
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
    (T2 T4 : Fin idx.1 → V)
    (hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun k =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) =
        dualFrequencyAction data.m3LiveCoeffMap (fun k => T2 k + T4 k)) :
    dualFrequencyAction data.m3K3SourceMap (fun k => T2 k + T4 k) =
      fun k =>
        termOneK1OnK3TargetPOfRoles data shared1 left1 k +
          termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
  classical
  funext k
  have htarget := congrFun hlive
    (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6) k)
  rw [data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP] at htarget
  exact htarget.symm.trans
    (termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP data hb
      pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2 k)

open Boolean
/--
Under the live equation, the M₃ live readout of `(T₂,T₄)` lies in the range of the Term₁
third-factor role readout on the matched `K₃TargetP/Q` slices: there are `shared₃` and `freq₃`
such that `termOneThirdLiveFreqOfRoles data shared₃ left₁ freq₃` agrees with that readout on these
slices.

The proof uses the K₃ matched-copy range theorem: the matched `P/Q` copies give equality of the
two M₃ slices, and the live equation with the paired M₁ readout forces the `S0` and `X1` slots to
vanish through the `Q/D/N` role agreement.
-/
theorem MainTheorem.FourierBounds.rankLayoutPair_liveEq_imp_m3LiveCoeffMap_exists_termOneThirdRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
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
    (T2 T4 : Fin idx.1 → V)
    (hlive :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun r =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
        dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)) :
    ∃ shared3 :
        Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right,
      ∃ freq3 :
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
        (∀ k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1,
          termOneThirdLiveFreqOfRoles data shared3 left1 freq3
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k)) ∧
        (∀ k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1,
          termOneThirdLiveFreqOfRoles data shared3 left1 freq3
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r)
              (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) k)) := by
  classical
  let T13 : Fin idx.1 → V := fun r =>
    termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
      termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r
  let T24 : Fin idx.1 → V := fun r => T2 r + T4 r
  let live :
      CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → V :=
    dualFrequencyAction data.m3LiveCoeffMap T24
  have hlive' : dualFrequencyAction data.m1LiveCoeffMap T13 =
      dualFrequencyAction data.m3LiveCoeffMap T24 := by
    simpa [T13, T24] using hlive
  have hQDN :
      left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N :=
    termOne_rankLayout_liveEq_imp_QDN_eq data hb pref1 pref2 Qt1 Qt2
      shared1 shared2 left1 left2 freq1 freq2 T2 T4 hlive
  have hPQ :
      ∀ k :
        Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1,
        live
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) =
          live
            (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) := by
    intro k
    exact data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP_eq_K3TargetQ T24 k
  have hS0 :
      ∀ i : Fin data.HN.carriers.psi7a,
        live
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inl i)))) =
          0 := by
    intro i
    calc
      live
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inl i))))
          =
        dualFrequencyAction data.m1LiveCoeffMap T13
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inl (Sum.inl i)))) := by
            exact (congrFun hlive'
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6)
                (Sum.inr (Sum.inl (Sum.inl i))))).symm
      _ =
        termOneK1OnK3TargetPOfRoles data shared1 left1 (Sum.inr (Sum.inl (Sum.inl i))) +
          termOneK1OnK3TargetPOfRoles data shared2 left2 (Sum.inr (Sum.inl (Sum.inl i))) := by
            simpa [T13] using
              termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP data hb
                pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
                (Sum.inr (Sum.inl (Sum.inl i)))
      _ = 0 := by
            simpa [termOneK1OnK3TargetPOfRoles, ← congrFun hQDN.1 i] using
              add_self_eq_zero_of_f2 (left1.Q i)
  have hX1 :
      ∀ i : Fin data.HN.carriers.delta1,
        live
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr i))) =
          0 := by
    intro i
    calc
      live
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr i)))
          =
        dualFrequencyAction data.m1LiveCoeffMap T13
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr i))) := by
            exact (congrFun hlive'
              (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                (phi6 := data.HN.carriers.phi6) (Sum.inr (Sum.inr i)))).symm
      _ =
        termOneK1OnK3TargetPOfRoles data shared1 left1 (Sum.inr (Sum.inr i)) +
          termOneK1OnK3TargetPOfRoles data shared2 left2 (Sum.inr (Sum.inr i)) := by
            simpa [T13] using
              termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP data hb
                pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
                (Sum.inr (Sum.inr i))
      _ = 0 := by
            simpa [termOneK1OnK3TargetPOfRoles, ← congrFun hQDN.2.2 i] using
              add_self_eq_zero_of_f2 (left1.N i)
  simpa [live, T24] using
    (termOneThirdLiveFreqOfRoles_K3TargetPQ_exists_iff data left1 live).mpr
      ⟨hPQ, hS0, hX1⟩


end Grassmann.Pseudorandom
