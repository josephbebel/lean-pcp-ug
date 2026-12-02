import Grassmann.Pseudorandom.Theorem215.TermOne.PairedM1K1SourceReadout

/-!
# Paired M₁ readout on the K₃ overlap

Part of the bound on the first term Term₁ in Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). For two first-factor frequencies
in rank-layout coordinates, the M₁ coefficient map of their sum vanishes on the third-factor
`P`-copy K₃ coordinates exactly when their overlapping `Q`, `D`, `N` role blocks agree. Combined
with the agreement of the M₃ coefficient map on matched `P`/`Q` copies, this shows that the
equation `M₁(T₁ + T₃) = M₃(T₂ + T₄)` forces `Q`, `D`, `N` agreement
(`termOne_rankLayout_liveEq_imp_QDN_eq`). The file also proves that the M₁ readout vanishes when
the two frequencies share all non-prefix blocks, and ends with the first-factor mass identity
`termOne_reprClearedAvgSq_le_restrictedMass_semidiagonal`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
Under `hb`, the M₁ coefficient map applied to the sum of two rank-layout frequencies vanishes on
all third-factor `P`-copy coordinates `eq29ClearedK3TargetP k` if and only if the two frequencies
have equal `Q`, `D` and `N` role blocks. The proof combines the pointwise value
`termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP` with
`termOneK1OnK3TargetP_sum_eq_zero_iff_QDN_eq`.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP_zero_iff_QDN_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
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
        data.HN.carriers.sigma4) :
    ((fun k :
        Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
          data.HN.carriers.d0Right data.HN.carriers.delta1 =>
        dualFrequencyAction data.m1LiveCoeffMap
          (fun r =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k)) = fun _ => 0) ↔
      left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N := by
  classical
  have hread :
      (fun k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 =>
          dualFrequencyAction data.m1LiveCoeffMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) =
        fun k =>
          termOneK1OnK3TargetPOfRoles data shared1 left1 k +
            termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
    funext k
    exact termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP data hb
      pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2 k
  rw [hread]
  exact termOneK1OnK3TargetP_sum_eq_zero_iff_QDN_eq data shared1 shared2 left1 left2

/--
If the paired `M₁` row sees the same values on the third-factor `P` and `Q`
copies, then the overlapping `Q`, `D`, and `N` role blocks agree.  The `Q`-copy
readout is zero, so equality with the `P`-copy is precisely the vanishing
criterion above.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP_eq_K3TargetQ_imp_QDN_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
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
    (hmatch :
      (fun k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 =>
          dualFrequencyAction data.m1LiveCoeffMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) =
        fun k =>
          dualFrequencyAction data.m1LiveCoeffMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
            (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) :
      left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N := by
  classical
  have hqzero :
      (fun k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 =>
          dualFrequencyAction data.m1LiveCoeffMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
            (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) = fun _ => 0 := by
    funext k
    exact termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetQ data hb
      pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2 k
  have hpzero :
      (fun k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 =>
          dualFrequencyAction data.m1LiveCoeffMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) = fun _ => 0 := by
    rw [hmatch, hqzero]
  exact
    (termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP_zero_iff_QDN_eq
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2).mp hpzero

/--
Under `hb`, if the M₁ coefficient map of the paired first/third frequency equals the M₃
coefficient map of `T2 + T4` (`hlive`), and the M₃ source maps agree on the three matched `P/Q`
copy families of `T2 + T4` (`P0/Q0`, `P0''/Q0''`, `P1/Q1`; hypotheses `hP0`, `hP0pp`, `hP1`), then
the two first-factor frequencies have equal role blocks `Q`, `D` and `N`.
-/
theorem termOne_rankLayout_liveEq_and_m3PQ_imp_QDN_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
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
        dualFrequencyAction data.m3LiveCoeffMap (fun r => T2 r + T4 r))
    (hP0 : ∀ j : Fin data.HN.carriers.psi7a,
      dualFrequencyAction data.m3K3SourceMap (fun r => T2 r + T4 r)
          (Sum.inr (Sum.inl (Sum.inl j))) =
        dualFrequencyAction data.m3K3SourceMapQ (fun r => T2 r + T4 r)
          (Sum.inr (Sum.inl (Sum.inl j))))
    (hP0pp : ∀ j : Fin data.HN.carriers.d0Right,
      dualFrequencyAction data.m3K3SourceMap (fun r => T2 r + T4 r)
          (Sum.inr (Sum.inl (Sum.inr j))) =
        dualFrequencyAction data.m3K3SourceMapQ (fun r => T2 r + T4 r)
          (Sum.inr (Sum.inl (Sum.inr j))))
    (hP1 : ∀ j : Fin data.HN.carriers.delta1,
      dualFrequencyAction data.m3K3SourceMap (fun r => T2 r + T4 r)
          (Sum.inr (Sum.inr j)) =
        dualFrequencyAction data.m3K3SourceMapQ (fun r => T2 r + T4 r)
          (Sum.inr (Sum.inr j))) :
    left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N := by
  classical
  let T13 : Fin idx.1 → V := fun r =>
    termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
      termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r
  let T24 : Fin idx.1 → V := fun r => T2 r + T4 r
  have hmatch :
      (fun k :
          Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
            data.HN.carriers.d0Right data.HN.carriers.delta1 =>
          dualFrequencyAction data.m1LiveCoeffMap T13
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k)) =
        fun k =>
          dualFrequencyAction data.m1LiveCoeffMap T13
            (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) := by
    funext k
    have hP := congrFun hlive
      (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)
    have hQ := congrFun hlive
      (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)
    have hPQ :
        dualFrequencyAction data.m3LiveCoeffMap T24
            (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) =
          dualFrequencyAction data.m3LiveCoeffMap T24
            (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
              (phi6 := data.HN.carriers.phi6) k) :=
      data.dualFrequencyAction_m3LiveCoeffMap_K3TargetP_eq_K3TargetQ_of_pq
        T24 hP0 hP0pp hP1 k
    exact hP.trans (hPQ.trans hQ.symm)
  exact
    termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP_eq_K3TargetQ_imp_QDN_eq
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
      hmatch

/--
Under `hb`, the equation `M₁(T₁ + T₃) = M₃(T₂ + T₄)` (`hlive`) forces the two first-factor
frequencies to have equal role blocks `Q`, `D` and `N`. This is
`termOne_rankLayout_liveEq_and_m3PQ_imp_QDN_eq` with the matched-copy hypotheses supplied by
`dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ`.
-/
theorem termOne_rankLayout_liveEq_imp_QDN_eq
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
    left1.Q = left2.Q ∧ shared1.D = shared2.D ∧ left1.N = left2.N := by
  refine
    termOne_rankLayout_liveEq_and_m3PQ_imp_QDN_eq data hb pref1 pref2 Qt1
      Qt2 shared1 shared2 left1 left2 freq1 freq2 T2 T4 hlive ?_ ?_ ?_
  · intro j
    exact data.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ
      (fun r => T2 r + T4 r) (Sum.inr (Sum.inl (Sum.inl j)))
  · intro j
    exact data.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ
      (fun r => T2 r + T4 r) (Sum.inr (Sum.inl (Sum.inr j)))
  · intro j
    exact data.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ
      (fun r => T2 r + T4 r) (Sum.inr (Sum.inr j))

/--
For two first-factor frequencies with the same `Qt`, `shared` and `left` blocks and arbitrary
prefixes, the M₁ K₁ source readout of their sum is zero: both summands have the same
`termOneK1SourceOfRoles` value, and over `F₂` their sum vanishes.
-/
theorem termOne_m1K1Source_rankLayout_pair_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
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
    dualFrequencyAction data.m1K1SourceMap
        (fun r =>
          finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref1
              (Fin.append Qt
                (Fin.append
                  (Fin.append (Fin.append shared.W shared.Y) shared.D)
                  (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                    left.T)))) r +
          finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref2
              (Fin.append Qt
                (Fin.append
                  (Fin.append (Fin.append shared.W shared.Y) shared.D)
                  (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                    left.T)))) r) =
      fun _ => 0 := by
  classical
  rw [dualFrequencyAction_add]
  funext k
  have h1 := congrFun
    (termOne_m1K1Source_rankLayout_eq data pref1 Qt shared left freq) k
  have h2 := congrFun
    (termOne_m1K1Source_rankLayout_eq data pref2 Qt shared left freq) k
  rw [h1, h2]
  exact add_self_eq_zero_of_f2 _

/--
Under `hb`, the M₁ coefficient map `m1LiveCoeffMap` vanishes on the sum of two first-factor
frequencies with the same `Qt`, `shared` and `left` blocks: it factors through the K₁ map, and the
K₁ source of the sum is zero by `termOne_m1K1Source_rankLayout_pair_eq_zero`.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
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
        data.HN.carriers.sigma4) :
    dualFrequencyAction data.m1LiveCoeffMap
        (fun r =>
          finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref1
              (Fin.append Qt
                (Fin.append
                  (Fin.append (Fin.append shared.W shared.Y) shared.D)
                  (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                    left.T)))) r +
          finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref2
              (Fin.append Qt
                (Fin.append
                  (Fin.append (Fin.append shared.W shared.Y) shared.D)
                  (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                    left.T)))) r) =
      fun _ => 0 := by
  classical
  rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb), ← dualFrequencyAction_comp,
    termOne_m1K1Source_rankLayout_pair_eq_zero data pref1 pref2 Qt shared left freq]
  exact dualFrequencyAction_zeroSource _

/--
**Term₁ first-factor mass and the Lemma 3.20 restricted Fourier mass.**

In the first factor of Lemma 7.2, the `Qt` and `left` frequency blocks are summed outside the
square, the prefix of length `s` is summed inside it, and the shared block is fixed. There is a
prefix value `a` such that this mass is at most `lemma320RestrictedFourierMass` of the prefix
function at `a`; the proof takes `a = 0` and shows equality, by Parseval
(`lemma320RestrictedFourierMass_eq_sum_sq`) and prefix collapse
(`sum_fourierCoeff_append_eq_fourierCoeff_zeroPrefix`). No cardinality factor appears. The
existential form lets the bound be combined with a Lemma 3.20 bound that is uniform in the
prefix. -/
theorem termOne_reprClearedAvgSq_le_restrictedMass_semidiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (_hBasis : BasisInvariant F)
    (_hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4)
    (s : ℕ)
    (hs :
      s +
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                data.HN.carriers.phi6))) =
        idx.1)
    (hlenF :
      (s +
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                  data.HN.carriers.phi6)))) +
          (l - idx.1) =
        l) :
    ∃ a : HVertex (Fin s) V,
      (∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
            data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ left :
          Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
          (∑ pref : Fin s → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx)
              (finTupleCast hs
                (Fin.append pref
                  (Fin.append Qt
                    (Fin.append
                      (Fin.append (Fin.append shared.1.W shared.1.Y) shared.1.D)
                      (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                        left.T)))))) ^ 2) ≤
        lemma320RestrictedFourierMass B
          (lemma320PrefixFunction
            (s := s)
            (t := data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar)
            (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right)
            (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
              data.HN.carriers.phi6)
            (n := l - idx.1)
            (recastTupleFunction hlenF F) a)
          (Fin.append (Fin.append shared.1.W shared.1.Y) shared.1.D) := by
  classical
  -- Prefix collapse identifies the mass at the zero prefix.
  refine ⟨0, ?_⟩
  -- Parseval reshapes the mass; flatten the left sum and collapse the prefix sum.
  apply le_of_eq
  rw [lemma320RestrictedFourierMass_eq_sum_sq B hB
    (lemma320PrefixFunction
      (s := s)
      (t := data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right)
      (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
        data.HN.carriers.phi6)
      (n := l - idx.1)
      (recastTupleFunction hlenF F) (0 : HVertex (Fin s) V))
    (Fin.append (Fin.append shared.1.W shared.1.Y) shared.1.D)]
  refine Finset.sum_congr rfl (fun Qt _ => ?_)
  rw [← sum_termOneLeft_append_eq_sum data.HN.carriers.psi7a data.HN.carriers.delta1
    data.HN.carriers.phi5 data.HN.carriers.phi6
    (fun Tf =>
      (fourierCoeff B
        (lemma320PrefixFunction (recastTupleFunction hlenF F) (0 : HVertex (Fin s) V))
        (Fin.append Qt
          (Fin.append (Fin.append (Fin.append shared.1.W shared.1.Y) shared.1.D) Tf))) ^ 2)]
  refine Finset.sum_congr rfl (fun left _ => ?_)
  rw [termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff B hB F hs hlenF]

end Grassmann.Pseudorandom
