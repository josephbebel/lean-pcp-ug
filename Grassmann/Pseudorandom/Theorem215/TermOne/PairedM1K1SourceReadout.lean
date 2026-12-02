import Grassmann.Pseudorandom.Theorem215.TermOne.ZoomLevelPrefixAgreement

/-!
# Paired M₁ K₁-source readout

Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), bounds a first term Term₁ that pairs two frequencies written in
rank-layout coordinates (`termOneRankLayoutFrequency`). This file computes the M₁ readouts of
the sum of two such frequencies: the K₁ source readout and the full coefficient map
`m1LiveCoeffMap`, for independent role tuples; their zero fibers, which are exactly the pairs
with equal `(shared, left)` roles; and their values at the third-factor coordinates
`K₃TargetP` and `K₃TargetQ`.

Several statements assume `hb : data.form18Basis = data.migratedForm18Basis`, which says that
the basis chosen in the normal form is basis (26) on the form-(18) index.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
The K₁ source readout `dualFrequencyAction m1K1SourceMap` of the sum of two rank-layout
frequencies is the sum `termOneK1SourceOfRoles data shared1 left1 freq1 +
termOneK1SourceOfRoles data shared2 left2 freq2`. The two role tuples are independent, unlike in
`termOne_m1K1Source_rankLayout_pair_eq_zero`, so the readout is in general nonzero.
-/
theorem termOne_m1K1Source_rankLayout_pair_eq_sum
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
    dualFrequencyAction data.m1K1SourceMap
        (fun r =>
          termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
            termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
      fun k =>
        termOneK1SourceOfRoles data shared1 left1 freq1 k +
          termOneK1SourceOfRoles data shared2 left2 freq2 k := by
  classical
  rw [dualFrequencyAction_add]
  funext k
  have h1 := congrFun
    (termOne_m1K1Source_rankLayout_eq data pref1 Qt1 shared1 left1 freq1) k
  have h2 := congrFun
    (termOne_m1K1Source_rankLayout_eq data pref2 Qt2 shared2 left2 freq2) k
  change
    dualFrequencyAction data.m1K1SourceMap
          (finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref1
              (Fin.append Qt1
                (Fin.append
                  (Fin.append (Fin.append shared1.W shared1.Y) shared1.D)
                  (Fin.append (Fin.append (Fin.append left1.Q left1.N) left1.P)
                    left1.T)))))
          k +
        dualFrequencyAction data.m1K1SourceMap
          (finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref2
              (Fin.append Qt2
                (Fin.append
                  (Fin.append (Fin.append shared2.W shared2.Y) shared2.D)
                  (Fin.append (Fin.append (Fin.append left2.Q left2.N) left2.P)
                    left2.T)))))
          k =
      termOneK1SourceOfRoles data shared1 left1 freq1 k +
        termOneK1SourceOfRoles data shared2 left2 freq2 k
  rw [h1, h2]

/--
The K₁ source readout of the sum of two rank-layout frequencies vanishes if and only if the two
`(shared, left)` role tuples agree. The prefix, `Qt` and frozen `freq` blocks do not matter,
because the K₁ source reads only the seven role blocks `W, Y, D, Q, N, P, T`, and over `F₂` a
sum of two values is zero exactly when they are equal.
-/
theorem termOne_m1K1Source_rankLayout_pair_eq_zero_iff_roles_eq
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
    (dualFrequencyAction data.m1K1SourceMap
        (fun r =>
          termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
            termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) = fun _ => 0)
      ↔ shared1 = shared2 ∧ left1 = left2 := by
  classical
  constructor
  · intro hzero
    have hsourceZero :
        (fun k =>
            termOneK1SourceOfRoles data shared1 left1 freq1 k +
              termOneK1SourceOfRoles data shared2 left2 freq2 k) = fun _ => 0 := by
      rw [← termOne_m1K1Source_rankLayout_pair_eq_sum data pref1 pref2 Qt1 Qt2
        shared1 shared2 left1 left2 freq1 freq2]
      exact hzero
    have hsourceEq :
        termOneK1SourceOfRoles data shared1 left1 freq1 =
          termOneK1SourceOfRoles data shared2 left2 freq2 := by
      funext k
      exact (add_eq_zero_iff_eq_of_f2
        (termOneK1SourceOfRoles data shared1 left1 freq1 k)
        (termOneK1SourceOfRoles data shared2 left2 freq2 k)).mp
        (congrFun hsourceZero k)
    exact termOneK1SourceOfRoles_injective_roles data shared1 shared2 left1 left2
      freq1 freq2 hsourceEq
  · rintro ⟨rfl, rfl⟩
    rw [termOne_m1K1Source_rankLayout_pair_eq_sum data pref1 pref2 Qt1 Qt2
      shared1 shared1 left1 left1 freq1 freq2]
    funext k
    have hfreq := congrFun
      (termOneK1SourceOfRoles_freq_irrel data shared1 left1 freq1 freq2) k
    rw [hfreq]
    exact add_self_eq_zero_of_f2 _

/--
Under `hb`, the M₁ coefficient map `m1LiveCoeffMap` applied to the sum of two rank-layout
frequencies equals the cleared K₁ map `eq29ClearedK1Map` applied to the sum of the two K₁
sources. This follows from `termOne_m1K1Source_rankLayout_pair_eq_sum` and the factorization
`m1LiveCoeffMap = K1Map ∘ m1K1SourceMap`.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_eq_K1Map_sum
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
    dualFrequencyAction data.m1LiveCoeffMap
        (fun r =>
          termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
            termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
      dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (fun k =>
          termOneK1SourceOfRoles data shared1 left1 freq1 k +
            termOneK1SourceOfRoles data shared2 left2 freq2 k) := by
  classical
  rw [m1LiveCoeffMap_eq_K1Map_comp A data (Basis26.readsM1Block_of_migrated data hb), ← dualFrequencyAction_comp,
    termOne_m1K1Source_rankLayout_pair_eq_sum data pref1 pref2 Qt1 Qt2
      shared1 shared2 left1 left2 freq1 freq2]

/--
Under `hb`, the M₁ coefficient map `m1LiveCoeffMap` vanishes on the sum of two rank-layout
frequencies if and only if their `(shared, left)` role tuples agree, as for the K₁ source in
`termOne_m1K1Source_rankLayout_pair_eq_zero_iff_roles_eq`. The forward direction uses the
factorization `m1LiveCoeffMap = K1Map ∘ m1K1SourceMap` and injectivity of the cleared K₁ map.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_eq_zero_iff_roles_eq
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
    (dualFrequencyAction data.m1LiveCoeffMap
        (fun r =>
          termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
            termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) = fun _ => 0)
      ↔ shared1 = shared2 ∧ left1 = left2 := by
  classical
  let K1Map :=
    eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1
  let src :=
    fun k =>
      termOneK1SourceOfRoles data shared1 left1 freq1 k +
        termOneK1SourceOfRoles data shared2 left2 freq2 k
  constructor
  · intro hzero
    have himageZero :
        dualFrequencyAction K1Map src = fun _ => 0 := by
      rw [← termOne_m1LiveCoeffMap_rankLayout_pair_eq_K1Map_sum data hb
        pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2]
      exact hzero
    have hsourceZero : src = fun _ => 0 := by
      have himageZero' :
          dualFrequencyAction K1Map src =
            dualFrequencyAction K1Map (fun _ => (0 : V)) := by
        rw [dualFrequencyAction_zeroSource]
        exact himageZero
      exact (dualFrequencyAction_eq29ClearedK1Map_injective
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1)
        himageZero'
    have hm1K1Zero :
        dualFrequencyAction data.m1K1SourceMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
          fun _ => 0 := by
      rw [termOne_m1K1Source_rankLayout_pair_eq_sum data pref1 pref2 Qt1 Qt2
        shared1 shared2 left1 left2 freq1 freq2]
      exact hsourceZero
    exact (termOne_m1K1Source_rankLayout_pair_eq_zero_iff_roles_eq data
      pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2).mp hm1K1Zero
  · intro hroles
    have hm1K1Zero :
        dualFrequencyAction data.m1K1SourceMap
            (fun r =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
          fun _ => 0 :=
      (termOne_m1K1Source_rankLayout_pair_eq_zero_iff_roles_eq data
        pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2).mpr hroles
    have hsourceZero : src = fun _ => 0 := by
      change
        (fun k =>
          termOneK1SourceOfRoles data shared1 left1 freq1 k +
            termOneK1SourceOfRoles data shared2 left2 freq2 k) = fun _ => 0
      rw [← termOne_m1K1Source_rankLayout_pair_eq_sum data pref1 pref2 Qt1 Qt2
        shared1 shared2 left1 left2 freq1 freq2]
      exact hm1K1Zero
    rw [termOne_m1LiveCoeffMap_rankLayout_pair_eq_K1Map_sum data hb
      pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2]
    change dualFrequencyAction K1Map src = fun _ => 0
    rw [hsourceZero]
    exact dualFrequencyAction_zeroSource K1Map

/--
Indicator form of `termOne_m1LiveCoeffMap_rankLayout_pair_eq_zero_iff_roles_eq`: under `hb`, the
`0/1` indicator that the M₁ readout of the paired frequency is zero equals the indicator that the
two `(shared, left)` role tuples are equal.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_zeroIndicator_eq_rolesEq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [DecidableEq V] [AddCommGroup V] [Module F2 V]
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
    [Decidable (shared1 = shared2 ∧ left1 = left2)] :
    (if dualFrequencyAction data.m1LiveCoeffMap
          (fun r =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
        fun _ => 0 then (1 : ℝ) else 0) =
      if shared1 = shared2 ∧ left1 = left2 then (1 : ℝ) else 0 := by
  classical
  have hiff :=
    termOne_m1LiveCoeffMap_rankLayout_pair_eq_zero_iff_roles_eq
      data hb pref1 pref2 Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2
  by_cases hzero :
      dualFrequencyAction data.m1LiveCoeffMap
          (fun r =>
            termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
              termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r) =
        fun _ => 0
  · rw [ite_eq_left hzero, ite_eq_left (hiff.mp hzero)]
  · have hroles : ¬ (shared1 = shared2 ∧ left1 = left2) := by
      intro h
      exact hzero (hiff.mpr h)
    rw [ite_eq_right hzero, ite_eq_right hroles]

/--
Under `hb`, the M₁ coefficient map applied to the sum of two rank-layout frequencies takes, at the
third-factor coordinate `eq29ClearedK3TargetP k`, the value
`termOneK1OnK3TargetPOfRoles data shared1 left1 k +
termOneK1OnK3TargetPOfRoles data shared2 left2 k`. The `A` slots of the `AYZ` copies contribute
zero, and the common `P` slots read the `Q, D, N` role data.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP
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
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m1LiveCoeffMap
        (fun r =>
          termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
            termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      termOneK1OnK3TargetPOfRoles data shared1 left1 k +
        termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
  classical
  rw [congrFun
    (termOne_m1LiveCoeffMap_rankLayout_pair_eq_K1Map_sum data hb pref1 pref2
      Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2)
    (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6) k)]
  rw [dualFrequencyAction_add]
  have h1 :
      dualFrequencyAction
          (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1)
          (termOneK1SourceOfRoles data shared1 left1 freq1)
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) =
        termOneK1OnK3TargetPOfRoles data shared1 left1 k := by
    rw [← congrFun
      (termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map data shared1 left1 freq1)
      (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)]
    exact termOneLiveFreqOfRoles_K3TargetP data shared1 left1 freq1 k
  have h2 :
      dualFrequencyAction
          (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1)
          (termOneK1SourceOfRoles data shared2 left2 freq2)
          (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) =
        termOneK1OnK3TargetPOfRoles data shared2 left2 k := by
    rw [← congrFun
      (termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map data shared2 left2 freq2)
      (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)]
    exact termOneLiveFreqOfRoles_K3TargetP data shared2 left2 freq2 k
  change
    dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termOneK1SourceOfRoles data shared1 left1 freq1)
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) +
      dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termOneK1SourceOfRoles data shared2 left2 freq2)
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
    termOneK1OnK3TargetPOfRoles data shared1 left1 k +
      termOneK1OnK3TargetPOfRoles data shared2 left2 k
  rw [h1, h2]

/--
Under `hb`, the M₁ coefficient map applied to the sum of two rank-layout frequencies vanishes at
the third-factor coordinate `eq29ClearedK3TargetQ k`: the first-factor row has no support on the
matched `Q` copies. This is the `Q`-copy counterpart of
`termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetP`.
-/
theorem termOne_m1LiveCoeffMap_rankLayout_pair_K3TargetQ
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
    (k :
      Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m1LiveCoeffMap
        (fun r =>
          termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 r +
            termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 r)
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      0 := by
  classical
  rw [congrFun
    (termOne_m1LiveCoeffMap_rankLayout_pair_eq_K1Map_sum data hb pref1 pref2
      Qt1 Qt2 shared1 shared2 left1 left2 freq1 freq2)
    (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
      (phi6 := data.HN.carriers.phi6) k)]
  rw [dualFrequencyAction_add]
  have h1 :
      dualFrequencyAction
          (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1)
          (termOneK1SourceOfRoles data shared1 left1 freq1)
          (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) = 0 := by
    rw [← congrFun
      (termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map data shared1 left1 freq1)
      (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)]
    exact termOneLiveFreqOfRoles_K3TargetQ data shared1 left1 freq1 k
  have h2 :
      dualFrequencyAction
          (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
            data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1)
          (termOneK1SourceOfRoles data shared2 left2 freq2)
          (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k) = 0 := by
    rw [← congrFun
      (termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map data shared2 left2 freq2)
      (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)]
    exact termOneLiveFreqOfRoles_K3TargetQ data shared2 left2 freq2 k
  change
    dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termOneK1SourceOfRoles data shared1 left1 freq1)
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) +
      dualFrequencyAction
        (eq29ClearedK1Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termOneK1SourceOfRoles data shared2 left2 freq2)
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
    0
  rw [h1, h2, zero_add]

end Grassmann.Pseudorandom
